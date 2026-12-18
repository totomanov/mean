//! Project-local import-DAG AND-OR proof hypergraph (`find_uses`, `expand_cone`,
//! and transitive `sorry`/axiom taint propagation).
//!
//! Strictly enforces zero-leakage import visibility: for any target `(file, line)`,
//! only declarations preceding `line` in `file` and declarations inside modules
//! transitively imported by `file` are visible.

use super::radar::strip_lean_comments_preserving_lines;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use walkdir::WalkDir;

const MAX_PROJECT_FILES: usize = 600;
const MAX_FILE_BYTES: u64 = 512 * 1024;

/// A single local project declaration node in the proof hypergraph.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LocalDeclNode {
    pub name: String,
    pub short_name: String,
    pub kind: String,
    pub is_private: bool,
    pub module: String,
    pub file: String,
    pub line: u32,
    pub signature: String,
    /// Identifiers appearing anywhere in the full (untruncated) declaration header/signature.
    pub sig_idents: Vec<String>,
    /// Compact 1-line proof idiom snippet showing how this lemma proves its conclusion.
    pub proof_snippet: String,
    /// Upstream local declaration names referenced in this declaration's proof/body.
    pub deps: Vec<String>,
    /// True if this declaration itself contains `sorry`, `admit`, `axiom`, `native_decide`, etc.
    pub direct_taint: Option<String>,
    /// Transitive taint witness chain if this declaration or any upstream premise is tainted.
    pub taint_witness: Option<String>,
}

/// One `find_uses` hit showing an upstream clean lemma that uses a target symbol.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct UseHit {
    pub name: String,
    pub kind: String,
    pub file: String,
    pub line: u32,
    pub signature: String,
    pub proof_snippet: String,
}

/// Project-local AND-OR proof hypergraph with import DAG and transitive taint map.
#[derive(Clone, Debug, Default)]
pub struct LocalHypergraph {
    pub nodes: Vec<LocalDeclNode>,
    /// Map from module name (e.g. `MyPkg.Defs`) to absolute file path.
    pub module_files: FxHashMap<String, PathBuf>,
    /// Map from canonical file path to its direct `import` module names.
    pub file_imports: FxHashMap<PathBuf, Vec<String>>,
    /// Map from full or short declaration name to node indices.
    pub by_name: FxHashMap<String, Vec<usize>>,
}

impl LocalHypergraph {
    /// Build the local project hypergraph from `.lean` source files under `project_root`.
    #[must_use]
    pub fn build(project_root: &Path) -> Self {
        let mut graph = Self::default();
        let canon_root =
            fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
        let mut files_scanned = 0usize;

        for entry in WalkDir::new(&canon_root)
            .into_iter()
            .filter_entry(|e| {
                let name = e.file_name().to_string_lossy();
                !matches!(
                    name.as_ref(),
                    ".git" | ".lake" | "lake-packages" | "build" | "target" | "node_modules"
                )
            })
            .filter_map(Result::ok)
        {
            if files_scanned >= MAX_PROJECT_FILES {
                break;
            }
            if !entry.file_type().is_file() {
                continue;
            }
            let path = entry.path();
            if path.extension().and_then(|s| s.to_str()) != Some("lean")
                || path.file_name().and_then(|s| s.to_str()) == Some("lakefile.lean")
            {
                continue;
            }
            if entry.metadata().map_or(true, |m| m.len() > MAX_FILE_BYTES) {
                continue;
            }
            let Ok(raw) = fs::read_to_string(path) else {
                continue;
            };
            files_scanned += 1;

            let canon_path = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            let rel = canon_path
                .strip_prefix(&canon_root)
                .unwrap_or(&canon_path)
                .to_string_lossy()
                .replace('\\', "/");
            let module = rel.trim_end_matches(".lean").replace('/', ".");
            graph
                .module_files
                .insert(module.clone(), canon_path.clone());

            let cleaned = strip_lean_comments_preserving_lines(&raw);
            let imports = extract_imports(&cleaned);
            graph.file_imports.insert(canon_path, imports);

            let parsed = extract_file_decls(&cleaned, &module, &rel);
            for node in parsed {
                let idx = graph.nodes.len();
                graph
                    .by_name
                    .entry(node.name.clone())
                    .or_default()
                    .push(idx);
                if node.short_name != node.name {
                    graph
                        .by_name
                        .entry(node.short_name.clone())
                        .or_default()
                        .push(idx);
                }
                graph.nodes.push(node);
            }
        }

        // Resolve conjunctive (AND) local proof-body dependencies and propagate transitive taint.
        graph.resolve_edges_and_propagate_taint();
        graph
    }

    fn resolve_edges_and_propagate_taint(&mut self) {
        let known_names: FxHashSet<String> = self.by_name.keys().cloned().collect();

        // Filter raw identifier tokens in `deps` down to actual local declarations (excluding self).
        for node in &mut self.nodes {
            let self_name = node.name.clone();
            let self_short = node.short_name.clone();
            let mut resolved = Vec::new();
            let mut seen = FxHashSet::default();
            for tok in &node.deps {
                if tok != &self_name
                    && tok != &self_short
                    && known_names.contains(tok)
                    && seen.insert(tok.clone())
                {
                    resolved.push(tok.clone());
                }
            }
            node.deps = resolved;
        }

        // Initialize taint witnesses from direct taint (`sorry`, `admit`, `axiom`, etc.).
        for node in &mut self.nodes {
            if let Some(reason) = &node.direct_taint {
                node.taint_witness = Some(format!(
                    "{} ({reason} @ {}:{})",
                    node.name, node.file, node.line
                ));
            }
        }

        // Fixed-point conjunctive AND taint propagation (up to 16 hops).
        for _ in 0..16 {
            let mut changed = false;
            let snapshot: Vec<Option<String>> =
                self.nodes.iter().map(|n| n.taint_witness.clone()).collect();
            for idx in 0..self.nodes.len() {
                if self.nodes[idx].taint_witness.is_some() {
                    continue;
                }
                for dep in &self.nodes[idx].deps {
                    if let Some(dep_idxs) = self.by_name.get(dep)
                        && let Some(witness) = dep_idxs
                            .iter()
                            .find_map(|&di| snapshot.get(di).and_then(Option::as_ref))
                    {
                        self.nodes[idx].taint_witness =
                            Some(format!("{} -> {witness}", self.nodes[idx].name));
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Compute the set of local module names transitively imported by `current_file`.
    #[must_use]
    pub fn transitive_imported_modules(&self, current_file: &Path) -> FxHashSet<String> {
        let canon = fs::canonicalize(current_file).unwrap_or_else(|_| current_file.to_path_buf());
        let mut visited: FxHashSet<String> = FxHashSet::default();
        let mut queue: Vec<String> = self.file_imports.get(&canon).cloned().unwrap_or_default();

        while let Some(mod_name) = queue.pop() {
            if !visited.insert(mod_name.clone()) {
                continue;
            }
            if let Some(dep_file) = self.module_files.get(&mod_name)
                && let Some(next_imports) = self.file_imports.get(dep_file)
            {
                for imp in next_imports {
                    if !visited.contains(imp) {
                        queue.push(imp.clone());
                    }
                }
            }
        }
        visited
    }

    /// Check whether `node` is legally visible from `(current_file, current_line)` under
    /// zero-leakage visibility rules (preceding prefix in same file, or transitively imported module).
    fn is_visible(
        node: &LocalDeclNode,
        current_rel: &str,
        current_line: u32,
        imported_mods: &FxHashSet<String>,
    ) -> bool {
        if node.file == current_rel {
            node.line < current_line
        } else {
            !node.is_private && imported_mods.contains(&node.module)
        }
    }

    /// Find clean (untainted!) visible upstream theorems/lemmas that use `symbol`.
    #[must_use]
    pub fn find_visible_uses(
        &self,
        project_root: &Path,
        current_file: &Path,
        current_line: u32,
        symbol: &str,
        limit: usize,
    ) -> Vec<UseHit> {
        let canon_root =
            fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
        let canon_file =
            fs::canonicalize(current_file).unwrap_or_else(|_| current_file.to_path_buf());
        let current_rel = canon_file
            .strip_prefix(&canon_root)
            .unwrap_or(&canon_file)
            .to_string_lossy()
            .replace('\\', "/");
        let imported = self.transitive_imported_modules(&canon_file);
        let sym_short = symbol.rsplit('.').next().unwrap_or(symbol);

        let mut hits: Vec<UseHit> = Vec::new();
        for node in &self.nodes {
            if node.taint_witness.is_some() {
                continue;
            }
            if !matches!(node.kind.as_str(), "theorem" | "lemma") {
                continue;
            }
            if !Self::is_visible(node, &current_rel, current_line, &imported) {
                continue;
            }
            let in_sig = node
                .sig_idents
                .iter()
                .any(|d| d == symbol || d == sym_short)
                || node.signature.contains(sym_short);
            let in_deps = node.deps.iter().any(|d| d == symbol || d == sym_short);
            if (!in_sig && !in_deps) || node.name == symbol || node.short_name == sym_short {
                continue;
            }
            hits.push(UseHit {
                name: node.name.clone(),
                kind: node.kind.clone(),
                file: node.file.clone(),
                line: node.line,
                signature: node.signature.clone(),
                proof_snippet: node.proof_snippet.clone(),
            });
        }
        // Rank: theorems mentioning symbol in their signature/conclusion first, non-`_def` ahead of trivial unfolds.
        hits.sort_by(|a, b| {
            let score = |h: &UseHit| -> u8 {
                let is_def = h.name.ends_with("_def");
                let sig_hit = h.signature.contains(sym_short);
                match (sig_hit, is_def) {
                    (true, false) => 0,
                    (true, true) => 1,
                    (false, false) => 2,
                    (false, true) => 3,
                }
            };
            score(a)
                .cmp(&score(b))
                .then_with(|| a.file.cmp(&b.file))
                .then_with(|| a.line.cmp(&b.line))
        });
        hits.truncate(limit.max(1));
        hits
    }

    /// Scan every Lean identifier in `text`, intersect with project-local declarations
    /// in O(1), and return up to `max_syms` symbols with their clean visible upstream uses.
    #[must_use]
    pub fn find_visible_uses_for_text(
        &self,
        project_root: &Path,
        current_file: &Path,
        current_line: u32,
        text: &str,
        max_syms: usize,
        per_sym: usize,
    ) -> Vec<(String, Vec<UseHit>)> {
        let mut out: Vec<(String, Vec<UseHit>)> = Vec::new();
        let mut seen_decls: FxHashSet<String> = FxHashSet::default();
        for tok in collect_body_idents(text) {
            if tok.len() < 3 || !self.by_name.contains_key(&tok) {
                continue;
            }
            let uses: Vec<UseHit> = self
                .find_visible_uses(project_root, current_file, current_line, &tok, per_sym)
                .into_iter()
                .filter(|u| seen_decls.insert(u.name.clone()))
                .collect();
            if !uses.is_empty() {
                out.push((tok, uses));
                if out.len() >= max_syms {
                    break;
                }
            }
        }
        out
    }

    /// Expand 1-hop (or `max_depth`-hop) upstream AND-cone premises for `decl_name`,
    /// strictly filtered to clean visible declarations.
    #[must_use]
    pub fn expand_visible_cone(
        &self,
        project_root: &Path,
        current_file: &Path,
        current_line: u32,
        decl_name: &str,
        max_depth: usize,
        limit: usize,
    ) -> Vec<UseHit> {
        let canon_root =
            fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
        let canon_file =
            fs::canonicalize(current_file).unwrap_or_else(|_| current_file.to_path_buf());
        let current_rel = canon_file
            .strip_prefix(&canon_root)
            .unwrap_or(&canon_file)
            .to_string_lossy()
            .replace('\\', "/");
        let imported = self.transitive_imported_modules(&canon_file);

        let Some(root_idxs) = self.by_name.get(decl_name) else {
            return Vec::new();
        };
        let mut queue: Vec<(usize, usize)> = root_idxs
            .iter()
            .copied()
            .filter(|&i| Self::is_visible(&self.nodes[i], &current_rel, current_line, &imported))
            .map(|i| (i, 0))
            .collect();
        let mut visited: FxHashSet<usize> = queue.iter().map(|&(i, _)| i).collect();
        let mut out = Vec::new();

        while let Some((idx, d)) = queue.pop() {
            if d >= max_depth {
                continue;
            }
            for dep in &self.nodes[idx].deps {
                if let Some(dep_idxs) = self.by_name.get(dep) {
                    for &di in dep_idxs {
                        if !visited.insert(di) {
                            continue;
                        }
                        let n = &self.nodes[di];
                        if n.taint_witness.is_some()
                            || !Self::is_visible(n, &current_rel, current_line, &imported)
                        {
                            continue;
                        }
                        out.push(UseHit {
                            name: n.name.clone(),
                            kind: n.kind.clone(),
                            file: n.file.clone(),
                            line: n.line,
                            signature: n.signature.clone(),
                            proof_snippet: n.proof_snippet.clone(),
                        });
                        if out.len() >= limit.max(1) {
                            return out;
                        }
                        queue.push((di, d + 1));
                    }
                }
            }
        }
        out
    }

    /// Fast single-file pre-check: returns `true` only if `file` imports a non-external
    /// (project-local) module or declares ≥ 2 local items, avoiding unnecessary workspace
    /// walks on standalone single-file `import Mathlib` scripts.
    #[must_use]
    pub fn may_have_local_context(file: &Path) -> bool {
        let Ok(raw) = fs::read_to_string(file) else {
            return false;
        };
        let cleaned = strip_lean_comments_preserving_lines(&raw);
        let has_local_import = extract_imports(&cleaned).iter().any(|m| {
            let root = m.split('.').next().unwrap_or(m);
            !matches!(
                root,
                "Mathlib"
                    | "Init"
                    | "Std"
                    | "Lean"
                    | "Batteries"
                    | "Aesop"
                    | "Qq"
                    | "ProofWidgets"
                    | "Plausible"
                    | "ImportGraph"
                    | "LeanSearchClient"
            )
        });
        if has_local_import {
            return true;
        }
        let decl_count = cleaned
            .lines()
            .filter(|l| {
                !l.starts_with(' ')
                    && !l.starts_with('\t')
                    && (l.contains("theorem ")
                        || l.contains("lemma ")
                        || l.contains("def ")
                        || l.contains("structure "))
            })
            .take(3)
            .count();
        decl_count >= 2
    }

    /// Return all declarations inside `target_file` that are directly OR transitively tainted
    /// by an upstream `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by`.
    #[must_use]
    pub fn file_taint_reports(&self, project_root: &Path, target_file: &Path) -> Vec<String> {
        let canon_root =
            fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
        let canon_file =
            fs::canonicalize(target_file).unwrap_or_else(|_| target_file.to_path_buf());
        let target_rel = canon_file
            .strip_prefix(&canon_root)
            .unwrap_or(&canon_file)
            .to_string_lossy()
            .replace('\\', "/");

        self.nodes
            .iter()
            .filter(|n| n.file == target_rel && n.taint_witness.is_some())
            .filter_map(|n| n.taint_witness.clone())
            .collect()
    }
}

fn extract_imports(cleaned: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim();
        let rest = trimmed
            .strip_prefix("public import ")
            .or_else(|| trimmed.strip_prefix("import "));
        if let Some(r) = rest {
            for mod_tok in r.split_whitespace() {
                if !mod_tok.is_empty() && !out.iter().any(|m| m == mod_tok) {
                    out.push(mod_tok.to_string());
                }
            }
        }
    }
    out
}

pub(crate) fn extract_file_decls(
    cleaned: &str,
    module: &str,
    rel_file: &str,
) -> Vec<LocalDeclNode> {
    let lines: Vec<&str> = cleaned.lines().collect();
    let mut ns_stack: Vec<String> = Vec::new();
    let mut starts: Vec<(usize, String, bool, String, String)> = Vec::new();

    for (idx, &line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            let ns = rest.split_whitespace().next().unwrap_or("");
            if !ns.is_empty() {
                ns_stack.push(ns.to_string());
            }
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("end")
            && (rest.is_empty() || rest.starts_with(char::is_whitespace))
        {
            let target = rest.trim();
            if let Some(top) = ns_stack.last()
                && (target.is_empty() || target == top)
            {
                ns_stack.pop();
            }
            continue;
        }
        if line.starts_with(' ') || line.starts_with('\t') {
            continue;
        }
        let mut rest = trimmed;
        let mut is_private = false;
        loop {
            let mut stripped = false;
            for modifier in [
                "private ",
                "protected ",
                "public ",
                "noncomputable ",
                "partial ",
                "unsafe ",
                "meta ",
            ] {
                if let Some(r) = rest.strip_prefix(modifier) {
                    if modifier == "private " {
                        is_private = true;
                    }
                    rest = r.trim_start();
                    stripped = true;
                }
            }
            if !stripped {
                break;
            }
        }
        let kind_opt = [
            "theorem ",
            "lemma ",
            "def ",
            "abbrev ",
            "structure ",
            "class ",
            "inductive ",
            "axiom ",
        ]
        .iter()
        .find_map(|&kw| rest.strip_prefix(kw).map(|r| (kw.trim(), r)));

        if let Some((kind, after)) = kind_opt {
            let short = after
                .split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':' | '⦃'))
                .next()
                .unwrap_or("")
                .trim();
            if !short.is_empty() {
                let full = if ns_stack.is_empty() {
                    short.to_string()
                } else {
                    format!("{}.{short}", ns_stack.join("."))
                };
                starts.push((idx, kind.to_string(), is_private, full, short.to_string()));
            }
        }
    }

    let mut nodes = Vec::with_capacity(starts.len());
    for (pos, (start_idx, kind, is_private, full_name, short_name)) in starts.iter().enumerate() {
        let end_idx = starts
            .get(pos + 1)
            .map_or(lines.len(), |(next_i, _, _, _, _)| *next_i);
        let block = lines[*start_idx..end_idx].join("\n");
        let (header, body) = block.split_once(":=").unwrap_or((&block, ""));
        let sig = header.split_whitespace().collect::<Vec<_>>().join(" ");
        let sig_trunc = compact_header_signature(&sig, 180);
        let sig_idents = collect_body_idents(header);

        let proof_snippet = body
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && *l != "by")
            .take(2)
            .collect::<Vec<_>>()
            .join("; ")
            .chars()
            .take(100)
            .collect();

        let direct_taint = if kind == "axiom" {
            Some("axiom".to_string())
        } else {
            detect_direct_taint(body)
        };

        let deps = collect_body_idents(body);

        nodes.push(LocalDeclNode {
            name: full_name.clone(),
            short_name: short_name.clone(),
            kind: kind.clone(),
            is_private: *is_private,
            module: module.to_string(),
            file: rel_file.to_string(),
            line: u32::try_from(start_idx + 1).unwrap_or(u32::MAX),
            signature: sig_trunc,
            sig_idents,
            proof_snippet,
            deps,
            direct_taint,
            taint_witness: None,
        });
    }

    nodes
}

/// Keep the theorem conclusion visible even when the header has many implicit binders.
fn compact_header_signature(sig: &str, max_chars: usize) -> String {
    if sig.chars().count() <= max_chars {
        return sig.to_string();
    }
    // Find the top-level `:` separating binders from the return type/conclusion.
    let mut depth = 0i32;
    let bytes = sig.as_bytes();
    let mut colon_pos = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' | b'{' | b'[' => depth += 1,
            b')' | b'}' | b']' => depth = (depth - 1).max(0),
            b':' if depth == 0 && bytes.get(i + 1) != Some(&b'=') => {
                colon_pos = Some(i);
            }
            _ => {}
        }
    }
    if let Some(pos) = colon_pos {
        let concl = sig[pos + 1..].trim();
        let compact = format!("… : {concl}");
        return compact.chars().take(max_chars).collect();
    }
    sig.chars().take(max_chars).collect()
}

fn detect_direct_taint(body: &str) -> Option<String> {
    for tok in [
        "sorry",
        "admit",
        "sorryAx",
        "native_decide",
        "implemented_by",
        "skipKernelTC",
    ] {
        if contains_ident_word(body, tok) {
            return Some(tok.to_string());
        }
    }
    None
}

fn contains_ident_word(haystack: &str, word: &str) -> bool {
    let b = haystack.as_bytes();
    let w = word.as_bytes();
    if w.is_empty() || w.len() > b.len() {
        return false;
    }
    let is_id = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut i = 0usize;
    while i + w.len() <= b.len() {
        if &b[i..i + w.len()] == w {
            let left_ok = i == 0 || !is_id(b[i - 1]);
            let right_ok = i + w.len() == b.len() || !is_id(b[i + w.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn collect_body_idents(body: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen: FxHashSet<&str> = FxHashSet::default();
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = body[i..].chars().next().unwrap_or(' ');
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c2 = body[i..].chars().next().unwrap_or(' ');
                if c2.is_alphanumeric() || matches!(c2, '_' | '.' | '\'') {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let tok = body[start..i].trim_matches('.');
            if tok.len() >= 3 && seen.insert(tok) {
                out.push(tok.to_string());
                if let Some((_, short)) = tok.rsplit_once('.')
                    && short.len() >= 3
                    && seen.insert(short)
                {
                    out.push(short.to_string());
                }
            }
        } else {
            i += ch.len_utf8();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builds_import_dag_finds_clean_uses_and_propagates_transitive_taint() {
        let dir = std::env::temp_dir().join(format!("mean-hg-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");

        fs::write(
            dir.join("Defs.lean"),
            "def myPoly (n : Nat) : Nat := n + 1\n\
             theorem myPoly_pos (n : Nat) : 0 < myPoly n := by\n\
               unfold myPoly; omega\n\
             theorem bad_helper : True := by\n\
               sorry\n",
        )
        .expect("write Defs");

        fs::write(
            dir.join("Main.lean"),
            "import Defs\n\
             theorem tainted_downstream : True := by\n\
               exact bad_helper\n\
             theorem target_goal (n : Nat) : 0 < myPoly n := by\n\
               sorry\n",
        )
        .expect("write Main");

        let hg = LocalHypergraph::build(&dir);
        let uses = hg.find_visible_uses(&dir, &dir.join("Main.lean"), 4, "myPoly", 5);
        assert_eq!(uses.len(), 1);
        assert_eq!(uses[0].name, "myPoly_pos");
        assert!(uses[0].proof_snippet.contains("unfold myPoly"));

        let taints = hg.file_taint_reports(&dir, &dir.join("Main.lean"));
        assert!(
            taints
                .iter()
                .any(|w| w.contains("tainted_downstream -> bad_helper")),
            "expected transitive taint chain, got: {taints:?}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
