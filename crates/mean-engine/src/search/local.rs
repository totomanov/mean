//! Workspace `.lean` declaration search backed by [`LocalHypergraph`].
//!
//! Shares the unified Lean 4 source scanner (including `namespace` tracking,
//! `public`/`meta` modifiers, and conclusion-preserving header formatting) with
//! the project proof hypergraph so workspace-local declarations appear in search
//! results with zero duplicated parsing logic.

use super::hypergraph::LocalHypergraph;
use super::index::{contains_ascii_ci, score_name_query};
use super::{SearchHit, SearchResponse};
use std::path::Path;
use std::time::Instant;

/// Scan `.lean` files under `project_root` and score declarations against `query`.
#[must_use]
pub fn search_workspace_decls(
    project_root: &Path,
    query: &str,
    max_results: usize,
) -> SearchResponse {
    let t0 = Instant::now();
    let graph = LocalHypergraph::build(project_root);
    let total_searched = graph.nodes.len();
    let limit = max_results.max(1);
    let trimmed = query.trim();

    if trimmed.is_empty() {
        let hits = graph
            .nodes
            .into_iter()
            .take(limit)
            .map(|d| SearchHit {
                name: d.name,
                kind: d.kind,
                file: Some(d.file),
                line: Some(d.line),
                signature: d.signature,
                score: 1.0,
            })
            .collect();
        return SearchResponse {
            query: query.to_string(),
            total_searched,
            hits,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        };
    }

    let is_comma = trimmed.contains(',');
    let q_lower = trimmed.to_ascii_lowercase();
    let q_has_dot = trimmed.contains('.');
    let q_segs: Vec<&str> = q_lower
        .split(['_', '.'])
        .filter(|s| !s.is_empty())
        .collect();
    let comma_tokens: Vec<String> = if is_comma {
        trimmed
            .split(',')
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect()
    } else {
        Vec::new()
    };

    let mut hits: Vec<SearchHit> = graph
        .nodes
        .into_iter()
        .filter_map(|d| {
            let is_thm = matches!(d.kind.as_str(), "theorem" | "lemma" | "axiom");
            let score = if is_comma {
                let mut total = 0.0;
                for tok in &comma_tokens {
                    let in_name = contains_ascii_ci(&d.name, tok);
                    let in_sig = contains_ascii_ci(&d.signature, tok);
                    if !in_name && !in_sig {
                        return None;
                    }
                    total += if in_name && in_sig {
                        35.0
                    } else if in_name {
                        25.0
                    } else {
                        20.0
                    };
                }
                if is_thm {
                    total += 3.0;
                }
                total + 2.0
            } else {
                score_name_query(&d.name, trimmed, &q_lower, q_has_dot, &q_segs, is_thm)? + 2.0
            };
            Some(SearchHit {
                name: d.name,
                kind: d.kind,
                file: Some(d.file),
                line: Some(d.line),
                signature: d.signature,
                score,
            })
        })
        .collect();

    hits.sort_by(|a, b| {
        b.score
            .total_cmp(&a.score)
            .then_with(|| a.name.len().cmp(&b.name.len()))
            .then_with(|| a.name.cmp(&b.name))
    });
    hits.truncate(limit);

    SearchResponse {
        query: query.to_string(),
        total_searched,
        hits,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}

#[cfg(test)]
mod tests {
    use super::super::hypergraph::extract_file_decls;
    use super::super::radar::strip_lean_comments_preserving_lines;

    #[test]
    fn scans_namespaces_and_declarations() {
        let src = r"
namespace Foo
private theorem bar_eq (n : Nat) : n + 0 = n := by omega
end Foo
lemma top_helper : True := trivial
";
        let cleaned = strip_lean_comments_preserving_lines(src);
        let decls = extract_file_decls(&cleaned, "Main", "Main.lean");
        assert_eq!(decls.len(), 2);
        assert_eq!(decls[0].name, "Foo.bar_eq");
        assert_eq!(decls[0].kind, "theorem");
        assert_eq!(decls[0].line, 3);
        assert_eq!(decls[1].name, "top_helper");
        assert_eq!(decls[1].line, 5);
    }
}
