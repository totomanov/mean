#!/usr/bin/env python3
"""Render light/dark benchmark SVG charts into assets/ using ttsort's lollipop craft."""
import html
import os
import xml.etree.ElementTree as ET

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ASSETS_DIR = os.path.join(ROOT, "assets")

FONT = "-apple-system, BlinkMacSystemFont, Segoe UI, Helvetica, Arial, sans-serif"


def esc(s: str) -> str:
    return html.escape(s, quote=True)


def palette(dark: bool) -> dict[str, str]:
    return {
        "text": "#F0F6FC" if dark else "#1F2328",
        "muted": "#ADB7C2" if dark else "#59636E",
        "rule": "#3D444D" if dark else "#D1D9E0",
        "dash": "#6E7681" if dark else "#AAB5C0",
        "track": "#2B3139" if dark else "#E3E8ED",
        "top": "#FF633E",
        "top_txt": "#FF876B" if dark else "#C23915",
        "mid": "#FFDB55" if dark else "#F6A910",
        "base": "#929CAA" if dark else "#717D8E",
    }


def render_benchmarks_svg(dark: bool = False) -> str:
    """Hero chart for README.md: Mathlib v4.37.0 check-loop speedups vs raw lake env lean."""
    pal = palette(dark)
    rows = [
        ("6-edit proof loop", 17.6, "17.6×", "top"),
        ("Warm re-check (p50)", 16.8, "16.8×", "top"),
        ("Auto-heal (No goals)", 9.3, "9.3×", "mid"),
        ("10-file suite (1 boot)", 2.0, "2.0×", "mid"),
        ("raw lake env lean", 1.0, "1.0×", "base"),
    ]
    x0 = 318.0
    vx = 1074.0
    track_w = 656.0
    max_val = 19.0
    unit = track_w / max_val
    y0 = 78.0
    step = 44.0
    height = int(y0 + len(rows) * step + 14)

    bx = x0 + unit
    dash_h = len(rows) * step - 8
    body = [
        f'  <path d="M{bx:.1f} {y0 - 16:.0f}v{dash_h:.0f}" stroke="{pal["dash"]}" stroke-width="1.7" stroke-dasharray="4 4"/>'
    ]
    for idx, (lbl, val, val_str, tier) in enumerate(rows):
        cy = y0 + idx * step
        ty = cy + 8
        w = max(4.0, min(track_w, val * unit))
        col = pal[tier]
        sw = 10 if tier != "base" else 8
        r = 9 if tier != "base" else 7.5
        if tier != "base":
            body.append(f'  <text x="6" y="{ty:.0f}" font-size="21" font-weight="600">{esc(lbl)}</text>')
        else:
            body.append(f'  <text x="6" y="{ty:.0f}" font-size="21" fill="{pal["muted"]}">{esc(lbl)}</text>')
        body.append(f'  <path d="M{x0:.0f} {cy:.0f}h{track_w:.0f}" stroke="{pal["track"]}" stroke-width="2"/>')
        body.append(f'  <path d="M{x0:.0f} {cy:.0f}h{w:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        body.append(f'  <circle cx="{x0 + w:.1f}" cy="{cy:.0f}" r="{r}" fill="{col}"/>')
        if tier == "top":
            body.append(
                f'  <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" font-weight="600" fill="{pal["top_txt"]}" text-anchor="end">{esc(val_str)}</text>'
            )
        elif tier == "base":
            body.append(
                f'  <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" fill="{pal["muted"]}" text-anchor="end">{esc(val_str)}</text>'
            )
        else:
            body.append(f'  <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" text-anchor="end">{esc(val_str)}</text>')

    desc = (
        "Lean 4.37.0 with Mathlib v4.37.0. Speedup over raw lake env lean (dashed line = 1.0x): "
        "6-edit proof loop 17.6x (23.79 s to 1.35 s), warm single-file re-check p50 16.8x (3.76 s to 224 ms), "
        "auto-heal 9.3x (conservative lower bound of 9.3-9.5x), and 10-file suite with 1 cold boot 2.0x (38.58 s to 19.13 s)."
    )
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="{height}" viewBox="0 0 1080 {height}" fill="{pal["text"]}" role="img" aria-labelledby="title description" font-family="{FONT}" style="font-variant-numeric:tabular-nums">
  <title id="title">mean check-loop speedups vs raw lake env lean</title>
  <desc id="description">{esc(desc)}</desc>
  <text x="6" y="27" font-size="20" fill="{pal["muted"]}">Mathlib v4.37.0 (Lean 4.37.0)</text>
  <text x="{x0:.0f}" y="27" font-size="22" font-weight="600">Speedup vs raw lake env lean</text>
  <text x="1074" y="27" font-size="19" fill="{pal["muted"]}" text-anchor="end">dashed = 1.0×</text>
  <path d="M6 45H1074" stroke="{pal["rule"]}" stroke-width="1.5"/>
{chr(10).join(body)}
</svg>
'''


def render_proving_svg(dark: bool = False) -> str:
    """Autonomous proving chart for bench/README.md: symmetric 2-group speedups on one shared 0..2.38x scale."""
    pal = palette(dark)
    groups = [
        (
            "PutnamBench",
            "10/10 solved",
            66.0,
            False,
            [
                ("Compile time", 2.18, "2.18×", "top"),
                ("Wall-clock", 1.40, "1.40×", "mid"),
                ("raw Lean 4.37.0", 1.00, "1.00×", "base"),
            ],
        ),
        (
            "ADMM paper",
            "6/6 solved",
            224.0,
            True,
            [
                ("Active span", 2.04, "2.04×", "top"),
                ("Wall-clock", 1.86, "1.86×", "mid"),
                ("raw Lean 4.37.0", 1.00, "1.00×", "base"),
            ],
        ),
    ]

    x0 = 408.0
    vx = 1074.0
    track_w = 566.0
    max_val = 2.38
    unit = track_w / max_val
    bx = x0 + unit
    row_step = 42.0

    parts = []
    for name, sub, y_top, draw_sep, rows in groups:
        dash_h = len(rows) * row_step - 8
        parts.append(f'  <g aria-label="{esc(name)}">')
        if draw_sep:
            parts.append(f'    <path d="M6 {y_top - 18:.0f}H1074" stroke="{pal["rule"]}" stroke-width="1.5"/>')
        parts.append(f'    <text x="6" y="{y_top + 20:.0f}" font-size="22" font-weight="600">{esc(name)}</text>')
        parts.append(f'    <text x="6" y="{y_top + 46:.0f}" font-size="16" fill="{pal["muted"]}">{esc(sub)}</text>')
        parts.append(
            f'    <path d="M{bx:.1f} {y_top - 4:.0f}v{dash_h:.0f}" stroke="{pal["dash"]}" stroke-width="1.7" stroke-dasharray="4 4"/>'
        )
        for idx, (lbl, val, val_str, tier) in enumerate(rows):
            cy = y_top + 12 + idx * row_step
            ty = cy + 8
            w = max(4.0, min(track_w, val * unit))
            col = pal[tier]
            sw = 10 if tier != "base" else 8
            r = 9 if tier != "base" else 7.5
            if tier != "base":
                parts.append(f'    <text x="196" y="{ty:.0f}" font-size="21" font-weight="600">{esc(lbl)}</text>')
            else:
                parts.append(f'    <text x="196" y="{ty:.0f}" font-size="21" fill="{pal["muted"]}">{esc(lbl)}</text>')
            parts.append(f'    <path d="M{x0:.0f} {cy:.0f}h{track_w:.0f}" stroke="{pal["track"]}" stroke-width="2"/>')
            parts.append(f'    <path d="M{x0:.0f} {cy:.0f}h{w:.1f}" stroke="{col}" stroke-width="{sw}"/>')
            parts.append(f'    <circle cx="{x0 + w:.1f}" cy="{cy:.0f}" r="{r}" fill="{col}"/>')
            if tier == "top":
                parts.append(
                    f'    <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" font-weight="600" fill="{pal["top_txt"]}" text-anchor="end">{esc(val_str)}</text>'
                )
            elif tier == "base":
                parts.append(
                    f'    <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" fill="{pal["muted"]}" text-anchor="end">{esc(val_str)}</text>'
                )
            else:
                parts.append(f'    <text x="{vx:.0f}" y="{ty:.0f}" font-size="22" text-anchor="end">{esc(val_str)}</text>')
        parts.append("  </g>")

    height = 366
    desc = (
        "Blind zero-mention autonomous proving runs on Lean 4.37.0 with Mathlib v4.37.0. "
        "Speedup vs raw Lean (dashed line = 1.00x). PutnamBench (10/10 solved): compile time 2.18x (23.31 to 10.67 min) "
        "and wall-clock 1.40x (28.95 to 20.70 min). ADMM 3-file formal paper (6/6 solved): active proof span 2.04x "
        "(14.48 to 7.10 min) and wall-clock 1.86x (16.72 to 9.01 min)."
    )
    return f'''<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="{height}" viewBox="0 0 1080 {height}" fill="{pal["text"]}" role="img" aria-labelledby="title description" font-family="{FONT}" style="font-variant-numeric:tabular-nums">
  <title id="title">mean autonomous proving speedups vs raw Lean 4.37.0</title>
  <desc id="description">{esc(desc)}</desc>
  <text x="6" y="27" font-size="20" fill="{pal["muted"]}">Autonomous proving (blind runs)</text>
  <text x="{x0:.0f}" y="27" font-size="22" font-weight="600">Speedup vs raw Lean 4.37.0</text>
  <text x="1074" y="27" font-size="19" fill="{pal["muted"]}" text-anchor="end">dashed = 1.00×</text>
  <path d="M6 45H1074" stroke="{pal["rule"]}" stroke-width="1.5"/>
{chr(10).join(parts)}
</svg>
'''


def main() -> None:
    os.makedirs(ASSETS_DIR, exist_ok=True)
    for dark, suffix in ((False, "light"), (True, "dark")):
        for name, fn in (("benchmarks", render_benchmarks_svg), ("proving", render_proving_svg)):
            svg = fn(dark=dark)
            ET.fromstring(svg)  # mechanically verify valid XML
            path = os.path.join(ASSETS_DIR, f"{name}-{suffix}.svg")
            with open(path, "w", encoding="utf-8") as f:
                f.write(svg)
            print(f"Wrote {path}")


if __name__ == "__main__":
    main()
