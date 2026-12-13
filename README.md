# The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint

**Author:** Dave Goel (`ORCID: 0009-0008-7568-1943`)  
**Version:** `v1.03` (First version: December 12, 2026; This version: December 13, 2026)  
**Companion preprint (core mixed Tate period conjecture):** [Zenodo DOI 10.5281/zenodo.25141986](https://doi.org/10.5281/zenodo.25141986) · [Hexagon 2612.01575](https://hexagonmath.org/works/2612.01575)

## Overview

This repository holds the standalone LaTeX source, compiled PDF (19 pages, 3 figures), 300-DPI figure renders, and sample generic cover letter for *The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint*.

We prove two main transcendence results:
1. **Linear disjointness of pure abelian and mixed Tate periods (Theorem 1.1):** For every nonzero abelian variety $A/\overline{\mathbb{Q}}$, the period field $\overline{\mathbb{Q}}(P_A)$ and the rational mixed Tate period field $\mathcal{P}_{\mathrm{MTM}}$ are linearly disjoint over $\overline{\mathbb{Q}}(\pi)$ inside $\mathbb{C}$.
2. **Full Rohrlich–Lang conjecture & joint disjointness (Theorem 1.2):** From the December 2026 period orbit bound and classical CM abelian-variety and universal-distribution theory alone, $\operatorname{trdeg}_{\overline{\mathbb{Q}}}\overline{\mathbb{Q}}(\pi, \Gamma(1/n), \dots, \Gamma((n-1)/n)) = 1 + \frac{1}{2}\varphi(n)$ for every $n \ge 3$, every algebraic relation stems from translation, reflection, and Gauss multiplication up to taking square roots (whereas bare ideal generation fails already at $n = 12$), and the full rational Gamma field $L_\Gamma$ is linearly disjoint from $\mathcal{P}_{\mathrm{MTM}}$ over $\overline{\mathbb{Q}}(\pi)$.

## Contents

- `paperD_106_v1.03_f752a1f3.pdf` — Compiled standalone manuscript (19 pages, US Letter)
- `paperD_106_v1.03_ea1dc63c.tex` — Single-file self-contained LaTeX source (compiles cleanly with standard `pdflatex`)
- `cover_letter_106D_v1.04_22db317d.pdf` / `cover_letter_106D_v1.04_7c82867f.tex` — Sample generic cover letter
- `figures/` — 300-DPI color and grayscale figure renders (`fig1_overview`, `fig2_cm_tate_disjointness`, `fig3_rohrlich_lang`)

## Status

This is a pure-hand first version (`v1`). Lean 4 formalization is queued separately and will be released in `v2`.

## Rights

All rights reserved.
