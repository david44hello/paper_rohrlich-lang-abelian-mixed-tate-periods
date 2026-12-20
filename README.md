# The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 20, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25148886](https://doi.org/10.5281/zenodo.25148886) | [Hexagon 2612.01638](https://hexagonmath.org/2612.01638)

## Abstract

Building on 2-adic Galois density and compatible presentations for rational mixed Tate motives over number fields—established in our companion preprint—together with December 2026 preprints on the period orbit bound and the Mumford–Tate conjecture for abelian varieties, we prove two transcendence theorems. First, for every nonzero abelian variety A over Q̄, the period field Q̄(P_A) and the mixed Tate period field P_MTM are linearly disjoint over Q̄(π) inside C, via a reductive–unipotent Goursat lemma and pure-transcendental localization (using classical CM Mumford–Tate theory rather than the general Mumford–Tate preprint when A has CM). Second, from the period orbit bound alone together with classical CM and universal-distribution results, we establish the Rohrlich–Lang conjecture in its positive-root-saturated form: trdeg_Q̄ Q̄(π, Γ(1/n), ..., Γ((n−1)/n)) = 1 + ½φ(n) for every n ≥ 3, every polynomial relation arises from translation, reflection, and Gauss multiplication up to square roots (whereas bare ideal generation fails already at n = 12), and L_Γ is linearly disjoint from P_MTM over Q̄(π). To the extent permitted by Mathlib, the main results are verified in Lean (via two separate formalizations, by the author and independently by M. Kosters).

## Lean 4 Formalization

- **Two separate Lean 4 formalizations** verify the main algebraic and conditional deductions of this paper, modulo explicit motivic and analytic hypotheses not yet in Mathlib: (1) this repository (`lean/` & `comparator/`, tag `v2`, zero custom axioms, checked with `lake comparator` using `nanoda 0.4.32`) at [`tree/v2/lean`](https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v2/lean) covering both main theorems and all supporting lemmas and examples (see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)), and (2) an independent formalization by Michiel Kosters (`Rohrlich/Main.lean`) at [https://github.com/michielkosters/lean/blob/main/Rohrlich/Main.lean](https://github.com/michielkosters/lean/blob/main/Rohrlich/Main.lean).

## Contents

- `rohrlich_lang_abelian_mixed_tate_periods_v2.pdf` — Preprint manuscript PDF (`v2`, 19 pages; MD5 `9119ad739de6d5a6bc57c5b0dd16deda`).
- `rohrlich_lang_abelian_mixed_tate_periods_v2.tex` — Public LaTeX source (`v2`; MD5 `fd3bc78227ca1388161b93aef6238396`).
- `figures/` — Figure images (300 DPI PNG; unchanged from `v1.03`; the TeX draws figures inline with TikZ).
- `lean/` & `comparator/` — Lean 4 (`v4.35.0`) formalization companion and sandboxed `lake comparator` challenge suite (Apache License, Version 2.0).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

The first version (`v1.03`) remains available at tag `v1.03`.

## License

- Manuscript (`rohrlich_lang_abelian_mixed_tate_periods_v2.{pdf,tex}` and `figures/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`, `comparator/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 12:54:38 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-20 12:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
