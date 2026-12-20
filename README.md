# The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 12, 2026; This version: December 20, 2026)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25453895](https://doi.org/10.5281/zenodo.25453895) | [Zenodo (latest version): 10.5281/zenodo.25148886](https://doi.org/10.5281/zenodo.25148886) | [Hexagon 2612.01638](https://hexagonmath.org/2612.01638)

## Abstract

Building on 2-adic Galois density and compatible presentations for rational mixed Tate motives over number fields—established in our companion preprint—together with December 2026 preprints on the period orbit bound and the Mumford–Tate conjecture for abelian varieties, we prove two transcendence theorems. First, for every nonzero abelian variety A over Q̄, the period field Q̄(P_A) and the mixed Tate period field P_MTM are linearly disjoint over Q̄(π) inside C, via a reductive–unipotent Goursat lemma and pure-transcendental localization (using classical CM Mumford–Tate theory rather than the general Mumford–Tate preprint when A has CM). Second, from the period orbit bound alone together with classical CM and universal-distribution results, we establish the Rohrlich–Lang conjecture in its positive-root-saturated form: trdeg_Q̄ Q̄(π, Γ(1/n), ..., Γ((n−1)/n)) = 1 + ½φ(n) for every n ≥ 3, every polynomial relation arises from translation, reflection, and Gauss multiplication up to square roots (whereas bare ideal generation fails already at n = 12), and L_Γ is linearly disjoint from P_MTM over Q̄(π). The main results are verified in Lean.

## Lean 4 Formalization

Two separate Lean 4 verifications have been made: (1) these results are verified in Lean 4 given the stated hypotheses (using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32`) at [`tree/v3/lean`](https://github.com/david44hello/paper_rohrlich-lang-abelian-mixed-tate-periods/tree/v3/lean) (see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)), and (2) independently, Michiel Kosters has verified the Rohrlich–Lang results in Lean 4 (`Rohrlich/Main.lean`) at [https://github.com/michielkosters/lean/blob/main/Rohrlich/Main.lean](https://github.com/michielkosters/lean/blob/main/Rohrlich/Main.lean).

## Contents

- `rohrlich_lang_abelian_mixed_tate_periods_v3.pdf` — Preprint manuscript PDF (`v3`, 19 pages; MD5 `a3d1f35e97aae6e786ef581495eed1c8`).
- `rohrlich_lang_abelian_mixed_tate_periods_v3.tex` — Public LaTeX source (`v3`; MD5 `d6392244fd6ed746833f8ae45f35d833`).
- `figures/` — Figure images (300 DPI PNG; unchanged from `v1.03`; the TeX draws figures inline with TikZ).
- `lean/` & `comparator/` — Lean 4 (`v4.35.0`) formalization companion and sandboxed `lake comparator` challenge suite (Apache License, Version 2.0).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

Earlier versions (`v1.03` and `v2`) remain available at tags `v1.03` and `v2`.

## License

- Manuscript (`rohrlich_lang_abelian_mixed_tate_periods_v3.{pdf,tex}` and `figures/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`, `comparator/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 12:54:38 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980929** (`2026-12-20 13:23:47 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:13:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
