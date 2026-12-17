# What to read

## Scope of formalization

This Lean 4 library formalizes the group-theoretic Goursat core, transcendence-degree orbit squeeze, linear-disjointness localization and directed-union machinery, Kubert universal distribution module (`U_Z(n)`, `U_n^+`, `U_n^-`), cyclic-curve Hodge character sums, square-root lattice saturation and binomial relation ideal generation, and concrete worked examples of *The Rohrlich–Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint* (`v1.03`, Zenodo `25148887`, Hexagon `2612.01638`, GitHub tag `v1.03` `490218e`, PDF MD5 `f752a1f32028f8a7b616bd6e959068ab`, frozen TeX `paperD_106_v1.03_ea1dc63c.tex` MD5 `ea1dc63ce0275992b5268dcdc3b9280f`).

**Kernel axiom count vs. explicit mathematical hypotheses:** Every mapped theorem in `RohrlichLang/Paper/Statements.lean` (**24 distinct declarations across 24 mapped rows** of `CLAIM_MAP.tsv`: **13 `PROVED`**, **11 `PROVED GIVEN`**, plus **4 unmapped** `not formalized` rows, total **28** rows) is proved without `sorry` and with **zero custom kernel axioms**, depending solely on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`). Distinct from that kernel-axiom check, the 11 conditional theorems carry explicit named mathematical hypotheses representing upstream motivic, monodromy, analytic, algebraic-group, or specialization facts that remain outside the Lean formalization (listed below and in `CLAIM_MAP.tsv`).

### Unconditionally proved theorems (13 `PROVED` rows, pure Mathlib)
- **Section 2 (Lemma 2.1 Goursat steps a–c):**
  - `lem_2_1_kernel_slice_surj` (`L21_slice`): surjectivity of projections `p1|_{G1}` and `p2|_{G1}` onto `ker μ` and `ker ν`.
  - `lem_2_1_goursat_iso` (`L21_iso`): normality of `N1, N2` and canonical Goursat isomorphism `ker μ / N1 ≃* ker ν / N2` pinned on the `G1` graph.
  - `lem_2_1_identity_component_reduction` (`L21_idcomp`): quotient restriction `M1_id / (N1 ∩ M1_id) ≃* U / N2` given surjectivity.
- **Section 3 (Theorem 1.1 Steps 3–4, consequences, Remark 3.1):**
  - `thm_1_1_step3_orbit_squeeze` (`T11_squeeze`): finite transcendence-degree orbit squeeze forcing equality at every step and `relTrdeg (K1 ≤ K1 ⊔ K2) = dimU`.
  - `thm_1_1_step4_pure_transc_linear_disjoint` (`T11_pure`): given the relative transcendence-degree rank over `K1` (`relTrdeg (K1 ≤ K1 ⊔ K2) = dimU`) and pure-transcendental presentation of `K2` over `k0`, proves the generators of `K2` are algebraically independent over `K1` and deduces `IntermediateField.LinearDisjoint` of `K1` and `K2` over `k0`.
  - `thm_1_1_directed_union_linear_disjoint` (`T11_dir`): directed-union preservation of `LinearDisjoint` over `k0`.
  - `thm_1_1_linear_disjoint_consequences` (`T11_cons`): joint algebraic independence, exact rank addition, and ideal scalar extension `I_{K1}(Y) = K1 ⊗ I_{k0}(Y)`.
  - `rem_3_1_pure_abelian_obstruction` (`R31_pure`): relative algebraic closure of `k0` in purely transcendental `K2` and nontrivial intersection obstruction to `LinearDisjoint` (the concrete log-period instance remains outside Lean).
- **Section 4 (Kubert spanning, even/odd distributions, cyclic-curve index counts & Gamma recurrence):**
  - `lem_4_1_1_kubert_span` (`L41_1`): `|Z_n| = φ(n)`, lexicographic-induction `ℤ`-spanning of `U_ℤ(n)`, and `dim_ℚ(U_n) ≤ φ(n)`.
  - `lem_4_1_2_even_odd_distributions` (`L41_2a`): even/odd parity and distribution identities for `f0`, `h_a = g_a - g_1`, and Bernoulli `b_a`.
  - `lem_4_2_1_cyclic_curve_counts_and_beta` (`L42_1`): combinatorial counts `|Ω_d| = d - κ(d)`, `|holoOmegaSet d| = (d - κ(d))/2`, and `Real.Gamma(2 - 2k/d)` recurrence.
- **Section 5 (Examples 5.1 Part A & 5.2):**
  - `ex_5_1_level_12_obstruction` (`E51_a`): concrete `n = 12` witness `s12 = 2`, `2 • delta12 ∈ R12`, `delta12 ∉ R12`, and sign-flip radical obstruction in `char ≠ 2`.
  - `ex_5_2_low_level_bases` (`E52`): totient values for `n = 3, 4, 5, 6, 8, 12`, explicit odd relations at `n = 6, 12`, and explicit spanning sets for `UQMinus 5, 8, 12` (the separate exact rank equality `dim_ℚ(UQMinus n) = φ(n)/2` uses `WashingtonNonvanishing` via `L41_2b`).

### Conditional transfer theorems (11 `PROVED GIVEN` rows, explicit named hypotheses)
Every external, motivic, analytic, or specialization input enters transparently as a named hypothesis (not a custom kernel axiom):
- `lem_2_1_reductive_unipotent_goursat` (`L21_main`): group fiber-product identity `G = M ×_{G_m} H` and `dim G = dim M + dim U` given `AlgebraicGoursatTriviality` and the algebraic-group fiber-product dimension rules `hdim_fiber` and `hdim_H` (closedness/algebraicity of the Goursat graph, characteristic-zero reductive–unipotent non-overlap, and the fiber-product dimension rule itself remain outside Lean).
- `thm_1_1_abelian_mtm_linear_disjointness` (`T11_main`): directed-stage linear disjointness deduction given `AbelianMTMStageData` (carrying `[Goe26a, OAI-Mon]`, `[OAI-MT]` for general non-CM `A` only, classical `[Del82, Poh68, Yu15]` for CM `A`, and unipotent `exp` torsor trivialization; stage construction and dimension identification remain outside Lean).
- `lem_4_1_2_rank_and_integral_freeness` (`L41_2b`) & `lem_4_2_2_hodge_character_sums_and_mt_dim` (`L42_2`): exact eigenspace dimensions `φ(n)/2`, explicit `ℤ`-basis `x ↦ [x]` on `Z_n`, torsion-freeness of `U_ℤ(n)`, CM type `Φ_d`, odd character formula `χ̄(λ) = (2 - χ(2)) B_{1,χ̄}`, and active-character count `1 + φ(n)/2` given `WashingtonNonvanishing n` (classical `[Was97, Thm. 4.9 & Cor. 4.4]`).
- `lem_4_1_3_gamma_upper_bound` (`L41_3`): canonical surjection `U_n^- ↠ V̄_n` and upper bound `trdeg ≤ 1 + φ(n)/2` for an abstract tuple of units `v` satisfying `hrel` (the reflection/Gauss relation hypothesis on `v`) and `WashingtonNonvanishing n` (instantiation at actual complex `Γ(a/n)` values remains outside Lean).
- `thm_1_2_1_square_root_saturation` (`T12_1a`): `2 • latticeSat(R_n) ≤ R_n` and `rank_ℚ(ℤ^n / latticeSat(R_n)) = 1 + dim(U_n^-)` given torsion-freeness of `U_ℤ(n)`.
- `thm_1_2_1_binomial_ideal_generation` (`T12_1b`): `ker(ψ_v) = latticeSat(R_n)` and exact square-root saturated binomial ideal generation from all five explicit premises: `hrel`, `hker_sat`, `hsat2` (`2 • latticeSat(R_n) ≤ R_n`), `hrank_sat`, and `htrdeg`.
- `thm_1_2_1_rohrlich_lang_main` (`T12_1`): level-`n` Rohrlich–Lang assembly on an abstract unit tuple `v` taking `hrel`, `hker_sat`, `WashingtonNonvanishing n`, containment `K_A ≤ L_n`, and active-character orbit bound `hOrbit` (`[OAI-Mon]` + classical `[Poh68, Yu15, Del82, Was97, GR78]`), combining Lemma 4.2(2) and Lemma 4.1(2)–(3) to deduce exact `trdeg = 1 + φ(n)/2`, canonical isomorphism `U_n^- ≃ V̄_n`, odd-basis algebraic independence transfer, `2 • latticeSat(R_n) ≤ R_n`, and exact binomial ideal generation (instantiation at actual `Γ(a/n)` values and global arbitrary-`x` translation remain outside Lean).
- `thm_1_2_2_gamma_mtm_linear_disjointness` (`T12_2`): generic linear disjointness transfer, exact rank addition, and ideal scalar extension presupposing algebraic extension on the left (`IsAlgebraicOver`), pure transcendence on each mixed stage (`IsPurelyTranscendentalOver`), pairwise `LinearDisjoint` of the smaller period fields from each mixed stage, and directedness of both families.
- `ex_5_1_gamma_triplication_identity` (`E51_b`): exact squared real Gamma identity at `n = 12` given Gauss triplication at `1/4` (`DLMF 5.5.6`, classical).
- `ex_5_3_joint_gamma_mtm_independence` (`E53`): generic joint algebraic independence over `Qbar` of `{piVal} ∪ g ∪ Y` given transcendental `piVal`, two families `g` and `Y` each algebraically independent over `Qbar(piVal)`, and `LinearDisjoint` over `Qbar(piVal)` (concrete log/zeta/Gamma period instances remain outside Lean).

## What is NOT formalized (4 explicit unmapped rows in `CLAIM_MAP.tsv` + geometric/specialization layers)
- `S3_motivic`: motivic Tannakian categories, compatible presentations, `2`-adic monodromy, period orbit bound (`[Goe26a, OAI-Mon]`, `[OAI-MT]` for general non-CM `A` only, `[Del82, Poh68, Yu15]` classical; unipotent `exp` torsor trivialization).
- `S4_was97`: the analytic connection formulas relating `L(1, χ)` to the even log-sine sum and odd generalized Bernoulli sum `B_{1,χ}` (`[Was97, Thm. 4.9 & Cor. 4.4]`; note that Mathlib `v4.35.0` already proves `DirichletCharacter.LFunction_apply_one_ne_zero` for `χ ≠ 1`, while those connection formulas are outside this formalization).
- `S4_curve`: complex algebraic geometry of `C_d: y^d = x(1-x)`, `H^1_{dR}(C_d)`, Pochhammer Beta contour integration (`[WW27]`), and `J(C_d)` CM isogeny / Mumford–Tate cocharacter identification (`[GR78, KR78]`).
- `S5_kub79b`: parenthetical remark citing Kubert's exact `𝔽₂`-rank `2^{t-1}-1` and stability (`[Kub79b, §4]`), plus arbitrary-`x` global translation reduction to common denominator `n ≥ 3`.
- **Algebraic-group dimension rules & concrete period instantiations:** the algebraic-group fiber-product dimension rules (`hdim_fiber`, `hdim_H`) and closedness/reductive–unipotent non-overlap (`AlgebraicGoursatTriviality`) in Lemma 2.1, the specialization of abstract unit tuples `v` at actual complex `Γ(a/n)` values (`L41_3`, `T12_1`), the global translation ideal, and the concrete `E53` log/zeta/Gamma transcendence instances remain outside Lean (while concrete `Real.Gamma` values do appear in both the denominator recurrence `lem_4_2_1_cyclic_curve_counts_and_beta` [`L42_1`] and the level-12 identity `ex_5_1_gamma_triplication_identity` [`E51_b`, given Gauss triplication], those are algebraic/analytic identities rather than transcendence specializations).

## Route differences from the printed proof
- **Theorem 1.2(1) square-root saturation (`SaturationIdeal.lean`):** Constructs the explicit `ℤ`-linear map `phiMap n : ℤ^n → ℤ × (U_ℤ(n) ⧸ W_n)` and proves `LinearMap.ker (phiMap n) = relationLattice n` directly via a universal descent lemma on reflection-symmetric tuples, immediately yielding `2 • latticeSat(R_n) ≤ R_n` from torsion-freeness of `U_ℤ(n)` without needing an auxiliary matrix-rank calculation.

## File map
- `RohrlichLang/Defs/Core.lean` — frozen mathematical definitions (`kernelSlice`, `AlgebraicGoursatTriviality`, `AbelianMTMStageData`, `Qn`, `UZ`, `UQ`, `kubertSet`, `WashingtonNonvanishing`, `omegaSet`, `holoOmegaSet`, `isActiveHodgeChar`, `relationLattice`, `latticeSat`, `delta12`)
- `RohrlichLang/Proofs/Goursat.lean` — `L21_slice`, `L21_iso`, `L21_idcomp`, `L21_main`
- `RohrlichLang/Proofs/Disjointness.lean` — `T11_squeeze`, `T11_pure`, `T11_dir`, `T11_cons`, `T11_main`, `R31_pure`
- `RohrlichLang/Proofs/Kubert.lean` — `L41_1`, `L41_2a`, `L41_2b`, `L41_3`
- `RohrlichLang/Proofs/CyclicCurves.lean` — `L42_1`, `L42_2`
- `RohrlichLang/Proofs/SaturationIdeal.lean` — `T12_1a`, `T12_1b`, `T12_1`, `T12_2`, `E53`
- `RohrlichLang/Proofs/Examples.lean` — `E51_a`, `E51_b`, `E52`
- `RohrlichLang/Paper/Statements.lean` — all 24 mapped paper statements (`FROZEN_STATEMENTS_SHA256SUMS`)
- `RohrlichLang.lean` — empty root aggregator module

## Verification record

Whole-tree independent verification ran on commit `223b8f3bffa33fe096db81e7177ed7379164c3ba` (Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `v4.35.0`, root tree `668fd5285ed779f6f478a81ca77b8ee2d730605c`, `lean/` tree `8fa8e1c3185ab20807594ebd7c8df74a74b4a4a1`, `comparator/` tree `8330799bdfa49abc41b790f57c74defacaf0a88d`); subsequent commits add only `lean/WHAT_TO_READ.md` and `lean/PROOF_STEPS.tsv` with zero changes to any `.lean`, `.json`, `.toml`, `CLAIM_MAP.tsv`, `AUDIT.md`, `FROZEN_STATEMENTS_SHA256SUMS`, `scripts/`, or `comparator/` file:

- **Clean build & foundation audit (`bash scripts/check.sh`):** PASS from empty build (`3,570` build jobs, `3,569` audit jobs, `93.74 s` on 16 threads, peak RSS `4,221,980 KiB`; `110` warnings incl. `50` module-mode notices, `0` errors). Separate `Probe.lean` inventory of all `58` public theorem/lemma names (`55` standard 3 axioms, `2` `propext`/`Quot.sound`, `1` none); all `24` mapped declarations agree exactly with `AUDIT.md` (`23` standard 3 axioms `propext`, `Classical.choice`, `Quot.sound`; `lem_2_1_kernel_slice_surj` uses `propext`, `Quot.sound`), and all `24` proof and Challenge signatures match frozen `cb06498`.
- **Module kernel replay:** All `8` declaration-bearing modules replayed cleanly with `leanchecker`; root `RohrlichLang` confirmed empty.
- **Six independent full-library export checker runs (`887` name requests, `881` distinct names with `6` structurally identical repeated helpers verified by comparing module data, `0` missing, `64,448` export records, `494,814,153` bytes, export SHA-256 `2c614b5a6d76cc20c860f1e53013689e07a979bf4d3afdd761e9fdbbedadc2d7`, declaring only `propext`, `Quot.sound`, `Classical.choice`):**
  - `leanchecker --from-export`: accepted (`142 s`, no count printed).
  - `leanchecker-paranoid --from-export`: accepted (`179 s`, no count printed).
  - `lean4lean --import`: accepted (`64,445` declarations, `173 s`).
  - bundled `nanoda`: accepted (`66,903` declarations, `48 s`, zero typechecking errors, one pretty-printer message `"Unable to print axioms"`).
  - `con-leche` in verified mode: accepted (`64,448` declarations, `148 s`).
  - `con-ron` in verified mode: accepted (`64,448` declarations, `34 s`).
- **Three `lake comparator` runs against `comparator/Challenge.lean` (`24` declarations, `0` definition holes, `3` permitted standard foundations; all `24` target names matched in order in both challenge and solution exports, all sandboxed subprocesses exited `0`, output `"Your solution is okay!"`):**
  1. Standard mode (`Lean` default kernel): PASS (`322.16 s`).
  2. Paranoid mode (`Lean` paranoid, `lean4lean`, bundled `nanoda`, `con-leche`, `con-ron`, `Lean` default): PASS (`625.44 s`).
  3. Standalone external `nanoda 0.4.32` (SHA-256 `9b5b5be43b3f7d205ffaf4205a7cf1d537ab7cfd3c8414bf4114638bb0a5cb31`) + `Lean` default: PASS (`246.37 s`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
