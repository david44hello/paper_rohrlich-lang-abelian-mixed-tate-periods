/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Formalized mathematical statements for:
  "The Rohrlich--Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint".

Proof bodies live under `RohrlichLang/Proofs/` and are linked here.
-/

import RohrlichLang.Defs.Core
import RohrlichLang.Proofs.Goursat
import RohrlichLang.Proofs.Disjointness
import RohrlichLang.Proofs.SaturationIdeal
import RohrlichLang.Proofs.Kubert
import RohrlichLang.Proofs.CyclicCurves
import RohrlichLang.Proofs.Examples

noncomputable section

namespace RohrlichLang.Statements

open scoped BigOperators TensorProduct
open RohrlichLang

/-! ### Section 2: Reductive–Unipotent Goursat Fiber-Product Lemma (`Lemma 2.1`) -/

/-- **Lemma 2.1, Step (a) (Kernel Slice Projection Surjectivity).**
For any subgroup `G ≤ M ×_Q H` with surjective projections `p₁ : G → M` and `p₂ : G → H`,
the kernel slice `G₁ := G ∩ (ker μ × ker ν)` projects surjectively onto both `ker μ` and `ker ν`. -/
theorem lem_2_1_kernel_slice_surj
    {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H))
    (hG : G ≤ fiberProduct μ ν)
    (hp1 : Function.Surjective (fstRestrict G))
    (hp2 : Function.Surjective (sndRestrict G)) :
    (∀ m : μ.ker, ∃ u : ν.ker, (m.1, u.1) ∈ kernelSlice μ ν G) ∧
    (∀ u : ν.ker, ∃ m : μ.ker, (m.1, u.1) ∈ kernelSlice μ ν G) :=
  RohrlichLang.Proofs.lem_2_1_kernel_slice_surj_proved μ ν G hG hp1 hp2

/-- **Lemma 2.1, Step (b) (Canonical Goursat Isomorphism `M¹ / N₁ ≃* U / N₂`).**
For `G ≤ M ×_Q H` with surjective projections `p₁, p₂`, the Goursat kernels `N₁ = goursatLeftNormal μ G`
and `N₂ = goursatRightNormal ν G` are normal in `ker μ` and `ker ν`, and `G₁` induces the canonical
group isomorphism `φ : ker μ ⧸ N₁ ≃* ker ν ⧸ N₂` sending `[m] ↦ [u]` whenever `(m, u) ∈ G₁`. -/
theorem lem_2_1_goursat_iso
    {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H))
    (hG : G ≤ fiberProduct μ ν)
    (hp1 : Function.Surjective (fstRestrict G))
    (hp2 : Function.Surjective (sndRestrict G)) :
    ∃ (hN₁ : (goursatLeftNormal μ G).Normal) (hN₂ : (goursatRightNormal ν G).Normal),
      letI := hN₁; letI := hN₂
      ∃ φ : (μ.ker ⧸ goursatLeftNormal μ G) ≃* (ν.ker ⧸ goursatRightNormal ν G),
        ∀ (m : μ.ker) (u : ν.ker), (m.1, u.1) ∈ kernelSlice μ ν G →
          φ (QuotientGroup.mk m) = QuotientGroup.mk u :=
  RohrlichLang.Proofs.lem_2_1_goursat_iso_proved μ ν G hG hp1 hp2

/-- **Lemma 2.1, Step (c) (Identity-Component Quotient Reduction).**
If a subgroup `M₁_id ≤ M₁` maps surjectively onto `M₁ / N₁`, then `M₁ / N₁ ≃* U / N₂` restricts to
a quotient isomorphism `M₁_id / (N₁ ∩ M₁_id) ≃* U / N₂`. -/
theorem lem_2_1_identity_component_reduction
    {M₁ U : Type*} [Group M₁] [Group U]
    (M₁_id : Subgroup M₁)
    (N₁ : Subgroup M₁) [N₁.Normal]
    (N₂ : Subgroup U) [N₂.Normal]
    (hsurj : Function.Surjective ((QuotientGroup.mk' N₁).comp M₁_id.subtype))
    (hiso : M₁ ⧸ N₁ ≃* U ⧸ N₂) :
    Nonempty ((M₁_id ⧸ N₁.subgroupOf M₁_id) ≃* (U ⧸ N₂)) :=
  RohrlichLang.Proofs.lem_2_1_identity_component_reduction_proved M₁_id N₁ N₂ hsurj hiso

/-- **Lemma 2.1 (Reductive–Unipotent Goursat Fiber Product — Group & Dimension Deduction).**
Given `G ≤ M ×_Q H` with surjective projections onto `M` and `H`, the specific closed-quotient
triviality hypothesis `AlgebraicGoursatTriviality μ ν G`, and the algebraic-group dimension
identities `hdim_fiber` and `hdim_H` (both external to Lean), we deduce `G₁ = ker μ × ker ν`,
`G = M ×_Q H`, and `dim G = dim M + dim U`. -/
theorem lem_2_1_reductive_unipotent_goursat
    {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H))
    (hG : G ≤ fiberProduct μ ν)
    (hp1 : Function.Surjective (fstRestrict G))
    (hp2 : Function.Surjective (sndRestrict G))
    (hTriv : AlgebraicGoursatTriviality μ ν G)
    (dimM dimU dimH dimGm dimG : ℕ)
    (hdim_fiber : G = fiberProduct μ ν → dimG + dimGm = dimM + dimH)
    (hdim_H : dimH = dimU + dimGm) :
    kernelSlice μ ν G = μ.ker.prod ν.ker ∧
    G = fiberProduct μ ν ∧
    dimG = dimM + dimU :=
  RohrlichLang.Proofs.lem_2_1_reductive_unipotent_goursat_proved
    μ ν G hG hp1 hp2 hTriv dimM dimU dimH dimGm dimG hdim_fiber hdim_H

/-! ### Section 3: Orbit Squeeze, Pure-Transcendental Localization, and Theorem 1.1 -/

/-- **Theorem 1.1, Step 3 (Unconditional Transcendence-Degree Orbit Squeeze).**
For intermediate fields `k₀ ≤ K₁, K₂` inside `L / Qbar` with `trdeg_{Qbar}(k₀) = 1`,
`dimM + dimU ≤ trdeg_{Qbar}(K₁ ⊔ K₂)`, `trdeg_{Qbar}(K₁) ≤ dimM`, and
`trdeg_{Qbar}(K₂) ≤ 1 + dimU`, equality holds at every step and `trdeg_{K₁}(K₁ ⊔ K₂) = dimU`. -/
theorem thm_1_1_step3_orbit_squeeze
    {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    (k₀ K₁ K₂ : IntermediateField Qbar L)
    (hk1 : k₀ ≤ K₁) (hk2 : k₀ ≤ K₂)
    (dimM dimU : ℕ)
    (hk0 : Algebra.trdeg Qbar k₀ = 1)
    (hlower : ((dimM + dimU : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar (K₁ ⊔ K₂ : IntermediateField Qbar L))
    (hupper1 : Algebra.trdeg Qbar K₁ ≤ (dimM : Cardinal))
    (hupper2 : Algebra.trdeg Qbar K₂ ≤ ((1 + dimU : ℕ) : Cardinal)) :
    Algebra.trdeg Qbar K₁ = (dimM : Cardinal) ∧
    Algebra.trdeg Qbar K₂ = ((1 + dimU : ℕ) : Cardinal) ∧
    Algebra.trdeg Qbar (K₁ ⊔ K₂ : IntermediateField Qbar L) = ((dimM + dimU : ℕ) : Cardinal) ∧
    relTrdeg (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) = ((dimM - 1 + dimU : ℕ) : Cardinal) ∧
    relTrdeg hk1 + relTrdeg hk2 = relTrdeg (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) ∧
    relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) = (dimU : Cardinal) :=
  RohrlichLang.Proofs.thm_1_1_step3_orbit_squeeze_proved
    k₀ K₁ K₂ hk1 hk2 dimM dimU hk0 hlower hupper1 hupper2

/-- **Theorem 1.1, Step 4a–4b (Pure-Transcendental Localization Upgrade to Linear Disjointness).**
If `K₂ = k₀(y₁, ..., y_ρ)` is generated over `k₀` by `ρ` elements and
`trdeg_{K₁}(K₁ ⊔ K₂) = ρ`, then `y₁, ..., y_ρ` are algebraically independent over `K₁` and
`K₁` and `K₂` are linearly disjoint over `k₀` inside `L`. -/
theorem thm_1_1_step4_pure_transc_linear_disjoint
    {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    (K₁ K₂ : IntermediateField k₀ L) {ρ : ℕ} (y : Fin ρ → L)
    (hK2 : IntermediateField.adjoin k₀ (Set.range y) = K₂)
    (htrdeg : relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) = (ρ : Cardinal)) :
    AlgebraicIndependent K₁ y ∧ K₁.LinearDisjoint K₂ :=
  RohrlichLang.Proofs.thm_1_1_step4_pure_transc_linear_disjoint_proved K₁ K₂ y hK2 htrdeg

/-- **Theorem 1.1, Step 4c (Directed-Union Preservation of Linear Disjointness).**
If `{K₂ i}_{i ∈ ι}` is a nonempty directed family of intermediate fields of `L / k₀` and
`K₁` is linearly disjoint from each `K₂ i` over `k₀`, then `K₁` is linearly disjoint from
the directed union `⨆ i, K₂ i` over `k₀`. -/
theorem thm_1_1_directed_union_linear_disjoint
    {k₀ L ι : Type*} [Field k₀] [Field L] [Algebra k₀ L] [Nonempty ι]
    (K₁ : IntermediateField k₀ L) (K₂ : ι → IntermediateField k₀ L)
    (hdir : Directed (· ≤ ·) K₂)
    (hdisj : ∀ i, K₁.LinearDisjoint (K₂ i)) :
    K₁.LinearDisjoint (⨆ i, K₂ i : IntermediateField k₀ L) :=
  RohrlichLang.Proofs.thm_1_1_directed_union_linear_disjoint_proved K₁ K₂ hdir hdisj

/-- **Theorem 1.1 & Theorem 1.2(2) Consequences (Joint Independence, Rank Addition, Ideal Extension).**
If `K₁` and `K₂` are linearly disjoint over `k₀` inside `L`, then:
(1) any `k₀`-algebraically independent families in `K₁` and `K₂` are jointly algebraically independent;
(2) for finite `k₀`-algebraically independent `x : Fin s → L` in `K₁` and any finite `y : Fin m → L`
    in `K₂`, `trdeg_{k₀}(k₀(x, y)) = s + trdeg_{k₀}(k₀(y))`;
(3) for any tuple `y : ι₂ → L` in `K₂`, `vanishingIdeal K₁ y = extendIdeal (vanishingIdeal k₀ y)`. -/
theorem thm_1_1_linear_disjoint_consequences
    {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    (K₁ K₂ : IntermediateField k₀ L) (hdisj : K₁.LinearDisjoint K₂) :
    (∀ {ι₁ ι₂ : Type*} (x : ι₁ → L) (y : ι₂ → L),
      (∀ i, x i ∈ K₁) → (∀ j, y j ∈ K₂) →
      AlgebraicIndependent k₀ x → AlgebraicIndependent k₀ y →
      AlgebraicIndependent k₀ (Sum.elim x y)) ∧
    (∀ {s m : ℕ} (x : Fin s → L) (y : Fin m → L),
      (∀ i, x i ∈ K₁) → (∀ j, y j ∈ K₂) →
      AlgebraicIndependent k₀ x →
      Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range x ∪ Set.range y)) =
        (s : Cardinal) + Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range y))) ∧
    (∀ {ι₂ : Type*} (y : ι₂ → L), (∀ j, y j ∈ K₂) →
      vanishingIdeal K₁ y = extendIdeal (vanishingIdeal k₀ y)) :=
  RohrlichLang.Proofs.thm_1_1_linear_disjoint_consequences_proved K₁ K₂ hdisj

/-- **Theorem 1.1 (Conditional Directed-Stage Linear Disjointness Deduction).**
Given a directed family `{K₂ i}` over `k₀` and stage data `D i : AbelianMTMStageData Qbar L k₀ K₁ (K₂ i)`
at every stage (carrying the external motivic/monodromy/torsor inputs of Section 3), `K₁` and
`⨆ i, K₂ i` are linearly disjoint over `k₀` and preserve joint algebraic independence. -/
theorem thm_1_1_abelian_mtm_linear_disjointness
    {Qbar L ι : Type*} [Field Qbar] [Field L] [Algebra Qbar L] [Nonempty ι]
    (k₀ K₁ : IntermediateField Qbar L)
    (hk1 : k₀ ≤ K₁)
    (K₂ : ι → IntermediateField Qbar L)
    (hk2 : ∀ i, k₀ ≤ K₂ i)
    (hdir : Directed (· ≤ ·) K₂)
    (D : ∀ i, AbelianMTMStageData Qbar L k₀ K₁ (K₂ i)) :
    (asIntermediateFieldOver hk1).LinearDisjoint
      (⨆ i, asIntermediateFieldOver (hk2 i) : IntermediateField k₀ L) ∧
    (∀ {ι₁ ι₂ : Type*} (x : ι₁ → L) (y : ι₂ → L),
      (∀ a, x a ∈ K₁) → (∀ b, y b ∈ (⨆ i, asIntermediateFieldOver (hk2 i) : IntermediateField k₀ L)) →
      AlgebraicIndependent k₀ x → AlgebraicIndependent k₀ y →
      AlgebraicIndependent k₀ (Sum.elim x y)) :=
  RohrlichLang.Proofs.thm_1_1_abelian_mtm_linear_disjointness_proved k₀ K₁ hk1 K₂ hk2 hdir D

/-- **Remark 3.1 (Relative Algebraic Closure and Intersection Obstruction).**
(1) If `K₂ / k₀` is purely transcendental, then `k₀` is algebraically closed in `K₂`.
(2) Linear disjointness over `k₀` fails whenever `K₁ ∩ K₂` properly contains `k₀`. -/
theorem rem_3_1_pure_abelian_obstruction
    {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L] :
    (∀ (K₂ : IntermediateField k₀ L) (ρ : ℕ),
      IsPurelyTranscendentalOver k₀ K₂ ρ →
      ∀ α : L, α ∈ K₂ → IsAlgebraic k₀ α → α ∈ (⊥ : IntermediateField k₀ L)) ∧
    (∀ (K₁ K₂ : IntermediateField k₀ L),
      (∃ α : L, α ∈ K₁ ∧ α ∈ K₂ ∧ α ∉ (⊥ : IntermediateField k₀ L)) →
      ¬ K₁.LinearDisjoint K₂) :=
  RohrlichLang.Proofs.rem_3_1_pure_abelian_obstruction_proved

/-! ### Section 4: Universal Odd Distributions (`Lemma 4.1`) and Cyclic Curves (`Lemma 4.2`) -/

/-- **Lemma 4.1(1) (Kubert Generating Set Cardinality and Integral Spanning).**
For every `n ≥ 3`, `Z_n = kubertSet n ⊂ Q_n` has cardinality `φ(n)`, `{[x] : x ∈ Z_n}` spans
`U_ℤ(n)` over `ℤ`, and `dim_ℚ(𝒰_n) ≤ φ(n)`. -/
theorem lem_4_1_1_kubert_span
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (kubertSet n).card = n.totient ∧
    Submodule.span ℤ (uzClass n '' (kubertSet n : Set (Qn n))) = ⊤ ∧
    Module.finrank ℚ (UQ n) ≤ n.totient :=
  RohrlichLang.Proofs.lem_4_1_1_kubert_span_proved n hn

/-- **Lemma 4.1(2a) (Even and Odd Distribution Relations).**
For every `n ≥ 3`, `f₀` and `h_a = g_a - g_1` are even distributions, and `b_a(x) = B₁(⟨a x⟩)`
(`b_a(0) = 0`) are odd distributions satisfying all distribution relations for `m ∣ n`, `x ∈ m Q_n`. -/
theorem lem_4_1_2_even_odd_distributions
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    (∀ x : Qn n, evenIndicatorDist n (-x) = evenIndicatorDist n x) ∧
    (∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), evenIndicatorDist n y =
        evenIndicatorDist n x) ∧
    (∀ a : (ZMod n)ˣ, ∀ x : Qn n, evenLogSinDiff n a (-x) = evenLogSinDiff n a x) ∧
    (∀ a : (ZMod n)ˣ, ∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), evenLogSinDiff n a y =
        evenLogSinDiff n a x) ∧
    (∀ a : (ZMod n)ˣ, ∀ x : Qn n, oddBernoulliDist n a (-x) = -oddBernoulliDist n a x) ∧
    (∀ a : (ZMod n)ˣ, ∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), oddBernoulliDist n a y =
        oddBernoulliDist n a x) :=
  RohrlichLang.Proofs.lem_4_1_2_even_odd_distributions_proved n hn

/-- **Lemma 4.1(2b) (Exact Eigenspace Dimensions and Integral Freeness on `Z_n`).**
Given `WashingtonNonvanishing n` (`[Was97, Thm. 4.9 & Cor. 4.4]`), for every `n ≥ 3`:
`𝒰_n = 𝒰_n^+ ⊕ 𝒰_n^-`, `dim_ℚ(𝒰_n^+) = dim_ℚ(𝒰_n^-) = φ(n)/2`, `dim_ℚ(𝒰_n) = φ(n)`, and
`U_ℤ(n)` is a free `ℤ`-module with explicit `ℤ`-basis `x ↦ uzClass n x.1` indexed by `kubertSet n`
(in particular, `U_ℤ(n)` is torsion-free). -/
theorem lem_4_1_2_rank_and_integral_freeness
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hWas : WashingtonNonvanishing n) :
    IsCompl (UQPlus n) (UQMinus n) ∧
    Module.finrank ℚ (UQPlus n) = n.totient / 2 ∧
    Module.finrank ℚ (UQMinus n) = n.totient / 2 ∧
    Module.finrank ℚ (UQ n) = n.totient ∧
    (∃ b : Module.Basis (kubertSet n) ℤ (UZ n), ∀ x : kubertSet n, b x = uzClass n x.1) ∧
    Module.IsTorsionFree ℤ (UZ n) :=
  RohrlichLang.Proofs.lem_4_1_2_rank_and_integral_freeness_proved n hn hWas

/-- **Lemma 4.1(3) (Canonical Gamma Map Factorization and Transcendence-Degree Upper Bound).**
Let `v : Fin n → Lˣ` satisfy `relationLattice n hn ≤ multRelKernel v`. Then the canonical map
sending `[x]^- ↦ gammaQuotClass v x` defines a surjective `ℚ`-linear map `φ : 𝒰_n^- ↠ V̄_n`,
giving `dim_ℚ(V̄_n) ≤ φ(n)/2` and
`trdeg_{Qbar}(Qbar(v₀, ..., v_{n-1})) ≤ 1 + dim_ℚ(V̄_n) ≤ 1 + φ(n)/2`. -/
theorem lem_4_1_3_gamma_upper_bound
    {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (v : Fin n → Lˣ)
    (hrel : relationLattice n hn ≤ multRelKernel (Qbar := Qbar) v)
    (hWas : WashingtonNonvanishing n) :
    ∃ φ : UQMinus n →ₗ[ℚ] gammaQuotSpace (Qbar := Qbar) v,
      Function.Surjective φ ∧
      (∀ x : Qn n, φ ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩ =
        gammaQuotClass (Qbar := Qbar) v x) ∧
      Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) ≤ n.totient / 2 ∧
      Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))) ≤
        ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) ∧
      ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) ≤
        ((1 + n.totient / 2 : ℕ) : Cardinal) :=
  RohrlichLang.Proofs.lem_4_1_3_gamma_upper_bound_proved n hn v hrel hWas

/-- **Lemma 4.2(1) (Combinatorial Index Counts and Real Gamma Denominator Recurrence).**
For every `d ≥ 3` with `κ = gcd(d, 2)`: `|Ω_d| = d - κ` is even, `|holoOmegaSet d| = (d - κ)/2`,
and for every `k ∈ Ω_d`, `Γ(2 - 2k/d)` reduces to `(1 - 2k/d) Γ(1 - 2k/d)` when `2k < d` and
`Γ((2d - 2k)/d)` when `2k > d`. (Complex algebraic geometry of `C_d` and Pochhammer integration
are outside Lean.) -/
theorem lem_4_2_1_cyclic_curve_counts_and_beta
    (d : ℕ) (hd : 3 ≤ d) :
    (omegaSet d).card = d - kappa d ∧
    2 ∣ (d - kappa d) ∧
    (holoOmegaSet d).card = (d - kappa d) / 2 ∧
    ∀ k ∈ omegaSet d,
      Real.Gamma (2 - 2 * (k : ℝ) / (d : ℝ)) =
        if 2 * k < d then
          (1 - 2 * (k : ℝ) / (d : ℝ)) * Real.Gamma (1 - 2 * (k : ℝ) / (d : ℝ))
        else
          Real.Gamma (((2 * d - 2 * k : ℕ) : ℝ) / (d : ℝ)) :=
  RohrlichLang.Proofs.lem_4_2_1_cyclic_curve_counts_and_beta_proved d hd

/-- **Lemma 4.2(2) (CM Type Character Sums and Active Character Count `1 + φ(n)/2`).**
For every `n ≥ 3`:
(1) For `d ≥ 3`, `Φ_d = cmType d` is a CM type of cardinality `φ(d)/2`;
(2) Nontrivial even characters satisfy `hodgeCharEval χ = 0`;
(3) The trivial character satisfies `hodgeCharEval 1 = φ(n)/2 ≠ 0`;
(4) Every primitive odd character `χ` of conductor `d₀ ∣ n` satisfies `3 ≤ d₀`, `d₀ % 4 ≠ 2`,
    `hodgeCharEval χ = (2 - χ 2) * genBernoulli1 χ⁻¹`, and `2 - χ 2 ≠ 0`;
(5) Given `WashingtonNonvanishing n`, `{χ | isActiveHodgeChar n χ} = {χ | χ = 1 ∨ χ.Odd}`, and
    its exact cardinality `Set.ncard {χ | isActiveHodgeChar n χ}` equals `1 + φ(n)/2`. -/
theorem lem_4_2_2_hodge_character_sums_and_mt_dim
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hWas : WashingtonNonvanishing n) :
    (∀ (d : ℕ) [NeZero d], 3 ≤ d →
      Disjoint (cmType d) ((cmType d).image (fun k => -k)) ∧
      (cmType d) ∪ ((cmType d).image (fun k => -k)) = Finset.univ ∧
      (cmType d).card = d.totient / 2) ∧
    (∀ (d : ℕ) [NeZero d], 3 ≤ d →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → χ.Even → hodgeCharEval χ = 0) ∧
    (hodgeCharEval (1 : DirichletCharacter ℂ n) = ((n.totient / 2 : ℕ) : ℂ) ∧
      hodgeCharEval (1 : DirichletCharacter ℂ n) ≠ 0) ∧
    (∀ (d₀ : ℕ) [NeZero d₀], d₀ ∣ n →
      ∀ χ : DirichletCharacter ℂ d₀, χ.IsPrimitive → χ.Odd →
        3 ≤ d₀ ∧ d₀ % 4 ≠ 2 ∧
        hodgeCharEval χ = (2 - χ (2 : ZMod d₀)) * genBernoulli1 χ⁻¹ ∧
        (2 - χ (2 : ZMod d₀)) ≠ 0) ∧
    (∀ χ : DirichletCharacter ℂ n, isActiveHodgeChar n χ ↔ (χ = 1 ∨ χ.Odd)) ∧
    Set.ncard { χ : DirichletCharacter ℂ n | isActiveHodgeChar n χ } = 1 + n.totient / 2 :=
  RohrlichLang.Proofs.lem_4_2_2_hodge_character_sums_and_mt_dim_proved n hn hWas

/-! ### Section 5: Square-Root Saturation (`q ≤ 2`), Binomial Ideal, Theorem 1.2, Examples 5.1–5.3 -/

/-- **Theorem 1.2(1), Part A (Exact `2`-Torsion Saturation Bound `2 · Sat(R_n) ⊆ R_n`).**
Given torsion-freeness of `U_ℤ(n)`, for every `n ≥ 3`:
- `2 • δ ∈ R_n` for all `δ ∈ Sat(R_n)` (elementary abelian `2`-group `Sat(R_n)/R_n`);
- `dim_ℚ((ℤ^n / Sat(R_n)) ⊗_ℤ ℚ) = 1 + dim_ℚ(𝒰_n^-)`. -/
theorem thm_1_2_1_square_root_saturation
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (htf : Module.IsTorsionFree ℤ (UZ n)) :
    (∀ δ ∈ latticeSat (relationLattice n hn), (2 : ℤ) • δ ∈ relationLattice n hn) ∧
    Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn))) =
      1 + Module.finrank ℚ (UQMinus n) :=
  RohrlichLang.Proofs.thm_1_2_1_square_root_saturation_proved n hn htf

/-- **Theorem 1.2(1), Part B (Multiplicative Relation Kernel & Saturated Binomial Ideal Generation).**
Unconditional algebraic deduction: for any `n ≥ 3` and nonzero tuple `v : Fin n → Lˣ` satisfying
`R_n ≤ ker(ψ_v)`, `2 · Sat(R_n) ⊆ R_n`, `rank_ℚ(ℤ^n / Sat(R_n)) = σ = trdeg_{Qbar}(Qbar(v))`,
and saturation of `ker(ψ_v)`, we have `ker(ψ_v) = Sat(R_n)` and
`I_{Qbar}(v) = binomialIdeal Qbar v (Sat R_n) = binomialIdeal Qbar v {δ | 2δ ∈ R_n}`. -/
theorem thm_1_2_1_binomial_ideal_generation
    {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (v : Fin n → Lˣ)
    (σ : ℕ)
    (hrel : relationLattice n hn ≤ multRelKernel (Qbar := Qbar) v)
    (hsat2 : ∀ δ ∈ latticeSat (relationLattice n hn), (2 : ℤ) • δ ∈ relationLattice n hn)
    (hrank_sat : Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn))) = σ)
    (htrdeg : Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))) =
      (σ : Cardinal))
    (hker_sat : ∀ (q : ℕ) (δ : Fin n → ℤ), 0 < q →
      (q : ℤ) • δ ∈ multRelKernel (Qbar := Qbar) v → δ ∈ multRelKernel (Qbar := Qbar) v) :
    multRelKernel (Qbar := Qbar) v = latticeSat (relationLattice n hn) ∧
    vanishingIdeal Qbar (fun i => (v i : L)) =
      binomialIdeal Qbar (fun i => (v i : L))
        (latticeSat (relationLattice n hn) : Set (Fin n → ℤ)) ∧
    binomialIdeal Qbar (fun i => (v i : L))
        (latticeSat (relationLattice n hn) : Set (Fin n → ℤ)) =
      binomialIdeal Qbar (fun i => (v i : L))
        { δ | (2 : ℤ) • δ ∈ relationLattice n hn } :=
  RohrlichLang.Proofs.thm_1_2_1_binomial_ideal_generation_proved
    n hn v σ hrel hsat2 hrank_sat htrdeg hker_sat

/-- **Theorem 1.2(1) (Conditional Assembly of Positive-Root-Saturated Rohrlich–Lang at Level `n`).**
Takes an intermediate period field `K_A ≤ L_n` (representing `Qbar(P_{A_n})`) together with the
orbit lower bound `#{active characters} ≤ trdeg_{Qbar}(K_A)` (combining `[OAI-Mon]` unrefereed,
CM `[Poh68, Yu15]`, and the cyclic-curve containment `Qbar(P_{A_n}) ⊆ L_n` from Lemma 4.2), plus
`WashingtonNonvanishing n` (`[Was97]`) and functional/saturation hypotheses on `v`.
Inside Lean, applies Lemma 4.2(2) (`#{active characters} = 1 + φ(n)/2`), monotonicity `K_A ≤ L_n`,
Lemma 4.1(2)–(3), `thm_1_2_1_square_root_saturation`, and `thm_1_2_1_binomial_ideal_generation`
to deduce:
- `trdeg_{Qbar}(K_A) = trdeg_{Qbar}(L_n) = 1 + φ(n)/2`;
- canonical `ℚ`-linear bijection `φ : 𝒰_n^- ≃ V̄_n` sending `[x]^- ↦ gammaQuotClass v x`;
- any `s_n`-tuple `a : Fin (φ(n)/2) → Q_n` whose `[a_j]^-` form a `ℚ`-basis of `𝒰_n^-` yields
  values `(v ⟨(a j).val, _⟩)` algebraically independent over `Qbar(v 0)`;
- `ker(ψ_v) = Sat(R_n)`, `2 · Sat(R_n) ⊆ R_n`, and square-root saturated binomial ideal generation. -/
theorem thm_1_2_1_rohrlich_lang_main
    {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (v : Fin n → Lˣ)
    (K_A : IntermediateField Qbar L)
    (hK_A_le : K_A ≤ IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L))))
    (hOrbit : (Set.ncard { χ : DirichletCharacter ℂ n | isActiveHodgeChar n χ } : Cardinal) ≤
      Algebra.trdeg Qbar K_A)
    (hrel : relationLattice n hn ≤ multRelKernel (Qbar := Qbar) v)
    (hker_sat : ∀ (q : ℕ) (δ : Fin n → ℤ), 0 < q →
      (q : ℤ) • δ ∈ multRelKernel (Qbar := Qbar) v → δ ∈ multRelKernel (Qbar := Qbar) v)
    (hWas : WashingtonNonvanishing n) :
    Algebra.trdeg Qbar K_A = ((1 + n.totient / 2 : ℕ) : Cardinal) ∧
    Algebra.trdeg Qbar (IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))) =
      ((1 + n.totient / 2 : ℕ) : Cardinal) ∧
    (∃ φ : UQMinus n →ₗ[ℚ] gammaQuotSpace (Qbar := Qbar) v,
      Function.Bijective φ ∧
      ∀ x : Qn n, φ ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩ =
        gammaQuotClass (Qbar := Qbar) v x) ∧
    (∀ (a : Fin (n.totient / 2) → Qn n),
      (∀ j, a j ≠ 0) →
      LinearIndependent ℚ (fun j => (⟨uqOddProj n (a j), uqOddProj_mem_UQMinus n (a j)⟩ : UQMinus n)) →
      AlgebraicIndependent (IntermediateField.adjoin Qbar {(v 0 : L)})
        (fun j => (v ⟨(a j).val, (a j).val_lt⟩ : L))) ∧
    multRelKernel (Qbar := Qbar) v = latticeSat (relationLattice n hn) ∧
    (∀ δ ∈ latticeSat (relationLattice n hn), (2 : ℤ) • δ ∈ relationLattice n hn) ∧
    vanishingIdeal Qbar (fun i => (v i : L)) =
      binomialIdeal Qbar (fun i => (v i : L))
        { δ | (2 : ℤ) • δ ∈ relationLattice n hn } :=
  RohrlichLang.Proofs.thm_1_2_1_rohrlich_lang_main_proved n hn v K_A hK_A_le hOrbit hrel hker_sat hWas

/-- **Theorem 1.2(2) (Algebraic-Extension & Directed-Union Linear Disjointness Transfer).**
Given directed families `{L_n}` (each algebraic over a subfield `K_A n` containing `k₀`) and
`{K_W i}` (each purely transcendental over `k₀` and linearly disjoint from `K_A n` over `k₀`),
`⨆ n, L_n` and `⨆ i, K_W i` are linearly disjoint over `k₀`, with exact rank addition and ideal
scalar extension. -/
theorem thm_1_2_2_gamma_mtm_linear_disjointness
    {Qbar L ιN ιW : Type*} [Field Qbar] [Field L] [Algebra Qbar L] [Nonempty ιN] [Nonempty ιW]
    (k₀ : IntermediateField Qbar L)
    (K_A L_Gamma_stage : ιN → IntermediateField Qbar L)
    (K_W : ιW → IntermediateField Qbar L)
    (hkA : ∀ n, k₀ ≤ K_A n)
    (hkL : ∀ n, K_A n ≤ L_Gamma_stage n)
    (hkW : ∀ i, k₀ ≤ K_W i)
    (hdirL : Directed (· ≤ ·) L_Gamma_stage)
    (hdirW : Directed (· ≤ ·) K_W)
    (halg : ∀ n, IsAlgebraicOver (hkL n))
    (hpure : ∀ i, ∃ ρ : ℕ, IsPurelyTranscendentalOver k₀ (asIntermediateFieldOver (hkW i)) ρ)
    (hdisj_A : ∀ n i, (asIntermediateFieldOver (hkA n)).LinearDisjoint
      (asIntermediateFieldOver (hkW i))) :
    (⨆ n, asIntermediateFieldOver (le_trans (hkA n) (hkL n)) : IntermediateField k₀ L).LinearDisjoint
      (⨆ i, asIntermediateFieldOver (hkW i) : IntermediateField k₀ L) ∧
    (∀ {s m : ℕ} (g : Fin s → L) (Y : Fin m → L),
      (∀ a, g a ∈ (⨆ n, asIntermediateFieldOver (le_trans (hkA n) (hkL n)) : IntermediateField k₀ L)) →
      (∀ b, Y b ∈ (⨆ i, asIntermediateFieldOver (hkW i) : IntermediateField k₀ L)) →
      AlgebraicIndependent k₀ g →
      Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range g ∪ Set.range Y)) =
        (s : Cardinal) + Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range Y))) ∧
    (∀ {ι₂ : Type*} (Y : ι₂ → L),
      (∀ b, Y b ∈ (⨆ i, asIntermediateFieldOver (hkW i) : IntermediateField k₀ L)) →
      vanishingIdeal (⨆ n, asIntermediateFieldOver (le_trans (hkA n) (hkL n)) : IntermediateField k₀ L) Y =
        extendIdeal (vanishingIdeal k₀ Y)) :=
  RohrlichLang.Proofs.thm_1_2_2_gamma_mtm_linear_disjointness_proved
    k₀ K_A L_Gamma_stage K_W hkA hkL hkW hdirL hdirW halg hpure hdisj_A

/-- **Example 5.1, Part A (Unconditional Level-12 Lattice & Radical Obstruction).**
At `n = 12`: `φ(12)/2 = 2`, `1 + φ(12)/2 = 3`, `2 • δ₁₂ ∈ R₁₂`, `δ₁₂ ∉ R₁₂`, and for every field
`K ⊆ L` with `2 ≠ 0` in `L`, compatible unit tuple `v : Fin 12 → Lˣ`, and `c ∈ K` matching
`v^{δ₁₂}`, the binomial `X₁ X₆ - c X₃ X₄` does not lie in the radical of the bare level-12
functional-equation binomial ideal. -/
theorem ex_5_1_level_12_obstruction :
    (Nat.totient 12 / 2 = 2 ∧ 1 + Nat.totient 12 / 2 = 3) ∧
    (2 : ℤ) • delta12 ∈ relationLattice 12 three_le_twelve ∧
    delta12 ∉ relationLattice 12 three_le_twelve ∧
    (∀ {K L : Type*} [Field K] [Field L] [Algebra K L] [NeZero (2 : L)]
      (v : Fin 12 → Lˣ) (c : K),
      relationLattice 12 three_le_twelve ≤ multRelKernel (Qbar := K) v →
      algebraMap K L c = laurentEval (fun i => (v i : L)) delta12 →
      posRootBinomial K delta12 c ∉
        Ideal.radical (binomialIdeal K (fun i => (v i : L))
          (relationLattice 12 three_le_twelve : Set (Fin 12 → ℤ)))) :=
  RohrlichLang.Proofs.ex_5_1_level_12_obstruction_proved

/-- **Example 5.1, Part B (Exact Level-12 Squared Gamma Identity from Triplication).**
Given Gauss triplication at `x = 1/4` (`DLMF 5.5.6`, `n = 3, z = 1/12`), combined with Mathlib's
built-in real reflection and duplication formulas,
`(Γ(1/12) Γ(6/12))^2 = 2 · 3^{3/4} sin(5π/12) (Γ(3/12) Γ(4/12))^2`. -/
theorem ex_5_1_gamma_triplication_identity
    (hTrip : Real.Gamma (1 / 12) * Real.Gamma (5 / 12) * Real.Gamma (9 / 12) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4)) :
    (Real.Gamma (1 / 12) * Real.Gamma (6 / 12)) ^ 2 =
      2 * (3 : ℝ) ^ (3 / 4 : ℝ) * Real.sin (5 * Real.pi / 12) *
        (Real.Gamma (3 / 12) * Real.Gamma (4 / 12)) ^ 2 :=
  RohrlichLang.Proofs.ex_5_1_gamma_triplication_identity_proved hTrip

/-- **Example 5.2 (Explicit Low-Level Totient Ranks and Odd-Distribution Spans).**
Exact `φ(n)/2` and `1 + φ(n)/2` for `n ∈ {3, 4, 5, 6, 8, 12}`, explicit odd-distribution identities
`[1/6]^- = 2 [1/3]^-` in `𝒰_6` and `[1/12]^- = [1/3]^- + [1/4]^-` in `𝒰_{12}`, and spanning sets
for `𝒰_5^-`, `𝒰_8^-`, `𝒰_{12}^-`. -/
theorem ex_5_2_low_level_bases :
    (Nat.totient 3 / 2 = 1 ∧ 1 + Nat.totient 3 / 2 = 2) ∧
    (Nat.totient 4 / 2 = 1 ∧ 1 + Nat.totient 4 / 2 = 2) ∧
    (Nat.totient 6 / 2 = 1 ∧ 1 + Nat.totient 6 / 2 = 2) ∧
    (Nat.totient 5 / 2 = 2 ∧ 1 + Nat.totient 5 / 2 = 3) ∧
    (Nat.totient 8 / 2 = 2 ∧ 1 + Nat.totient 8 / 2 = 3) ∧
    (Nat.totient 12 / 2 = 2 ∧ 1 + Nat.totient 12 / 2 = 3) ∧
    uqOddProj 6 (1 : Qn 6) = (2 : ℚ) • uqOddProj 6 (2 : Qn 6) ∧
    uqOddProj 12 (1 : Qn 12) = uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (3 : Qn 12) ∧
    (Submodule.span ℚ ({uqOddProj 5 (1 : Qn 5), uqOddProj 5 (2 : Qn 5)} : Set (UQ 5)) =
      UQMinus 5) ∧
    (Submodule.span ℚ ({uqOddProj 8 (1 : Qn 8), uqOddProj 8 (2 : Qn 8)} : Set (UQ 8)) =
      UQMinus 8) ∧
    (Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) =
      UQMinus 12) :=
  RohrlichLang.Proofs.ex_5_2_low_level_bases_proved

/-- **Example 5.3 (Generic Joint Algebraic Independence over `Qbar` via Linear Disjointness).**
If `piVal` is transcendental over `Qbar`, `L_Gamma` and `P_MTM` are linearly disjoint over
`Qbar(piVal)`, and `g` (in `L_Gamma`) and `Y` (in `P_MTM`) are each algebraically independent over
`Qbar(piVal)`, then `{piVal} ∪ range g ∪ range Y` is jointly algebraically independent over `Qbar`. -/
theorem ex_5_3_joint_gamma_mtm_independence
    {Qbar L ι : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    (piVal : L)
    (hpi : Transcendental Qbar piVal)
    (L_Gamma P_MTM : IntermediateField (IntermediateField.adjoin Qbar {piVal}) L)
    (hdisj : L_Gamma.LinearDisjoint P_MTM)
    {s : ℕ} (g : Fin s → L) (Y : ι → L)
    (hg_mem : ∀ a, g a ∈ L_Gamma)
    (hY_mem : ∀ b, Y b ∈ P_MTM)
    (hg_indep : AlgebraicIndependent (IntermediateField.adjoin Qbar {piVal}) g)
    (hY_indep : AlgebraicIndependent (IntermediateField.adjoin Qbar {piVal}) Y) :
    AlgebraicIndependent Qbar (Sum.elim (fun _ : Unit => piVal) (Sum.elim g Y)) :=
  RohrlichLang.Proofs.ex_5_3_joint_gamma_mtm_independence_proved
    piVal hpi L_Gamma P_MTM hdisj g Y hg_mem hY_mem hg_indep hY_indep

end RohrlichLang.Statements
