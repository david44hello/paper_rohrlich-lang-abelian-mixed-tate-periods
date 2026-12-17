/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Core definitions for the formalization of:
  "The Rohrlich--Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint".
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Operations

open scoped BigOperators TensorProduct

namespace RohrlichLang

/-! ### Section 2: Reductive–Unipotent Goursat Fiber Product -/

/-- Fiber product `M ×_Q H = {(m, h) ∈ M × H : μ m = ν h}` as a subgroup of `M × H`. -/
def fiberProduct {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) : Subgroup (M × H) where
  carrier := { p | μ p.1 = ν p.2 }
  mul_mem' {a b} ha hb := by
    show μ (a.1 * b.1) = ν (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by
    show μ 1 = ν 1
    rw [map_one, map_one]
  inv_mem' {a} ha := by
    show μ a.1⁻¹ = ν a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- The kernel slice `G₁ := G ∩ (ker μ × ker ν)` of `G ≤ M × H`. -/
def kernelSlice {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H)) : Subgroup (M × H) :=
  G ⊓ (μ.ker.prod ν.ker)

/-- The left Goursat normal subgroup `N₁ := {m ∈ ker μ : (m, 1) ∈ G₁}` inside `ker μ`. -/
def goursatLeftNormal {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (G : Subgroup (M × H)) : Subgroup μ.ker where
  carrier := { m | (m.1, (1 : H)) ∈ G }
  mul_mem' {a b} ha hb := by
    simpa [Prod.mk_mul_mk] using G.mul_mem ha hb
  one_mem' := G.one_mem
  inv_mem' {a} ha := by
    simpa using G.inv_mem ha

/-- The right Goursat normal subgroup `N₂ := {u ∈ ker ν : (1, u) ∈ G₁}` inside `ker ν`. -/
def goursatRightNormal {M H Q : Type*} [Group M] [Group H] [Group Q]
    (ν : H →* Q) (G : Subgroup (M × H)) : Subgroup ν.ker where
  carrier := { u | ((1 : M), u.1) ∈ G }
  mul_mem' {a b} ha hb := by
    simpa [Prod.mk_mul_mk] using G.mul_mem ha hb
  one_mem' := G.one_mem
  inv_mem' {a} ha := by
    simpa using G.inv_mem ha

/-- Algebraic-group reductive–unipotent non-overlap on the specific Zariski-closed Goursat
quotient pair `(N₁, N₂)` of a closed subgroup `G ≤ M ×_{G_m} H`: once the Goursat isomorphism
`M¹ ⧸ N₁ ≃* U ⧸ N₂` is established, the characteristic-zero algebraic-group fact (outside Lean,
including closedness and algebraicity of the Goursat graph) that `U / N₂` cannot be both
connected unipotent and a reductive quotient of `(M¹)°` unless trivial forces `Subsingleton (U ⧸ N₂)`.
(Quantifying over all abstract normal subgroups would be false over `ℂ` for `M = G_m²`,
`H = G_a × G_m` via `log |z|` and `Re z`.) -/
def AlgebraicGoursatTriviality {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H)) : Prop :=
  ∀ (hN₁ : (goursatLeftNormal μ G).Normal) (hN₂ : (goursatRightNormal ν G).Normal),
    letI := hN₁; letI := hN₂
    Nonempty ((μ.ker ⧸ goursatLeftNormal μ G) ≃* (ν.ker ⧸ goursatRightNormal ν G)) →
      Subsingleton (ν.ker ⧸ goursatRightNormal ν G)

/-- First projection restricted to a subgroup `G ≤ M × H`. -/
def fstRestrict {M H : Type*} [Group M] [Group H] (G : Subgroup (M × H)) : G →* M :=
  (MonoidHom.fst M H).comp G.subtype

/-- Second projection restricted to a subgroup `G ≤ M × H`. -/
def sndRestrict {M H : Type*} [Group M] [Group H] (G : Subgroup (M × H)) : G →* H :=
  (MonoidHom.snd M H).comp G.subtype

/-! ### Section 3: Pure-Transcendental Localization and Disjointness -/

/-- An intermediate field `K₂` of `L / k₀` is purely transcendental of finite transcendence degree
`ρ` over `k₀` if it is generated as a field over `k₀` by `ρ` algebraically independent elements. -/
def IsPurelyTranscendentalOver (k₀ : Type*) [Field k₀] {L : Type*} [Field L] [Algebra k₀ L]
    (K₂ : IntermediateField k₀ L) (ρ : ℕ) : Prop :=
  ∃ y : Fin ρ → L,
    AlgebraicIndependent k₀ y ∧ IntermediateField.adjoin k₀ (Set.range y) = K₂

/-- The vanishing polynomial ideal `I_K(y) ⊆ K[X_i]` of a tuple `y : ι → L`. -/
noncomputable def vanishingIdeal (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {ι : Type*} (y : ι → L) : Ideal (MvPolynomial ι K) :=
  RingHom.ker (MvPolynomial.aeval y : MvPolynomial ι K →ₐ[K] L).toRingHom

/-- Scalar extension of an ideal `I ⊆ k₀[X_i]` to `K₁[X_i]` along `k₀ ↪ K₁`. -/
noncomputable def extendIdeal {k₀ K₁ : Type*} [Field k₀] [Field K₁] [Algebra k₀ K₁] {ι : Type*}
    (I : Ideal (MvPolynomial ι k₀)) : Ideal (MvPolynomial ι K₁) :=
  Ideal.map (MvPolynomial.map (algebraMap k₀ K₁)) I

/-- View an intermediate field `K` with `k₀ ≤ K` inside `L / Qbar` as an intermediate field
over `k₀`. -/
def asIntermediateFieldOver {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {k₀ K : IntermediateField Qbar L} (h : k₀ ≤ K) : IntermediateField k₀ L where
  carrier := (K : Set L)
  mul_mem' := K.mul_mem'
  add_mem' := K.add_mem'
  inv_mem' := K.inv_mem'
  algebraMap_mem' x := h x.2

/-- Relative transcendence degree `trdeg_A(B)` for intermediate fields `A ≤ B` of `L / F`,
with respect to the canonical inclusion algebra `IntermediateField.inclusion h : A →+* B`. -/
noncomputable def relTrdeg {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B : IntermediateField F L} (h : A ≤ B) : Cardinal :=
  letI : Algebra A B := (IntermediateField.inclusion h).toAlgebra
  Algebra.trdeg A B

/-- Relative algebraicity `Algebra.IsAlgebraic A B` for intermediate fields `A ≤ B` of `L / F`,
with respect to the canonical inclusion algebra `IntermediateField.inclusion h : A →+* B`. -/
def IsAlgebraicOver {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B : IntermediateField F L} (h : A ≤ B) : Prop :=
  letI : Algebra A B := (IntermediateField.inclusion h).toAlgebra
  Algebra.IsAlgebraic A B

/-- External stage package for a single finitely generated mixed Tate stage `K₂` and pure abelian
period field `K₁` over `k₀ = Qbar(π)` inside `L`.
Fields below record the unformalized motivic/geometric inputs of Section 3:
- `[Goe26a]` (unrefereed): compatible presentation and `2`-adic density onto `H_W = U_W ⋊ G_m`;
- `[OAI-Mon]` (unrefereed): period orbit lower bound `trdeg_{Qbar}(K₁ K₂) ≥ dim G`;
- `[OAI-MT]` (unrefereed, non-CM `A`) or `[Poh68, Yu15]` (classical, CM `A`):
  `2`-adic Mumford–Tate identification `p₁(G_{Q_2}) = MT(A)_{Q_2}`;
- `[Del82]` (classical): period upper bound `trdeg_{Qbar}(K₁) ≤ dim M`;
- Section 3 Step 4 torsor trivialization (`exp : Lie(U_W) ≃ U_W` + Nullstellensatz):
  generation of `K₂ / k₀` by `dimU` coordinates `y` and comparison torsor bound
  `trdeg_{Qbar}(K₂) ≤ 1 + dim U_W`;
- Algebraic-group reductive–unipotent non-overlap on the specific closed Goursat kernels of `G`
  and fiber-product dimension relation `hdim_fiber`.
Given these stage data, the Goursat equality `G = M ×_{G_m} H_W`, transcendence-degree squeeze,
algebraic independence of `y` over `K₁`, and localization upgrade to linear disjointness are
proved in Lean. -/
structure AbelianMTMStageData (Qbar L : Type*) [Field Qbar] [Field L] [Algebra Qbar L]
    (k₀ K₁ K₂ : IntermediateField Qbar L) where
  M : Type
  H : Type
  Gm : Type
  instGroupM : Group M
  instGroupH : Group H
  instGroupGm : Group Gm
  μ : M →* Gm
  ν : H →* Gm
  G : Subgroup (M × H)
  hG_le : G ≤ fiberProduct μ ν
  hp1_surj : Function.Surjective (fstRestrict G)
  hp2_surj : Function.Surjective (sndRestrict G)
  hGoursatTriv : AlgebraicGoursatTriviality μ ν G
  dimM : ℕ
  dimU : ℕ
  dimG : ℕ
  hdim_fiber : G = fiberProduct μ ν → dimG = dimM + dimU
  hk0_le_K1 : k₀ ≤ K₁
  hk0_le_K2 : k₀ ≤ K₂
  htrdeg_k0 : Algebra.trdeg Qbar k₀ = 1
  horbit_lower : (dimG : Cardinal) ≤ Algebra.trdeg Qbar (K₁ ⊔ K₂ : IntermediateField Qbar L)
  hdeligne_upper : Algebra.trdeg Qbar K₁ ≤ (dimM : Cardinal)
  htorsor_upper : Algebra.trdeg Qbar K₂ ≤ ((1 + dimU : ℕ) : Cardinal)
  y : Fin dimU → L
  hK2_adjoin : IntermediateField.adjoin k₀ (Set.range y) = asIntermediateFieldOver hk0_le_K2

attribute [instance] AbelianMTMStageData.instGroupM
  AbelianMTMStageData.instGroupH AbelianMTMStageData.instGroupGm

/-! ### Section 4: Kubert Universal Distribution (`Lemma 4.1`) -/

/-- Additive group `Q_n := (1/n)ℤ / ℤ ≃+ ZMod n`. -/
abbrev Qn (n : ℕ) := ZMod n

/-- Single distribution relation `∑_{m y = x} [y] - [x]` in the free abelian group `ℤ[Q_n]`. -/
noncomputable def distRel (n : ℕ) [NeZero n] (m : ℕ) (x : Qn n) : Qn n →₀ ℤ :=
  (∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x),
    Finsupp.single y (1 : ℤ)) - Finsupp.single x (1 : ℤ)

/-- Submodule of `ℤ[Q_n]` generated by all distribution relations for `m ∣ n` and `x ∈ m Q_n`. -/
noncomputable def distSubmodule (n : ℕ) [NeZero n] : Submodule ℤ (Qn n →₀ ℤ) :=
  Submodule.span ℤ
    { r | ∃ (m : ℕ) (_ : m ∣ n) (x : Qn n),
        (∃ y : Qn n, (m : Qn n) * y = x) ∧ r = distRel n m x }

/-- Integral universal distribution `U_ℤ(n) := ℤ[Q_n] / (distribution relations)`. -/
abbrev UZ (n : ℕ) [NeZero n] := (Qn n →₀ ℤ) ⧸ distSubmodule n

/-- Canonical class `[x] ∈ U_ℤ(n)` of `x ∈ Q_n`. -/
noncomputable def uzClass (n : ℕ) [NeZero n] (x : Qn n) : UZ n :=
  Submodule.Quotient.mk (Finsupp.single x 1)

/-- Rational universal distribution `𝒰_n := ℚ ⊗_ℤ U_ℤ(n)`. -/
abbrev UQ (n : ℕ) [NeZero n] := ℚ ⊗[ℤ] UZ n

/-- Canonical rational class `1 ⊗ [x] ∈ 𝒰_n`. -/
noncomputable def uqClass (n : ℕ) [NeZero n] (x : Qn n) : UQ n :=
  (1 : ℚ) ⊗ₜ[ℤ] uzClass n x

/-- Negation involution on `ℤ[Q_n]` sending `[x] ↦ [-x]`. -/
noncomputable def negMapFree (n : ℕ) : (Qn n →₀ ℤ) →ₗ[ℤ] (Qn n →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun x : Qn n => -x)

/-- Involution `ι([x]) = [-x]` on `U_ℤ(n)`. -/
noncomputable def uzInvolution (n : ℕ) [NeZero n] : UZ n →ₗ[ℤ] UZ n :=
  Submodule.mapQ (distSubmodule n) (distSubmodule n) (negMapFree n) <| by
    intro r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨m, hm, x, ⟨y₀, hy₀⟩, rfl⟩
      change negMapFree n (distRel n m x) ∈ distSubmodule n
      apply Submodule.subset_span
      refine ⟨m, hm, -x, ⟨-y₀, by rw [mul_neg, hy₀]⟩, ?_⟩
      change negMapFree n
        ((∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x),
          Finsupp.single y (1 : ℤ)) - Finsupp.single x (1 : ℤ)) =
        distRel n m (-x)
      rw [map_sub, map_sum]
      simp only [negMapFree, distRel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1
      refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [mul_neg, hy]
      · intro y₁ _ y₂ _ h
        exact neg_inj.mp h
      · intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [mul_neg, hy, neg_neg]
      · intro y _; rfl
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha

/-- Rational involution `ι_ℚ := id_ℚ ⊗ ι` on `𝒰_n`. -/
noncomputable def uqInvolution (n : ℕ) [NeZero n] : UQ n →ₗ[ℚ] UQ n :=
  LinearMap.baseChange ℚ (uzInvolution n)

/-- Even eigenspace `𝒰_n^+ := ker(ι_ℚ - id)`. -/
noncomputable def UQPlus (n : ℕ) [NeZero n] : Submodule ℚ (UQ n) :=
  LinearMap.ker (uqInvolution n - LinearMap.id)

/-- Odd eigenspace `𝒰_n^- := ker(ι_ℚ + id)`. -/
noncomputable def UQMinus (n : ℕ) [NeZero n] : Submodule ℚ (UQ n) :=
  LinearMap.ker (uqInvolution n + LinearMap.id)

/-- Projected odd class `[x]^- := (1/2)([x] - [-x]) ∈ 𝒰_n`. -/
noncomputable def uqOddProj (n : ℕ) [NeZero n] (x : Qn n) : UQ n :=
  (1 / 2 : ℚ) • (uqClass n x - uqClass n (-x))

/-- Every projected odd class `[x]^-` lies in the odd eigenspace `𝒰_n^-`. -/
theorem uqOddProj_mem_UQMinus (n : ℕ) [NeZero n] (x : Qn n) :
    uqOddProj n x ∈ UQMinus n := by
  change (uqInvolution n + LinearMap.id : UQ n →ₗ[ℚ] UQ n) (uqOddProj n x) = 0
  have hinv : ∀ y : Qn n, uqInvolution n (uqClass n y) = uqClass n (-y) := by
    intro y
    simp only [uqInvolution, uqClass, LinearMap.baseChange_tmul]
    congr 1
    simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  simp only [LinearMap.add_apply, LinearMap.id_apply, uqOddProj, map_smul, map_sub, hinv, neg_neg]
  have h0 : uqClass n (-x) + uqClass n x - (uqClass n x + uqClass n (-x)) = 0 := by abel
  rw [h0, smul_zero]

/-- Explicit Kubert generating set `Z_n ⊂ Q_n` of cardinality `φ(n)`:
those `x ∈ ZMod n` whose `p`-primary coordinate `x.val % p^α` has top base-`p` digit `≤ p - 2`
for every prime `p ∣ n` (equivalently `x.val % p^α < (p - 1) * p^(α - 1)`). -/
def kubertSet (n : ℕ) [NeZero n] : Finset (Qn n) :=
  Finset.univ.filter fun x =>
    ∀ p ∈ n.primeFactors,
      let α := n.factorization p
      x.val % (p ^ α) < (p - 1) * p ^ (α - 1)

/-- First Bernoulli polynomial `B₁(t) = t - 1/2`. -/
def bernoulli1 (t : ℚ) : ℚ := t - 1 / 2

/-- Fractional part `⟨a/n⟩ ∈ [0, 1) ∩ ℚ` for `x ∈ ZMod n`. -/
def fracPart (n : ℕ) (x : Qn n) : ℚ := (x.val : ℚ) / (n : ℚ)

/-- Odd Bernoulli distribution `b_a(x) := B₁(⟨a x⟩)` for `x ≠ 0`, and `b_a(0) := 0`. -/
def oddBernoulliDist (n : ℕ) (a : (ZMod n)ˣ) (x : Qn n) : ℚ :=
  if x = 0 then 0 else bernoulli1 (fracPart n ((a : ZMod n) * x))

/-- Even indicator distribution `f₀(x) := 1_{x = 0}`. -/
def evenIndicatorDist (n : ℕ) (x : Qn n) : ℂ :=
  if x = 0 then 1 else 0

/-- Auxiliary real log-sine function `g_a(x) := log(2 |sin(π a x)|)` for `x ≠ 0`, `0` at `0`. -/
noncomputable def logSinFn (n : ℕ) (a : (ZMod n)ˣ) (x : Qn n) : ℝ :=
  if x = 0 then 0
  else Real.log (2 * |Real.sin (Real.pi * (((a : ZMod n) * x).val : ℝ) / (n : ℝ))|)

/-- Even difference distribution `h_a := g_a - g_1`. -/
noncomputable def evenLogSinDiff (n : ℕ) (a : (ZMod n)ˣ) (x : Qn n) : ℂ :=
  ((logSinFn n a x - logSinFn n 1 x : ℝ) : ℂ)

/-- Generalized Bernoulli number `B_{1, χ} = (1/f) ∑_{b=1}^{f-1} b χ(b)`. -/
noncomputable def genBernoulli1 {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) : ℂ :=
  (1 / (f : ℂ)) * ∑ b ∈ Finset.Ico 1 f, (b : ℂ) * χ (b : ZMod f)

/-- Even character log-sine sum `∑_{b=1}^{f-1} χ(b) log(2 |sin(π b / f)|)`. -/
noncomputable def evenLogSum {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ b ∈ Finset.Ico 1 f, χ (b : ZMod f) *
    (Real.log (2 * |Real.sin (Real.pi * (b : ℝ) / (f : ℝ))|) : ℂ)

/-- Classical Dirichlet / Washington nonvanishing (`[Was97, Thm. 4.9 & Cor. 4.4]`):
for every primitive nontrivial Dirichlet character `χ` of conductor `f ∣ n`,
`∑_b χ(b) log(2 |sin(π b / f)|) ≠ 0` (even `χ`) and `B_{1, χ} ≠ 0` (odd `χ`). -/
structure WashingtonNonvanishing (n : ℕ) [NeZero n] : Prop where
  even_ne_zero : ∀ {f : ℕ} [NeZero f], f ∣ n →
    ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 → χ.Even → evenLogSum χ ≠ 0
  odd_ne_zero : ∀ {f : ℕ} [NeZero f], f ∣ n →
    ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ.Odd → genBernoulli1 χ ≠ 0

/-! ### Section 4: Cyclic Curve Family `C_d : y^d = x(1 - x)` (`Lemma 4.2`) -/

/-- Number of points above `∞` on `C_d : y^d = x(1 - x)`: `κ(d) := gcd(d, 2)`. -/
def kappa (d : ℕ) : ℕ := Nat.gcd d 2

/-- Index set `Ω_d := {1, ..., d - 1} \ {d/2}` of eigen-differentials `ω_k = dx / y^k`. -/
def omegaSet (d : ℕ) : Finset ℕ :=
  (Finset.Ico 1 d).filter (fun k => 2 * k ≠ d)

/-- Holomorphic (first-kind) eigen-differential indices `{k ∈ Ω_d : d/2 < k < d}`. -/
def holoOmegaSet (d : ℕ) : Finset ℕ :=
  (omegaSet d).filter (fun k => d < 2 * k)

/-- CM type `Φ_d := {k ∈ (ℤ/dℤ)ˣ : d/2 < k < d}` of the primitive factor `A_d^{new}` of `J(C_d)`. -/
def cmType (d : ℕ) [NeZero d] : Finset (ZMod d)ˣ :=
  Finset.univ.filter (fun k => d < 2 * (k : ZMod d).val)

/-- Evaluation `χ̄_d(λ_d) = ∑_{k ∈ Φ_d} χ_d⁻¹(k)` of the conjugate character on the Hodge cocharacter
(on units `k ∈ (ℤ/dℤ)ˣ`, `χ⁻¹(k) = conj(χ(k))`). -/
noncomputable def hodgeCharEval {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ k ∈ cmType d, χ⁻¹ (k : ZMod d)

/-- Predicate that a character `χ` of `(ℤ/nℤ)ˣ` has nonzero isotypic projection `π_χ · λ_{A_n} ≠ 0`
in `X_*(MT(A_n))_ℂ`, i.e., `χ̄_d(λ_d) ≠ 0` for some divisor `3 ≤ d ∣ n` through which `χ` factors. -/
def isActiveHodgeChar (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) : Prop :=
  ∃ (d : ℕ) (hd : d ∣ n) (_ : 3 ≤ d),
    haveI : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
    ∃ χ_d : DirichletCharacter ℂ d,
      DirichletCharacter.changeLevel hd χ_d = χ ∧ hodgeCharEval χ_d ≠ 0

/-! ### Sections 1 & 5: Functional-Equation Relation Lattice, Saturation, and Level 12 -/

/-- Reflection vector `-e₀ + e_a + e_{n - a} ∈ ℤ^n` (encoding `Γ(a/n) Γ((n-a)/n) = π / sin(π a/n)`).
When `n` is even and `a = n/2`, this equals `-e₀ + 2 e_{n/2}` (`Γ(1/2)^2 = π`). -/
def reflVec (n : ℕ) (hn : 3 ≤ n) (a : ℕ) (_ha1 : 1 ≤ a) (ha2 : a ≤ n / 2) : Fin n → ℤ :=
  -Pi.single ⟨0, by omega⟩ (1 : ℤ)
  + Pi.single ⟨a, by omega⟩ (1 : ℤ)
  + Pi.single ⟨n - a, by omega⟩ (1 : ℤ)

/-- Gauss multiplication vector in `ℤ^n` for `m ∣ n` (`m ≥ 2`) and `1 ≤ b < n / m`:
- odd `m`: `-((m - 1)/2) e₀ + ∑_{k=0}^{m-1} e_{b + k(n/m)} - e_{m b}`;
- even `m`: `-((m - 2)/2) e₀ - e_{n/2} + ∑_{k=0}^{m-1} e_{b + k(n/m)} - e_{m b}`
  (substituting `√π = Γ(1/2)` so all exponents are exact integers). -/
def gaussVec (n : ℕ) (hn : 3 ≤ n) (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m)
    (_hb1 : 1 ≤ b) (hb2 : b < n / m) : Fin n → ℤ :=
  let lead : Fin n → ℤ :=
    if m % 2 = 1 then
      -((m - 1 : ℤ) / 2) • Pi.single ⟨0, by omega⟩ (1 : ℤ)
    else
      -((m - 2 : ℤ) / 2) • Pi.single ⟨0, by omega⟩ (1 : ℤ)
      - Pi.single ⟨n / 2, by omega⟩ (1 : ℤ)
  let sumPart : Fin n → ℤ :=
    ∑ k ∈ Finset.attach (Finset.range m),
      Pi.single ⟨b + k.1 * (n / m), by
        have hk : k.1 < m := Finset.mem_range.mp k.2
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
        have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right (n / m) hk
        omega⟩ (1 : ℤ)
  lead + sumPart - Pi.single ⟨m * b, by
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
    have hlt : m * b < m * (n / m) := Nat.mul_lt_mul_of_pos_left hb2 (by omega)
    omega⟩ (1 : ℤ)

/-- Functional-equation exponent lattice `R_n ⊂ ℤ^n` generated by all reflection vectors and
Gauss multiplication vectors. -/
def relationLattice (n : ℕ) (hn : 3 ≤ n) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (
    { v | ∃ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2), v = reflVec n hn a ha1 ha2 } ∪
    { v | ∃ (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m) (hb1 : 1 ≤ b) (hb2 : b < n / m),
            v = gaussVec n hn m b hm hm2 hb1 hb2 })

/-- Shared proof constant `3 ≤ 12` to avoid inline tactics in theorem signatures. -/
theorem three_le_twelve : 3 ≤ 12 := by decide

/-- Saturation `Sat(R) := {δ ∈ M : ∃ q ≥ 1, q • δ ∈ R}` of a `ℤ`-submodule `R ≤ M`. -/
def latticeSat {M : Type*} [AddCommGroup M] (R : Submodule ℤ M) : Submodule ℤ M where
  carrier := { δ | ∃ q : ℕ, 0 < q ∧ (q : ℤ) • δ ∈ R }
  add_mem' {a b} := by
    rintro ⟨qa, hqa, ha⟩ ⟨qb, hqb, hb⟩
    refine ⟨qa * qb, Nat.mul_pos hqa hqb, ?_⟩
    have h1 : ((qa * qb : ℕ) : ℤ) • a ∈ R := by
      rw [Nat.cast_mul, mul_comm, mul_smul]
      exact R.smul_mem (qb : ℤ) ha
    have h2 : ((qa * qb : ℕ) : ℤ) • b ∈ R := by
      rw [Nat.cast_mul, mul_smul]
      exact R.smul_mem (qa : ℤ) hb
    rw [smul_add]
    exact R.add_mem h1 h2
  zero_mem' := ⟨1, Nat.one_pos, by simp⟩
  smul_mem' c {a} := by
    rintro ⟨q, hq, ha⟩
    refine ⟨q, hq, ?_⟩
    rw [smul_comm]
    exact R.smul_mem c ha

/-- Subgroup `W_n ≤ U_ℤ(n)` from Section 5:
`ℤ[0] + (1 + ι) U_ℤ(n)` (for odd `n`), or `ℤ[0] + ℤ[1/2] + (1 + ι) U_ℤ(n)` (for even `n`). -/
noncomputable def oddQuotSubmodule (n : ℕ) [NeZero n] : Submodule ℤ (UZ n) :=
  if n % 2 = 0 then
    Submodule.span ℤ {uzClass n 0, uzClass n ((n / 2 : ℕ) : Qn n)} ⊔
      LinearMap.range (LinearMap.id + uzInvolution n)
  else
    Submodule.span ℤ {uzClass n 0} ⊔
      LinearMap.range (LinearMap.id + uzInvolution n)

/-- Positive part `δ⁺ ∈ ℕ^n` of an integer exponent vector `δ : Fin n → ℤ`. -/
noncomputable def posPart {n : ℕ} (δ : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (δ i).toNat)

/-- Negative part `δ⁻ ∈ ℕ^n` of an integer exponent vector `δ : Fin n → ℤ`. -/
noncomputable def negPart {n : ℕ} (δ : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (-δ i).toNat)

/-- Positive-root binomial `X^{δ⁺} - c · X^{δ⁻} ∈ K[X₀, ..., X_{n-1}]`. -/
noncomputable def posRootBinomial (K : Type*) [CommRing K] {n : ℕ}
    (δ : Fin n → ℤ) (c : K) : MvPolynomial (Fin n) K :=
  MvPolynomial.monomial (posPart δ) 1 - MvPolynomial.C c * MvPolynomial.monomial (negPart δ) 1

/-- Laurent monomial evaluation `v^δ = ∏_i v_i^{δ_i}` in a field `L` for nonzero `v : Fin n → L`. -/
def laurentEval {L : Type*} [Field L] {n : ℕ} (v : Fin n → L) (δ : Fin n → ℤ) : L :=
  ∏ i : Fin n, (v i) ^ (δ i)

/-- The canonical real Gamma tuple `v_n = (π, Γ(1/n), ..., Γ((n-1)/n))` in `ℝ`. -/
noncomputable def gammaTupleReal (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then Real.pi else Real.Gamma ((i.val : ℝ) / (n : ℝ))

/-- Saturated positive-root binomial ideal `⟨X^{δ⁺} - v^δ X^{δ⁻} : δ ∈ S⟩ ⊆ K[X₀, ..., X_{n-1}]`. -/
noncomputable def binomialIdeal (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {n : ℕ} (v : Fin n → L) (S : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span { f | ∃ (δ : Fin n → ℤ) (c : K),
    δ ∈ S ∧ algebraMap K L c = laurentEval v δ ∧ f = posRootBinomial K δ c }

/-- Level-12 square-root torsion vector `δ₁₂ := e₁ + e₆ - e₃ - e₄ ∈ ℤ^{12}` (Example 5.1). -/
def delta12 : Fin 12 → ℤ :=
  Pi.single 1 1 + Pi.single 6 1 - Pi.single 3 1 - Pi.single 4 1

/-- Level-12 sign-flip character `σ₁₂(j) = -1` for `j ∈ {1, 5, 7, 11}`, `+1` otherwise. -/
def signFlip12 (j : Fin 12) : ℤ :=
  if j.val = 1 ∨ j.val = 5 ∨ j.val = 7 ∨ j.val = 11 then -1 else 1

/-- The additive kernel `ker(ψ_v) = {δ ∈ ℤ^n : v^δ ∈ Qbarˣ}` as a `ℤ`-submodule of `ℤ^n`. -/
def multRelKernel {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {n : ℕ} (v : Fin n → Lˣ) : Submodule ℤ (Fin n → ℤ) where
  carrier := { δ | ∃ c : Qbarˣ, algebraMap Qbar L c = laurentEval (fun i => (v i : L)) δ }
  add_mem' {a b} := by
    rintro ⟨ca, hca⟩ ⟨cb, hcb⟩
    refine ⟨ca * cb, ?_⟩
    simp only [Units.val_mul, map_mul, hca, hcb, laurentEval, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    congr 1; ext i; exact (zpow_add₀ (v i).ne_zero (a i) (b i)).symm
  zero_mem' := ⟨1, by simp [laurentEval]⟩
  smul_mem' k {a} := by
    rintro ⟨c, hc⟩
    refine ⟨c ^ k, ?_⟩
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hc, laurentEval, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.prod_zpow]
    congr 1; ext i
    rw [mul_comm, zpow_mul]

/-- Quotient `ℚ`-vector space `V̄_n := (⟨Qbarˣ, v₀, v₁, ..., v_{n-1}⟩ / ⟨Qbarˣ, v₀⟩) ⊗_ℤ ℚ`
from Lemma 4.1(3), realized via the First Isomorphism Theorem for `δ ↦ [v^δ]` as
`ℚ ⊗_ℤ (ℤ^n / (ker(ψ_v) + ℤ·e₀))`. -/
abbrev gammaQuotSpace {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {n : ℕ} [NeZero n] (v : Fin n → Lˣ) :=
  ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸
    (multRelKernel (Qbar := Qbar) v ⊔ Submodule.span ℤ {Pi.single (0 : Fin n) (1 : ℤ)}))

/-- Canonical image `γ(x) ∈ V̄_n` of `x ∈ Q_n`: `0` at `x = 0`, and `1 ⊗ [e_{x.val}]` for `x ≠ 0`. -/
noncomputable def gammaQuotClass {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {n : ℕ} [NeZero n] (v : Fin n → Lˣ) (x : Qn n) : gammaQuotSpace (Qbar := Qbar) v :=
  if x = 0 then 0
  else (1 : ℚ) ⊗ₜ[ℤ] Submodule.Quotient.mk (Pi.single ⟨x.val, x.val_lt⟩ (1 : ℤ))

/-- The additive image `Λ_n ≃ ℤ^n / ker(ψ_v)` as a `ℤ`-module (Section 5). -/
abbrev lambdaGroup {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {n : ℕ} (v : Fin n → Lˣ) :=
  (Fin n → ℤ) ⧸ multRelKernel (Qbar := Qbar) v

end RohrlichLang
