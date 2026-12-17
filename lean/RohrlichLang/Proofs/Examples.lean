/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import RohrlichLang.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Ideal.Operations

noncomputable section

namespace RohrlichLang.Proofs

open scoped BigOperators TensorProduct
open RohrlichLang

/-! ### Helper lemmas for Example 5.1 (level 12) -/

private def parity12 : (Fin 12 → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun w := ((w 1 + w 5 + w 7 + w 11 : ℤ) : ZMod 2)
  map_add' x y := by
    simp only [Pi.add_apply]
    push_cast
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    push_cast
    ring

private theorem gaussVec_apply (n : ℕ) (hn : 3 ≤ n) (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b < n / m) (i : Fin n) :
    gaussVec n hn m b hm hm2 hb1 hb2 i =
      (if m % 2 = 1 then
        -((m - 1 : ℤ) / 2) * (if i.val = 0 then (1 : ℤ) else 0)
      else
        -((m - 2 : ℤ) / 2) * (if i.val = 0 then (1 : ℤ) else 0) -
          (if i.val = n / 2 then (1 : ℤ) else 0)) +
      (∑ k ∈ Finset.range m, if i.val = b + k * (n / m) then (1 : ℤ) else 0) -
      (if i.val = m * b then (1 : ℤ) else 0) := by
  unfold gaussVec
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply, Fin.ext_iff]
  congr 1
  · congr 1
    · split_ifs <;> simp [Pi.single_apply, Fin.ext_iff, *] <;> omega
    · rw [← Finset.sum_attach (Finset.range m)
        (fun k => if i.val = b + k * (n / m) then (1 : ℤ) else 0)]

private theorem reflVec_apply (n : ℕ) (hn : 3 ≤ n) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2)
    (i : Fin n) :
    reflVec n hn a ha1 ha2 i =
      -(if i.val = 0 then (1 : ℤ) else 0) +
      (if i.val = a then (1 : ℤ) else 0) +
      (if i.val = n - a then (1 : ℤ) else 0) := by
  simp [reflVec, Pi.single_apply, Fin.ext_iff]

private theorem parity12_reflVec (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ 12 / 2) :
    parity12 (reflVec 12 three_le_twelve a ha1 ha2) = 0 := by
  have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [parity12, reflVec_apply] <;> decide

private theorem parity12_gaussVec (m b : ℕ) (hm : m ∣ 12) (hm2 : 2 ≤ m)
    (hb1 : 1 ≤ b) (hb2 : b < 12 / m) :
    parity12 (gaussVec 12 three_le_twelve m b hm hm2 hb1 hb2) = 0 := by
  have hm_le : m ≤ 12 := Nat.le_of_dvd (by decide) hm
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 12 := by
    rcases hm with ⟨k, hk⟩
    interval_cases m <;> omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl
  · have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl <;>
      simp [parity12, gaussVec_apply] <;> decide
  · have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases hb_cases with rfl | rfl | rfl <;>
      simp [parity12, gaussVec_apply] <;> decide
  · have hb_cases : b = 1 ∨ b = 2 := by omega
    rcases hb_cases with rfl | rfl <;>
      simp [parity12, gaussVec_apply] <;> decide
  · have hb_cases : b = 1 := by omega
    subst hb_cases
    simp [parity12, gaussVec_apply]
    decide
  · omega

private theorem parity12_eq_zero_of_mem {w : Fin 12 → ℤ}
    (hw : w ∈ relationLattice 12 three_le_twelve) : parity12 w = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ (⟨a, ha1, ha2, rfl⟩ | ⟨m, b, hm, hm2, hb1, hb2, rfl⟩)
    · exact parity12_reflVec a ha1 ha2
    · exact parity12_gaussVec m b hm hm2 hb1 hb2
  · exact map_zero parity12
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, hx, smul_zero]

private theorem two_smul_delta12_mem :
    (2 : ℤ) • delta12 ∈ relationLattice 12 three_le_twelve := by
  have hr3 : reflVec 12 three_le_twelve 3 (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inl ⟨3, by decide, by decide, rfl⟩)
  have hr4 : reflVec 12 three_le_twelve 4 (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inl ⟨4, by decide, by decide, rfl⟩)
  have hr5 : reflVec 12 three_le_twelve 5 (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inl ⟨5, by decide, by decide, rfl⟩)
  have hr6 : reflVec 12 three_le_twelve 6 (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inl ⟨6, by decide, by decide, rfl⟩)
  have hg21 : gaussVec 12 three_le_twelve 2 1 (by decide) (by decide) (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inr ⟨2, 1, by decide, by decide, by decide, by decide, rfl⟩)
  have hg22 : gaussVec 12 three_le_twelve 2 2 (by decide) (by decide) (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inr ⟨2, 2, by decide, by decide, by decide, by decide, rfl⟩)
  have hg31 : gaussVec 12 three_le_twelve 3 1 (by decide) (by decide) (by decide) (by decide) ∈
      relationLattice 12 three_le_twelve :=
    Submodule.subset_span (Or.inr ⟨3, 1, by decide, by decide, by decide, by decide, rfl⟩)
  have hcomb :
      gaussVec 12 three_le_twelve 3 1 (by decide) (by decide) (by decide) (by decide) +
      gaussVec 12 three_le_twelve 2 1 (by decide) (by decide) (by decide) (by decide) +
      gaussVec 12 three_le_twelve 2 2 (by decide) (by decide) (by decide) (by decide) -
      reflVec 12 three_le_twelve 5 (by decide) (by decide) -
      reflVec 12 three_le_twelve 3 (by decide) (by decide) -
      reflVec 12 three_le_twelve 4 (by decide) (by decide) +
      (2 : ℤ) • reflVec 12 three_le_twelve 6 (by decide) (by decide) =
      (2 : ℤ) • delta12 := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      gaussVec_apply, reflVec_apply, delta12, Pi.single_apply, Fin.ext_iff,
      Finset.sum_range_succ, Finset.sum_range_zero]
    fin_cases i <;> decide
  rw [← hcomb]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ hg31 hg21) hg22) hr5) hr3) hr4)
    (Submodule.smul_mem _ 2 hr6)

private theorem delta12_not_mem : delta12 ∉ relationLattice 12 three_le_twelve := by
  intro hmem
  have h0 := parity12_eq_zero_of_mem hmem
  have h1 : parity12 delta12 = 1 := by
    simp [parity12, delta12]
  rw [h1] at h0
  exact one_ne_zero h0

private theorem prod_signFlip12_zpow {L : Type*} [Field L] (w : Fin 12 → ℤ) :
    (∏ i : Fin 12, ((signFlip12 i : L) ^ (w i))) =
      (-1 : L) ^ (w 1 + w 5 + w 7 + w 11) := by
  have hfin : (∏ i : Fin 12, ((signFlip12 i : L) ^ (w i))) =
      ((-1 : L) ^ (w 1)) * ((-1 : L) ^ (w 5)) * ((-1 : L) ^ (w 7)) * ((-1 : L) ^ (w 11)) := by
    simp [Fin.prod_univ_succ, signFlip12]
    ring
  rw [hfin]
  have hne : (-1 : L) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]

private theorem neg_one_zpow_of_zmod2_zero {L : Type*} [Field L] {k : ℤ}
    (hk : (k : ZMod 2) = 0) : (-1 : L) ^ k = 1 := by
  have hdvd : (2 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk
  rcases hdvd with ⟨m, rfl⟩
  rw [zpow_mul]
  norm_num

private theorem aeval_monomial_pos_neg {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (u : Fin n → L) (hu : ∀ i, u i ≠ 0) (δ : Fin n → ℤ) :
    (MvPolynomial.aeval u (MvPolynomial.monomial (posPart δ) (1 : K))) =
      laurentEval u δ *
        (MvPolynomial.aeval u (MvPolynomial.monomial (negPart δ) (1 : K))) := by
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul, laurentEval]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : posPart δ i = (δ i).toNat := rfl
  have hn : negPart δ i = (-δ i).toNat := rfl
  rw [hp, hn, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hu i)]
  congr 1
  omega

theorem ex_5_1_level_12_obstruction_proved :
    (Nat.totient 12 / 2 = 2 ∧ 1 + Nat.totient 12 / 2 = 3) ∧
    (2 : ℤ) • delta12 ∈ relationLattice 12 three_le_twelve ∧
    delta12 ∉ relationLattice 12 three_le_twelve ∧
    (∀ {K L : Type*} [Field K] [Field L] [Algebra K L] [NeZero (2 : L)]
      (v : Fin 12 → Lˣ) (c : K),
      relationLattice 12 three_le_twelve ≤ multRelKernel (Qbar := K) v →
      algebraMap K L c = laurentEval (fun i => (v i : L)) delta12 →
      posRootBinomial K delta12 c ∉
        Ideal.radical (binomialIdeal K (fun i => (v i : L))
          (relationLattice 12 three_le_twelve : Set (Fin 12 → ℤ)))) := by
  refine ⟨by decide, two_smul_delta12_mem, delta12_not_mem, ?_⟩
  intro K L _ _ _ _ v c _ hc hrad
  let u : Fin 12 → L := fun i => (signFlip12 i : L) * (v i : L)
  have hu_ne : ∀ i : Fin 12, u i ≠ 0 := by
    intro i
    apply mul_ne_zero
    · dsimp [signFlip12]
      split_ifs <;> simp
    · exact (v i).ne_zero
  let ev : MvPolynomial (Fin 12) K →ₐ[K] L := MvPolynomial.aeval u
  have hker : binomialIdeal K (fun i => (v i : L))
      (relationLattice 12 three_le_twelve : Set (Fin 12 → ℤ)) ≤ RingHom.ker ev.toRingHom := by
    rw [binomialIdeal, Ideal.span_le]
    rintro f ⟨δ, cδ, hδmem, hcδ, rfl⟩
    change ev (posRootBinomial K δ cδ) = 0
    simp only [ev, posRootBinomial, map_sub, map_mul, MvPolynomial.aeval_C]
    rw [aeval_monomial_pos_neg u hu_ne δ]
    have hl : laurentEval u δ = laurentEval (fun i => (v i : L)) δ := by
      simp only [laurentEval, u]
      have hmul : ∀ i : Fin 12,
          ((signFlip12 i : L) * (v i : L)) ^ (δ i) =
            (signFlip12 i : L) ^ (δ i) * (v i : L) ^ (δ i) :=
        fun i => mul_zpow _ _ _
      simp_rw [hmul, Finset.prod_mul_distrib]
      rw [prod_signFlip12_zpow δ, neg_one_zpow_of_zmod2_zero (parity12_eq_zero_of_mem hδmem),
        one_mul]
    rw [hl, ← hcδ, sub_self]
  rcases hrad with ⟨q, hq⟩
  have hevq : ev (posRootBinomial K delta12 c ^ q) = 0 := hker hq
  rw [map_pow] at hevq
  have hev0 : ev (posRootBinomial K delta12 c) = 0 := eq_zero_of_pow_eq_zero hevq
  simp only [ev, posRootBinomial, map_sub, map_mul, MvPolynomial.aeval_C] at hev0
  rw [aeval_monomial_pos_neg u hu_ne delta12] at hev0
  have hl12 : laurentEval u delta12 = -laurentEval (fun i => (v i : L)) delta12 := by
    simp only [laurentEval, u]
    have hmul : ∀ i : Fin 12,
        ((signFlip12 i : L) * (v i : L)) ^ (delta12 i) =
          (signFlip12 i : L) ^ (delta12 i) * (v i : L) ^ (delta12 i) :=
      fun i => mul_zpow _ _ _
    simp_rw [hmul, Finset.prod_mul_distrib]
    rw [prod_signFlip12_zpow delta12]
    have hexp : delta12 1 + delta12 5 + delta12 7 + delta12 11 = 1 := by
      simp [delta12]
    rw [hexp, zpow_one, neg_one_mul]
  rw [hl12, ← hc] at hev0
  have hneg : -(algebraMap K L c) *
      (MvPolynomial.aeval u (MvPolynomial.monomial (negPart delta12) (1 : K))) -
      algebraMap K L c *
      (MvPolynomial.aeval u (MvPolynomial.monomial (negPart delta12) (1 : K))) = 0 := hev0
  have h2 : -((2 : L) * algebraMap K L c *
      (MvPolynomial.aeval u (MvPolynomial.monomial (negPart delta12) (1 : K)))) = 0 := by
    linear_combination hneg
  have h2' : (2 : L) * algebraMap K L c *
      (MvPolynomial.aeval u (MvPolynomial.monomial (negPart delta12) (1 : K))) = 0 :=
    neg_eq_zero.mp h2
  have hc_ne : algebraMap K L c ≠ 0 := by
    rw [hc]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (v i).ne_zero
  have hm_ne : MvPolynomial.aeval u (MvPolynomial.monomial (negPart delta12) (1 : K)) ≠ 0 := by
    simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu_ne i)
  have h2_ne : (2 : L) ≠ 0 := NeZero.ne (2 : L)
  exact mul_ne_zero (mul_ne_zero h2_ne hc_ne) hm_ne h2'

/-! ### Example 5.1, Part B (Exact level-12 Gamma identity from triplication) -/

theorem ex_5_1_gamma_triplication_identity_proved
    (hTrip : Real.Gamma (1 / 12) * Real.Gamma (5 / 12) * Real.Gamma (9 / 12) =
      2 * Real.pi * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4)) :
    (Real.Gamma (1 / 12) * Real.Gamma (6 / 12)) ^ 2 =
      2 * (3 : ℝ) ^ (3 / 4 : ℝ) * Real.sin (5 * Real.pi / 12) *
        (Real.Gamma (3 / 12) * Real.Gamma (4 / 12)) ^ 2 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hdup1 : Real.Gamma (1 / 12) * Real.Gamma (7 / 12) =
      Real.Gamma (1 / 6) * (2 : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (1 / 12 : ℝ)
    convert h using 2 <;> norm_num
  have hdup2 : Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
    convert h using 2 <;> norm_num
  have hrefl5 : Real.Gamma (5 / 12) * Real.Gamma (7 / 12) * Real.sin (5 * Real.pi / 12) =
      Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (5 / 12 : ℝ)
    have h1 : (1 - 5 / 12 : ℝ) = 7 / 12 := by norm_num
    have h2 : Real.pi * (5 / 12 : ℝ) = 5 * Real.pi / 12 := by ring
    rw [h1, h2] at h
    have hsin_pos : 0 < Real.sin (5 * Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    rw [h, div_mul_cancel₀ _ (ne_of_gt hsin_pos)]
  have hrefl4 : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) * (Real.sqrt 2 / 2) = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
    have h2 : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
    rw [h1, h2, Real.sin_pi_div_four] at h
    have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    rw [h, div_mul_cancel₀ _ hne]
  have hrefl3 : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * (Real.sqrt 3 / 2) = Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h1 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
    have h2 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
    rw [h1, h2, Real.sin_pi_div_three] at h
    have hne : Real.sqrt 3 / 2 ≠ 0 := by positivity
    rw [h, div_mul_cancel₀ _ hne]
  have h2pow : (2 : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 * Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (5 / 6 : ℝ) + 2 / 3 = 1 + 1 / 2 := by norm_num
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
  have h3pow : (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3 = (3 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt (le_of_lt hpi_pos)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hA_pi : Real.Gamma (1 / 12) * Real.Gamma (7 / 12) * Real.pi =
      Real.Gamma (1 / 3) ^ 2 * Real.sqrt 2 * Real.sqrt 3 * Real.pi := by
    calc Real.Gamma (1 / 12) * Real.Gamma (7 / 12) * Real.pi
        = Real.Gamma (1 / 12) * Real.Gamma (7 / 12) *
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * (Real.sqrt 3 / 2)) := by
            rw [hrefl3]
      _ = (Real.Gamma (1 / 6) * (2 : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt Real.pi) *
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * (Real.sqrt 3 / 2)) := by
            rw [hdup1]
      _ = (Real.Gamma (1 / 6) * Real.Gamma (2 / 3)) *
            ((2 : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 3) * (Real.sqrt 3 / 2)) := by
            ring
      _ = (Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi) *
            ((2 : ℝ) ^ (5 / 6 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 3) * (Real.sqrt 3 / 2)) := by
            rw [hdup2]
      _ = Real.Gamma (1 / 3) ^ 2 * ((2 : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt 3 / 2) := by
            ring
      _ = Real.Gamma (1 / 3) ^ 2 * (2 * Real.sqrt 2) * Real.pi * (Real.sqrt 3 / 2) := by
            rw [h2pow, hsqpi]
      _ = Real.Gamma (1 / 3) ^ 2 * Real.sqrt 2 * Real.sqrt 3 * Real.pi := by
            ring
  have hA : Real.Gamma (1 / 12) * Real.Gamma (7 / 12) =
      Real.Gamma (1 / 3) ^ 2 * Real.sqrt 2 * Real.sqrt 3 :=
    mul_right_cancel₀ hpi_ne hA_pi
  have h9 : (9 / 12 : ℝ) = 3 / 4 := by norm_num
  have h6 : (6 / 12 : ℝ) = 1 / 2 := by norm_num
  have h3 : (3 / 12 : ℝ) = 1 / 4 := by norm_num
  have h4 : (4 / 12 : ℝ) = 1 / 3 := by norm_num
  rw [h9] at hTrip
  have hmain_pi : Real.Gamma (1 / 12) ^ 2 * Real.pi * Real.pi =
      2 * (3 : ℝ) ^ (3 / 4 : ℝ) * Real.sin (5 * Real.pi / 12) *
        Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 * Real.pi := by
    calc Real.Gamma (1 / 12) ^ 2 * Real.pi * Real.pi
        = Real.Gamma (1 / 12) ^ 2 *
            (Real.Gamma (5 / 12) * Real.Gamma (7 / 12) * Real.sin (5 * Real.pi / 12)) *
            (Real.Gamma (1 / 4) * Real.Gamma (3 / 4) * (Real.sqrt 2 / 2)) := by
            rw [hrefl5, hrefl4]
      _ = (Real.Gamma (1 / 12) * Real.Gamma (5 / 12) * Real.Gamma (3 / 4)) *
            (Real.Gamma (1 / 12) * Real.Gamma (7 / 12)) *
            Real.Gamma (1 / 4) * Real.sin (5 * Real.pi / 12) * (Real.sqrt 2 / 2) := by
            ring
      _ = (2 * Real.pi * (3 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4)) *
            (Real.Gamma (1 / 3) ^ 2 * Real.sqrt 2 * Real.sqrt 3) *
            Real.Gamma (1 / 4) * Real.sin (5 * Real.pi / 12) * (Real.sqrt 2 / 2) := by
            rw [hTrip, hA]
      _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt 3) * (Real.sqrt 2 * Real.sqrt 2) *
            Real.sin (5 * Real.pi / 12) * Real.Gamma (1 / 4) ^ 2 *
            Real.Gamma (1 / 3) ^ 2 * Real.pi := by
            ring
      _ = 2 * (3 : ℝ) ^ (3 / 4 : ℝ) * Real.sin (5 * Real.pi / 12) *
            Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 * Real.pi := by
            rw [h3pow, hsq2]; ring
  have hmain : Real.Gamma (1 / 12) ^ 2 * Real.pi =
      2 * (3 : ℝ) ^ (3 / 4 : ℝ) * Real.sin (5 * Real.pi / 12) *
        Real.Gamma (1 / 4) ^ 2 * Real.Gamma (1 / 3) ^ 2 :=
    mul_right_cancel₀ hpi_ne hmain_pi
  rw [h6, h3, h4, Real.Gamma_one_half_eq]
  have hsq : (Real.Gamma (1 / 12) * Real.sqrt Real.pi) ^ 2 =
      Real.Gamma (1 / 12) ^ 2 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hpi_pos)]
  rw [hsq, hmain]
  ring

/-! ### Helper lemmas for Example 5.2 (low-level odd-distribution spans) -/

private theorem uqOddProj_neg (n : ℕ) [NeZero n] (x : Qn n) :
    uqOddProj n (-x) = -uqOddProj n x := by
  simp only [uqOddProj, neg_neg]
  rw [← smul_neg]
  congr 1
  abel

private theorem uqOddProj_zero (n : ℕ) [NeZero n] :
    uqOddProj n 0 = 0 := by
  simp [uqOddProj]

private theorem uqOddProj_of_neg_eq {n : ℕ} [NeZero n] {x : Qn n} (hx : -x = x) :
    uqOddProj n x = 0 := by
  simp [uqOddProj, hx]

private theorem uqClass_dist_eq (n m : ℕ) [NeZero n] (hm : m ∣ n) (x : Qn n)
    (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uqClass n y =
      uqClass n x := by
  have hmem : distRel n m x ∈ distSubmodule n :=
    Submodule.subset_span ⟨m, hm, x, hx, rfl⟩
  have hq0 : (distSubmodule n).mkQ (distRel n m x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  have huz : ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uzClass n y =
      uzClass n x := by
    apply sub_eq_zero.mp
    simpa only [distRel, map_sub, map_sum, Submodule.mkQ_apply, uzClass] using hq0
  calc ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uqClass n y
      = (1 : ℚ) ⊗ₜ[ℤ] (∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x),
          uzClass n y) := by
          simp [uqClass, TensorProduct.tmul_sum]
    _ = (1 : ℚ) ⊗ₜ[ℤ] uzClass n x := by rw [huz]
    _ = uqClass n x := rfl

private theorem uqOddProj_dist_eq (n m : ℕ) [NeZero n] (hm : m ∣ n) (x : Qn n)
    (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uqOddProj n y =
      uqOddProj n x := by
  have hpos := uqClass_dist_eq n m hm x hx
  have hneg_ex : ∃ y : Qn n, (m : Qn n) * y = -x := by
    rcases hx with ⟨y₀, hy₀⟩
    exact ⟨-y₀, by rw [mul_neg, hy₀]⟩
  have hneg := uqClass_dist_eq n m hm (-x) hneg_ex
  have hneg_sum :
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uqClass n (-y) =
        uqClass n (-x) := by
    rw [← hneg]
    refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [mul_neg, hy]
    · intro y₁ _ y₂ _ h; exact neg_inj.mp h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [mul_neg, hy, neg_neg]
    · intro y _; rfl
  simp only [uqOddProj, ← Finset.smul_sum, Finset.sum_sub_distrib, hpos, hneg_sum]

private theorem uqOddProj_span_eq_UQMinus (n : ℕ) [NeZero n] :
    Submodule.span ℚ (Set.range (uqOddProj n)) = UQMinus n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact uqOddProj_mem_UQMinus n x
  · intro v hv
    have hinv : uqInvolution n v = -v := by
      have h0 : (uqInvolution n + LinearMap.id : UQ n →ₗ[ℚ] UQ n) v = 0 := hv
      simp only [LinearMap.add_apply, LinearMap.id_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    let pOdd : UQ n →ₗ[ℚ] UQ n := (1 / 2 : ℚ) • (LinearMap.id - uqInvolution n)
    have hpv : pOdd v = v := by
      simp only [pOdd, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, hinv,
        sub_neg_eq_add]
      rw [← two_smul ℚ v, smul_smul]
      norm_num
    have hmap : ∀ w : UQ n, pOdd w ∈ Submodule.span ℚ (Set.range (uqOddProj n)) := by
      intro w
      refine TensorProduct.inductionOn (motive := fun w =>
          pOdd w ∈ Submodule.span ℚ (Set.range (uqOddProj n))) w ?_ ?_
      · intro q u
        refine Submodule.Quotient.induction_on _ u fun f => ?_
        refine Finsupp.induction_linear f ?_ ?_ ?_
        · simp
        · intro a b ha hb
          have : q ⊗ₜ[ℤ] (Submodule.Quotient.mk (a + b) : UZ n) =
              q ⊗ₜ[ℤ] (Submodule.Quotient.mk a : UZ n) +
              q ⊗ₜ[ℤ] (Submodule.Quotient.mk b : UZ n) := by
            rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
          rw [this, map_add]
          exact Submodule.add_mem _ ha hb
        · intro x c
          have h1 : q ⊗ₜ[ℤ] (Submodule.Quotient.mk (Finsupp.single x c) : UZ n) =
              (q * (c : ℚ)) • uqClass n x := by
            have hsingle : Finsupp.single x c = c • Finsupp.single x (1 : ℤ) := by
              ext y; simp [Finsupp.single_apply]
            rw [hsingle, Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul, uqClass,
              TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
            congr 1; ring
          rw [h1, map_smul]
          refine Submodule.smul_mem _ _ ?_
          have hpx : pOdd (uqClass n x) = uqOddProj n x := by
            simp only [pOdd, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
              uqOddProj, uqInvolution, uqClass, LinearMap.baseChange_tmul]
            congr 2
            simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
              Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rw [hpx]
          exact Submodule.subset_span ⟨x, rfl⟩
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb
    rw [← hpv]
    exact hmap v

private theorem ex_5_2_rel6 :
    uqOddProj 6 (1 : Qn 6) = (2 : ℚ) • uqOddProj 6 (2 : Qn 6) := by
  have h := uqOddProj_dist_eq 6 2 (by decide) (2 : Qn 6) ⟨(1 : Qn 6), by decide⟩
  have hfilt : Finset.univ.filter (fun y : Qn 6 => ((2 : ℕ) : Qn 6) * y = 2) = {1, 4} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide : (1 : Qn 6) ≠ 4)] at h
  have h4 : (4 : Qn 6) = -(2 : Qn 6) := by decide
  rw [h4, uqOddProj_neg] at h
  have h1 : uqOddProj 6 (1 : Qn 6) = uqOddProj 6 (2 : Qn 6) + uqOddProj 6 (2 : Qn 6) :=
    eq_add_of_sub_eq h
  rw [h1, ← two_smul ℚ]

private theorem ex_5_2_rel12_2 :
    uqOddProj 12 (2 : Qn 12) = (2 : ℚ) • uqOddProj 12 (4 : Qn 12) := by
  have h := uqOddProj_dist_eq 12 2 (by decide) (4 : Qn 12) ⟨(2 : Qn 12), by decide⟩
  have hfilt : Finset.univ.filter (fun y : Qn 12 => ((2 : ℕ) : Qn 12) * y = 4) = {2, 8} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide : (2 : Qn 12) ≠ 8)] at h
  have h8 : (8 : Qn 12) = -(4 : Qn 12) := by decide
  rw [h8, uqOddProj_neg] at h
  have h2 : uqOddProj 12 (2 : Qn 12) = uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (4 : Qn 12) :=
    eq_add_of_sub_eq h
  rw [h2, ← two_smul ℚ]

private theorem ex_5_2_rel12_1 :
    uqOddProj 12 (1 : Qn 12) = uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (3 : Qn 12) := by
  have h2 := uqOddProj_dist_eq 12 2 (by decide) (2 : Qn 12) ⟨(1 : Qn 12), by decide⟩
  have hf2 : Finset.univ.filter (fun y : Qn 12 => ((2 : ℕ) : Qn 12) * y = 2) = {1, 7} := by decide
  rw [hf2, Finset.sum_pair (by decide : (1 : Qn 12) ≠ 7)] at h2
  have h7 : (7 : Qn 12) = -(5 : Qn 12) := by decide
  rw [h7, uqOddProj_neg, ex_5_2_rel12_2] at h2
  have h3 := uqOddProj_dist_eq 12 3 (by decide) (3 : Qn 12) ⟨(1 : Qn 12), by decide⟩
  have hf3 : Finset.univ.filter (fun y : Qn 12 => ((3 : ℕ) : Qn 12) * y = 3) = {1, 5, 9} := by
    decide
  rw [hf3] at h3
  rw [Finset.sum_insert (by decide : (1 : Qn 12) ∉ ({5, 9} : Finset (Qn 12))),
    Finset.sum_pair (by decide : (5 : Qn 12) ≠ 9)] at h3
  have h9 : (9 : Qn 12) = -(3 : Qn 12) := by decide
  rw [h9, uqOddProj_neg] at h3
  have hsum : (2 : ℚ) • uqOddProj 12 (1 : Qn 12) =
      (2 : ℚ) • (uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (3 : Qn 12)) := by
    rw [two_smul] at h2
    rw [two_smul, two_smul]
    have h2' : uqOddProj 12 (1 : Qn 12) - uqOddProj 12 (5 : Qn 12) =
        uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (4 : Qn 12) := by
      simpa [sub_eq_add_neg] using h2
    have h3' : uqOddProj 12 (1 : Qn 12) + uqOddProj 12 (5 : Qn 12) =
        uqOddProj 12 (3 : Qn 12) + uqOddProj 12 (3 : Qn 12) := by
      have := congrArg (· + uqOddProj 12 (3 : Qn 12)) h3
      simpa [add_assoc, neg_add_cancel_right] using this
    calc uqOddProj 12 (1 : Qn 12) + uqOddProj 12 (1 : Qn 12)
        = (uqOddProj 12 (1 : Qn 12) - uqOddProj 12 (5 : Qn 12)) +
          (uqOddProj 12 (1 : Qn 12) + uqOddProj 12 (5 : Qn 12)) := by abel
      _ = (uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (4 : Qn 12)) +
          (uqOddProj 12 (3 : Qn 12) + uqOddProj 12 (3 : Qn 12)) := by rw [h2', h3']
      _ = (uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (3 : Qn 12)) +
          (uqOddProj 12 (4 : Qn 12) + uqOddProj 12 (3 : Qn 12)) := by abel
  exact smul_right_injective (UQ 12) (by norm_num : (2 : ℚ) ≠ 0) hsum

theorem ex_5_2_low_level_bases_proved :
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
      UQMinus 12) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ex_5_2_rel6, ex_5_2_rel12_1, ?_, ?_, ?_⟩
  · -- UQMinus 5
    rw [← uqOddProj_span_eq_UQMinus 5]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl) <;> exact Submodule.subset_span ⟨_, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have h1 : uqOddProj 5 (1 : Qn 5) ∈
          Submodule.span ℚ ({uqOddProj 5 (1 : Qn 5), uqOddProj 5 (2 : Qn 5)} : Set (UQ 5)) :=
        Submodule.subset_span (by simp)
      have h2 : uqOddProj 5 (2 : Qn 5) ∈
          Submodule.span ℚ ({uqOddProj 5 (1 : Qn 5), uqOddProj 5 (2 : Qn 5)} : Set (UQ 5)) :=
        Submodule.subset_span (by simp)
      rw [← ZMod.natCast_zmod_val x]
      have hx := x.val_lt
      generalize x.val = k at hx
      interval_cases k
      · simpa using (by rw [uqOddProj_zero]; exact Submodule.zero_mem _ :
          uqOddProj 5 (0 : Qn 5) ∈ _)
      · simpa using h1
      · simpa using h2
      · have h3 : ((3 : ℕ) : Qn 5) = -(2 : Qn 5) := by decide
        rw [h3, uqOddProj_neg]; exact Submodule.neg_mem _ h2
      · have h4 : ((4 : ℕ) : Qn 5) = -(1 : Qn 5) := by decide
        rw [h4, uqOddProj_neg]; exact Submodule.neg_mem _ h1
  · -- UQMinus 8
    rw [← uqOddProj_span_eq_UQMinus 8]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl) <;> exact Submodule.subset_span ⟨_, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have h1 : uqOddProj 8 (1 : Qn 8) ∈
          Submodule.span ℚ ({uqOddProj 8 (1 : Qn 8), uqOddProj 8 (2 : Qn 8)} : Set (UQ 8)) :=
        Submodule.subset_span (by simp)
      have h2 : uqOddProj 8 (2 : Qn 8) ∈
          Submodule.span ℚ ({uqOddProj 8 (1 : Qn 8), uqOddProj 8 (2 : Qn 8)} : Set (UQ 8)) :=
        Submodule.subset_span (by simp)
      have h5_eq : uqOddProj 8 (5 : Qn 8) = uqOddProj 8 (2 : Qn 8) - uqOddProj 8 (1 : Qn 8) := by
        have hd := uqOddProj_dist_eq 8 2 (by decide) (2 : Qn 8) ⟨(1 : Qn 8), by decide⟩
        have hf : Finset.univ.filter (fun y : Qn 8 => ((2 : ℕ) : Qn 8) * y = 2) = {1, 5} := by
          decide
        rw [hf, Finset.sum_pair (by decide : (1 : Qn 8) ≠ 5)] at hd
        exact eq_sub_of_add_eq' hd
      have h5 : uqOddProj 8 (5 : Qn 8) ∈
          Submodule.span ℚ ({uqOddProj 8 (1 : Qn 8), uqOddProj 8 (2 : Qn 8)} : Set (UQ 8)) := by
        rw [h5_eq]; exact Submodule.sub_mem _ h2 h1
      rw [← ZMod.natCast_zmod_val x]
      have hx := x.val_lt
      generalize x.val = k at hx
      interval_cases k
      · simpa using (by rw [uqOddProj_zero]; exact Submodule.zero_mem _ :
          uqOddProj 8 (0 : Qn 8) ∈ _)
      · simpa using h1
      · simpa using h2
      · have h3 : ((3 : ℕ) : Qn 8) = -(5 : Qn 8) := by decide
        rw [h3, uqOddProj_neg]; exact Submodule.neg_mem _ h5
      · have h4 : -((4 : ℕ) : Qn 8) = ((4 : ℕ) : Qn 8) := by decide
        rw [uqOddProj_of_neg_eq h4]; exact Submodule.zero_mem _
      · simpa using h5
      · have h6 : ((6 : ℕ) : Qn 8) = -(2 : Qn 8) := by decide
        rw [h6, uqOddProj_neg]; exact Submodule.neg_mem _ h2
      · have h7 : ((7 : ℕ) : Qn 8) = -(1 : Qn 8) := by decide
        rw [h7, uqOddProj_neg]; exact Submodule.neg_mem _ h1
  · -- UQMinus 12
    rw [← uqOddProj_span_eq_UQMinus 12]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl) <;> exact Submodule.subset_span ⟨_, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have h4 : uqOddProj 12 (4 : Qn 12) ∈
          Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) :=
        Submodule.subset_span (by simp)
      have h3 : uqOddProj 12 (3 : Qn 12) ∈
          Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) :=
        Submodule.subset_span (by simp)
      have h1 : uqOddProj 12 (1 : Qn 12) ∈
          Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) := by
        rw [ex_5_2_rel12_1]; exact Submodule.add_mem _ h4 h3
      have h2 : uqOddProj 12 (2 : Qn 12) ∈
          Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) := by
        rw [ex_5_2_rel12_2]; exact Submodule.smul_mem _ 2 h4
      have h5_eq : uqOddProj 12 (5 : Qn 12) =
          uqOddProj 12 (1 : Qn 12) - uqOddProj 12 (2 : Qn 12) := by
        have hd := uqOddProj_dist_eq 12 2 (by decide) (2 : Qn 12) ⟨(1 : Qn 12), by decide⟩
        have hf : Finset.univ.filter (fun y : Qn 12 => ((2 : ℕ) : Qn 12) * y = 2) = {1, 7} := by
          decide
        rw [hf, Finset.sum_pair (by decide : (1 : Qn 12) ≠ 7)] at hd
        have h7 : (7 : Qn 12) = -(5 : Qn 12) := by decide
        rw [h7, uqOddProj_neg, ← sub_eq_add_neg] at hd
        have := eq_add_of_sub_eq hd
        exact eq_sub_of_add_eq' this.symm
      have h5 : uqOddProj 12 (5 : Qn 12) ∈
          Submodule.span ℚ ({uqOddProj 12 (4 : Qn 12), uqOddProj 12 (3 : Qn 12)} : Set (UQ 12)) := by
        rw [h5_eq]; exact Submodule.sub_mem _ h1 h2
      rw [← ZMod.natCast_zmod_val x]
      have hx := x.val_lt
      generalize x.val = k at hx
      interval_cases k
      · simpa using (by rw [uqOddProj_zero]; exact Submodule.zero_mem _ :
          uqOddProj 12 (0 : Qn 12) ∈ _)
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · simpa using h5
      · have h6 : -((6 : ℕ) : Qn 12) = ((6 : ℕ) : Qn 12) := by decide
        rw [uqOddProj_of_neg_eq h6]; exact Submodule.zero_mem _
      · have h7 : ((7 : ℕ) : Qn 12) = -(5 : Qn 12) := by decide
        rw [h7, uqOddProj_neg]; exact Submodule.neg_mem _ h5
      · have h8 : ((8 : ℕ) : Qn 12) = -(4 : Qn 12) := by decide
        rw [h8, uqOddProj_neg]; exact Submodule.neg_mem _ h4
      · have h9 : ((9 : ℕ) : Qn 12) = -(3 : Qn 12) := by decide
        rw [h9, uqOddProj_neg]; exact Submodule.neg_mem _ h3
      · have h10 : ((10 : ℕ) : Qn 12) = -(2 : Qn 12) := by decide
        rw [h10, uqOddProj_neg]; exact Submodule.neg_mem _ h2
      · have h11 : ((11 : ℕ) : Qn 12) = -(1 : Qn 12) := by decide
        rw [h11, uqOddProj_neg]; exact Submodule.neg_mem _ h1

end RohrlichLang.Proofs
