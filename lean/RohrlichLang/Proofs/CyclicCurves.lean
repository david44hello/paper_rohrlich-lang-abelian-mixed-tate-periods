/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import RohrlichLang.Defs.Core
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

namespace RohrlichLang.Proofs

open scoped BigOperators
open RohrlichLang

/-! ### Part 1: Lemma 4.2(1) — Combinatorial counts and Gamma denominator reduction -/

private theorem kappa_even {d : ℕ} (h : d % 2 = 0) : kappa d = 2 :=
  Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)

private theorem kappa_odd {d : ℕ} (h : d % 2 = 1) : kappa d = 1 := by
  change Nat.Coprime d 2
  rw [Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)

theorem lem_4_2_1_cyclic_curve_counts_and_beta_proved
    (d : ℕ) (hd : 3 ≤ d) :
    (omegaSet d).card = d - kappa d ∧
    2 ∣ (d - kappa d) ∧
    (holoOmegaSet d).card = (d - kappa d) / 2 ∧
    ∀ k ∈ omegaSet d,
      Real.Gamma (2 - 2 * (k : ℝ) / (d : ℝ)) =
        if 2 * k < d then
          (1 - 2 * (k : ℝ) / (d : ℝ)) * Real.Gamma (1 - 2 * (k : ℝ) / (d : ℝ))
        else
          Real.Gamma (((2 * d - 2 * k : ℕ) : ℝ) / (d : ℝ)) := by
  have hcounts :
      (omegaSet d).card = d - kappa d ∧
      2 ∣ (d - kappa d) ∧
      (holoOmegaSet d).card = (d - kappa d) / 2 := by
    by_cases heven : d % 2 = 0
    · have hk : kappa d = 2 := kappa_even heven
      have homega : omegaSet d = (Finset.Ico 1 d).erase (d / 2) := by
        ext k
        simp only [omegaSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
        constructor
        · rintro ⟨hk1, hk2⟩; exact ⟨by omega, hk1⟩
        · rintro ⟨hne, hk1⟩; exact ⟨hk1, by omega⟩
      have hmem : d / 2 ∈ Finset.Ico 1 d := by
        simp only [Finset.mem_Ico]; omega
      have hcard_omega : (omegaSet d).card = d - kappa d := by
        rw [homega, Finset.card_erase_of_mem hmem, Nat.card_Ico, hk]
        omega
      have hholo : holoOmegaSet d = Finset.Ico (d / 2 + 1) d := by
        ext k
        simp only [holoOmegaSet, omegaSet, Finset.mem_filter, Finset.mem_Ico]
        omega
      have hcard_holo : (holoOmegaSet d).card = (d - kappa d) / 2 := by
        rw [hholo, Nat.card_Ico, hk]
        omega
      exact ⟨hcard_omega, by rw [hk]; omega, hcard_holo⟩
    · have hodd : d % 2 = 1 := by omega
      have hk : kappa d = 1 := kappa_odd hodd
      have homega : omegaSet d = Finset.Ico 1 d := by
        ext k
        simp only [omegaSet, Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
        intro _; omega
      have hcard_omega : (omegaSet d).card = d - kappa d := by
        rw [homega, Nat.card_Ico, hk]
      have hholo : holoOmegaSet d = Finset.Ico (d / 2 + 1) d := by
        ext k
        simp only [holoOmegaSet, omegaSet, Finset.mem_filter, Finset.mem_Ico]
        omega
      have hcard_holo : (holoOmegaSet d).card = (d - kappa d) / 2 := by
        rw [hholo, Nat.card_Ico, hk]
        omega
      exact ⟨hcard_omega, by rw [hk]; omega, hcard_holo⟩
  refine ⟨hcounts.1, hcounts.2.1, hcounts.2.2, ?_⟩
  intro k hk
  simp only [omegaSet, Finset.mem_filter, Finset.mem_Ico] at hk
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  split_ifs with hlt
  · have hs_pos : (0 : ℝ) < 1 - 2 * (k : ℝ) / (d : ℝ) := by
      have h1 : 2 * (k : ℝ) < (d : ℝ) := by exact_mod_cast hlt
      have h2 : 2 * (k : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr h1
      linarith
    have heq : (2 : ℝ) - 2 * (k : ℝ) / (d : ℝ) = (1 - 2 * (k : ℝ) / (d : ℝ)) + 1 := by ring
    rw [heq, Real.Gamma_add_one (ne_of_gt hs_pos)]
  · congr 1
    have hle : 2 * k ≤ 2 * d := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hd_ne]

/-! ### Part 2: Lemma 4.2(2) — CM type, character sums, and active Hodge characters -/

private theorem zmod_unit_val_pos {d : ℕ} [NeZero d] (hd : 3 ≤ d) (k : (ZMod d)ˣ) :
    0 < (k : ZMod d).val := by
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  have hne : (k : ZMod d) ≠ 0 := Units.ne_zero k
  exact Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero _).mp h0)

private theorem zmod_unit_two_mul_val_ne {d : ℕ} [NeZero d] (hd : 3 ≤ d) (k : (ZMod d)ˣ) :
    2 * (k : ZMod d).val ≠ d := by
  intro heq
  have hcop : Nat.Coprime (k : ZMod d).val d :=
    (ZMod.isUnit_iff_coprime (k : ZMod d).val d).mp (by simp)
  have hdvd : (k : ZMod d).val ∣ d := ⟨2, by omega⟩
  have h1 : (k : ZMod d).val = 1 := by
    have := Nat.dvd_gcd (dvd_refl (k : ZMod d).val) hdvd
    rw [hcop.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  omega

private theorem zmod_neg_unit_val {d : ℕ} [NeZero d] (hd : 3 ≤ d) (k : (ZMod d)ˣ) :
    ((-k : (ZMod d)ˣ) : ZMod d).val = d - (k : ZMod d).val := by
  have hpos : 0 < (k : ZMod d).val := zmod_unit_val_pos hd k
  have hlt : (k : ZMod d).val < d := (k : ZMod d).val_lt
  have hval : (-(k : ZMod d)).val = d - (k : ZMod d).val := by
    rw [ZMod.neg_val']
    have h1 : d - (k : ZMod d).val < d := by omega
    exact Nat.mod_eq_of_lt h1
  simpa using hval

private theorem cmType_props (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    Disjoint (cmType d) ((cmType d).image (fun k => -k)) ∧
    (cmType d) ∪ ((cmType d).image (fun k => -k)) = Finset.univ ∧
    (cmType d).card = d.totient / 2 := by
  have hdisj : Disjoint (cmType d) ((cmType d).image (fun k => -k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_image] at hk2
    rcases hk2 with ⟨j, hj, rfl⟩
    simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hj
    rw [zmod_neg_unit_val hd j] at hk1
    have hlt := (j : ZMod d).val_lt
    omega
  have hunion : (cmType d) ∪ ((cmType d).image (fun k => -k)) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true,
      cmType, Finset.mem_filter, true_and]
    by_cases h : d < 2 * (k : ZMod d).val
    · exact Or.inl h
    · right
      refine ⟨-k, ?_, neg_neg k⟩
      rw [zmod_neg_unit_val hd k]
      have hne := zmod_unit_two_mul_val_ne hd k
      have hlt := (k : ZMod d).val_lt
      omega
  have hcard : (cmType d).card = d.totient / 2 := by
    have hsum : (cmType d).card + ((cmType d).image (fun k => -k)).card =
        (Finset.univ : Finset (ZMod d)ˣ).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have himg : ((cmType d).image (fun k => -k)).card = (cmType d).card :=
      Finset.card_image_of_injective _ neg_injective
    have huniv : (Finset.univ : Finset (ZMod d)ˣ).card = d.totient := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient]
    omega
  exact ⟨hdisj, hunion, hcard⟩

private theorem sum_units_eq_sum_zmod {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d) :
    ∑ k : (ZMod d)ˣ, ψ (k : ZMod d) = ∑ x : ZMod d, ψ x := by
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod d => IsUnit x)]
  have hnon : ∑ x ∈ Finset.univ.filter (fun x : ZMod d => ¬ IsUnit x), ψ x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    exact ψ.map_nonunit (Finset.mem_filter.mp hx).2
  rw [hnon, add_zero]
  refine Finset.sum_bij (fun x hx => (Finset.mem_filter.mp hx).2.unit) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ hx₁ x₂ hx₂ h
    have := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) h
    simpa using this
  · intro u _
    exact ⟨(u : ZMod d), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
      Units.ext (by simp)⟩
  · intro x hx; simp

private theorem hodgeCharEval_even_ne_one' (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hne : χ ≠ 1) (heven : χ.Even) :
    hodgeCharEval χ = 0 := by
  have hcm := cmType_props d hd
  have hinv_even : χ⁻¹.Even := by
    change χ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv, heven, Ring.inverse_one]
  have hinv_ne : χ⁻¹ ≠ 1 := fun h => hne (inv_eq_one.mp h)
  have hsum_img : ∑ k ∈ (cmType d).image (fun k => -k), χ⁻¹ (k : ZMod d) = hodgeCharEval χ := by
    rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    unfold hodgeCharEval
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa using DirichletCharacter.Even.eval_neg χ⁻¹ (k : ZMod d) hinv_even
  have htwo : 2 * hodgeCharEval χ = ∑ k : (ZMod d)ˣ, χ⁻¹ (k : ZMod d) := by
    calc 2 * hodgeCharEval χ
        = hodgeCharEval χ + hodgeCharEval χ := by ring
      _ = ∑ k ∈ cmType d, χ⁻¹ (k : ZMod d) +
          ∑ k ∈ (cmType d).image (fun k => -k), χ⁻¹ (k : ZMod d) := by
            rw [hsum_img]; rfl
      _ = ∑ k ∈ (cmType d) ∪ ((cmType d).image (fun k => -k)), χ⁻¹ (k : ZMod d) :=
            (Finset.sum_union hcm.1).symm
      _ = ∑ k : (ZMod d)ˣ, χ⁻¹ (k : ZMod d) := by rw [hcm.2.1]
  have hzero : ∑ k : (ZMod d)ˣ, χ⁻¹ (k : ZMod d) = 0 := by
    rw [sum_units_eq_sum_zmod]
    exact MulChar.sum_eq_zero_of_ne_one hinv_ne
  exact (mul_eq_zero.mp (htwo.trans hzero)).resolve_left (by norm_num)

private theorem hodgeCharEval_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    hodgeCharEval (1 : DirichletCharacter ℂ n) = ((n.totient / 2 : ℕ) : ℂ) ∧
    hodgeCharEval (1 : DirichletCharacter ℂ n) ≠ 0 := by
  have hcm := cmType_props n hn
  have heq : hodgeCharEval (1 : DirichletCharacter ℂ n) = ((n.totient / 2 : ℕ) : ℂ) := by
    unfold hodgeCharEval
    rw [inv_one]
    have h1 : ∀ k ∈ cmType n, (1 : DirichletCharacter ℂ n) (k : ZMod n) = 1 :=
      fun k _ => MulChar.one_apply k.isUnit
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcm.2.2]
  have hpos : 0 < n.totient / 2 := by
    have h2 : 2 ≤ n.totient := by
      have heven := Nat.totient_even (by omega : 2 < n)
      have hpos' := Nat.totient_pos.mpr (by omega : 0 < n)
      rcases heven with ⟨k, hk⟩
      omega
    omega
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.cast_ne_zero.mpr (ne_of_gt hpos)

private theorem odd_level_ge_three {d₀ : ℕ} [NeZero d₀] {χ : DirichletCharacter ℂ d₀}
    (hodd : χ.Odd) : 3 ≤ d₀ := by
  have hne0 : d₀ ≠ 0 := NeZero.ne d₀
  by_contra hlt
  have hcases : d₀ = 1 ∨ d₀ = 2 := by omega
  rcases hcases with rfl | rfl
  · have h1 : (-1 : ZMod 1) = 1 := by decide
    have hodd' : χ (-1) = -1 := hodd
    rw [h1, map_one] at hodd'
    norm_num at hodd'
  · have h1 : (-1 : ZMod 2) = 1 := by decide
    have hodd' : χ (-1) = -1 := hodd
    rw [h1, map_one] at hodd'
    norm_num at hodd'

private theorem zmod_cast_val_mod {d₀ m : ℕ} [NeZero d₀] [NeZero m] (hm : m ∣ d₀) (x : ZMod d₀) :
    (ZMod.cast x : ZMod m).val = x.val % m := by
  have h : (ZMod.cast x : ZMod m) = (x.val : ZMod m) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.cast_natCast hm x.val
  rw [h, ZMod.val_natCast]

private theorem zmod_val_one_of_gt_one {m : ℕ} (hm : 1 < m) :
    (1 : ZMod m).val = 1 := by
  have : NeZero m := ⟨by omega⟩
  have h := ZMod.val_natCast (n := m) 1
  simpa [Nat.mod_eq_of_lt hm] using h

private theorem primitive_mod_four_ne_two {d₀ : ℕ} [NeZero d₀] {χ : DirichletCharacter ℂ d₀}
    (hprim : χ.IsPrimitive) : d₀ % 4 ≠ 2 := by
  intro hmod
  set m := d₀ / 2 with hm_def
  have hd₀_eq : d₀ = 2 * m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have hm_dvd : m ∣ d₀ := ⟨2, by omega⟩
  have hm_lt : m < d₀ := by omega
  have : NeZero m := ⟨by omega⟩
  have hfact : χ.FactorsThrough m := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd]
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hcast : ZMod.cast (x : ZMod d₀) = (1 : ZMod m) := by
      have := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) hx
      simpa [ZMod.unitsMap_val] using this
    have hmod_m : (x : ZMod d₀).val % m = (1 : ZMod m).val := by
      rw [← zmod_cast_val_mod hm_dvd (x : ZMod d₀), hcast]
    have hcop : Nat.Coprime (x : ZMod d₀).val d₀ :=
      (ZMod.isUnit_iff_coprime (x : ZMod d₀).val d₀).mp (by simp)
    have hx_odd : (x : ZMod d₀).val % 2 = 1 := by
      have h2dvd : ¬ (2 ∣ (x : ZMod d₀).val) := by
        intro h2
        have h2' : 2 ∣ Nat.gcd (x : ZMod d₀).val d₀ := Nat.dvd_gcd h2 ⟨m, hd₀_eq⟩
        rw [hcop.gcd_eq_one] at h2'
        omega
      omega
    have hx_lt : (x : ZMod d₀).val < 2 * m := by
      rw [← hd₀_eq]; exact (x : ZMod d₀).val_lt
    have hx_val : (x : ZMod d₀).val = 1 := by
      by_cases hm1 : m = 1
      · omega
      · have h1m : (1 : ZMod m).val = 1 := zmod_val_one_of_gt_one (by omega)
        rw [h1m] at hmod_m
        have hdm := Nat.div_add_mod (x : ZMod d₀).val m
        rw [hmod_m] at hdm
        set q := (x : ZMod d₀).val / m
        have hq : q < 2 := by nlinarith
        interval_cases q <;> omega
    have hx1 : x = 1 := by
      apply Units.ext
      rw [Units.val_one, ← ZMod.natCast_zmod_val (x : ZMod d₀), hx_val, Nat.cast_one]
    rw [hx1, map_one]
  have hdvd : χ.conductor ∣ m := χ.conductor_dvd_of_mem_conductorSet hfact
  rw [hprim] at hdvd
  have hle : d₀ ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem primitive_four_dvd_eval_half {d₀ : ℕ} [NeZero d₀] {χ : DirichletCharacter ℂ d₀}
    (hprim : χ.IsPrimitive) (h4 : 4 ∣ d₀) :
    χ ((1 + d₀ / 2 : ℕ) : ZMod d₀) = -1 := by
  set ℓ := d₀ / 2 with hℓ_def
  have hd₀_eq : d₀ = 2 * ℓ := by omega
  have hℓ_even : 2 ∣ ℓ := by omega
  have hℓ_ge : 2 ≤ ℓ := by
    have hne0 := NeZero.ne d₀
    omega
  have hℓ_dvd : ℓ ∣ d₀ := ⟨2, by omega⟩
  have hsq : (((1 + ℓ : ℕ) : ZMod d₀)) * (((1 + ℓ : ℕ) : ZMod d₀)) = 1 := by
    have hnat : (1 + ℓ) * (1 + ℓ) = 1 + d₀ * (1 + ℓ / 2) := by
      rcases hℓ_even with ⟨t, ht⟩
      have hdiv : ℓ / 2 = t := by omega
      nlinarith
    have := congrArg (fun k : ℕ => (k : ZMod d₀)) hnat
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using this
  let u : (ZMod d₀)ˣ :=
    ⟨((1 + ℓ : ℕ) : ZMod d₀), ((1 + ℓ : ℕ) : ZMod d₀), hsq, hsq⟩
  have hu_sq : u * u = 1 := Units.ext hsq
  have hχ_sq : (χ u) ^ 2 = 1 := by
    rw [sq, ← map_mul, ← Units.val_mul, hu_sq, Units.val_one, map_one]
  rcases sq_eq_one_iff.mp hχ_sq with h1 | hm1
  · exfalso
    have hfact : χ.FactorsThrough ℓ := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hℓ_dvd]
      intro x hx
      rw [MonoidHom.mem_ker] at hx ⊢
      have hcast : ZMod.cast (x : ZMod d₀) = (1 : ZMod ℓ) := by
        have := congrArg (fun v : (ZMod ℓ)ˣ => (v : ZMod ℓ)) hx
        simpa [ZMod.unitsMap_val] using this
      have : NeZero ℓ := ⟨by omega⟩
      have hmod_ℓ : (x : ZMod d₀).val % ℓ = (1 : ZMod ℓ).val := by
        rw [← zmod_cast_val_mod hℓ_dvd (x : ZMod d₀), hcast]
      have h1ℓ : (1 : ZMod ℓ).val = 1 := zmod_val_one_of_gt_one (by omega)
      rw [h1ℓ] at hmod_ℓ
      have hx_lt : (x : ZMod d₀).val < 2 * ℓ := by
        rw [← hd₀_eq]; exact (x : ZMod d₀).val_lt
      have hcases : (x : ZMod d₀).val = 1 ∨ (x : ZMod d₀).val = 1 + ℓ := by
        have hdm := Nat.div_add_mod (x : ZMod d₀).val ℓ
        rw [hmod_ℓ] at hdm
        set q := (x : ZMod d₀).val / ℓ
        have hq : q < 2 := by nlinarith
        interval_cases q <;> omega
      rcases hcases with hx1 | hxu
      · have : x = 1 := Units.ext (by
          rw [Units.val_one, ← ZMod.natCast_zmod_val (x : ZMod d₀), hx1, Nat.cast_one])
        rw [this, map_one]
      · have : x = u := Units.ext (by
          show (x : ZMod d₀) = ((1 + ℓ : ℕ) : ZMod d₀)
          rw [← ZMod.natCast_zmod_val (x : ZMod d₀), hxu])
        rw [this]
        exact Units.ext (by simpa [MulChar.coe_toUnitHom] using h1)
    have hdvd : χ.conductor ∣ ℓ := χ.conductor_dvd_of_mem_conductorSet hfact
    rw [hprim] at hdvd
    have hle : d₀ ≤ ℓ := Nat.le_of_dvd (by omega) hdvd
    omega
  · simpa [u] using hm1

private theorem hodgeCharEval_eq_sum_Ico {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) :
    hodgeCharEval χ =
      ∑ k ∈ Finset.Ico 1 d, (if d < 2 * k then (1 : ℂ) else 0) * χ⁻¹ (k : ZMod d) := by
  unfold hodgeCharEval
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have h1 : ∑ k ∈ Finset.filter (fun k => d < 2 * k) (Finset.Ico 1 d), χ⁻¹ (k : ZMod d) =
      ∑ k ∈ Finset.filter (fun k => d < 2 * k ∧ Nat.Coprime k d) (Finset.Ico 1 d),
        χ⁻¹ (k : ZMod d) := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hk hnot
      simp only [Finset.mem_filter] at hk hnot
      have hncop : ¬ Nat.Coprime k d := fun hc => hnot ⟨hk.1, hk.2, hc⟩
      have hnu : ¬ IsUnit (k : ZMod d) := by
        rwa [ZMod.isUnit_iff_coprime]
      exact χ⁻¹.map_nonunit hnu
  rw [h1]
  refine Finset.sum_bij (fun (u : (ZMod d)ˣ) _ => (u : ZMod d).val) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨zmod_unit_val_pos hd u, (u : ZMod d).val_lt⟩, hu, ?_⟩
    exact (ZMod.isUnit_iff_coprime (u : ZMod d).val d).mp (by simp)
  · intro u₁ _ u₂ _ h
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (u₁ : ZMod d), ← ZMod.natCast_zmod_val (u₂ : ZMod d), h]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    have hu : IsUnit (k : ZMod d) := (ZMod.isUnit_iff_coprime k d).mpr hk.2.2
    refine ⟨hu.unit, ?_, ?_⟩
    · simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv : (hu.unit : ZMod d).val = k := by
        simpa [IsUnit.unit_spec] using ZMod.val_natCast_of_lt hk.1.2
      rw [hv]
      exact hk.2.1
    · simpa [IsUnit.unit_spec] using ZMod.val_natCast_of_lt hk.1.2
  · intro u _
    simp only [ZMod.natCast_zmod_val]

private theorem hodgeCharEval_primitive_odd {d₀ : ℕ} [NeZero d₀]
    (χ : DirichletCharacter ℂ d₀) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    3 ≤ d₀ ∧ d₀ % 4 ≠ 2 ∧
    hodgeCharEval χ = (2 - χ (2 : ZMod d₀)) * genBernoulli1 χ⁻¹ ∧
    (2 - χ (2 : ZMod d₀)) ≠ 0 := by
  have hd3 : 3 ≤ d₀ := odd_level_ge_three hodd
  have hmod4 : d₀ % 4 ≠ 2 := primitive_mod_four_ne_two hprim
  have hd0_ne : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d₀)
  have hsplit : hodgeCharEval χ =
      2 * genBernoulli1 χ⁻¹ -
        (1 / (d₀ : ℂ)) * ∑ k ∈ Finset.Ico 1 d₀, ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀) := by
    rw [hodgeCharEval_eq_sum_Ico hd3 χ]
    unfold genBernoulli1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    by_cases hmid : 2 * k = d₀
    · have hncop : ¬ Nat.Coprime k d₀ := by
        intro hc
        have hdvd : k ∣ d₀ := ⟨2, by omega⟩
        have h1 : k = 1 := by
          have := Nat.dvd_gcd (dvd_refl k) hdvd
          rw [hc.gcd_eq_one] at this
          exact Nat.dvd_one.mp this
        omega
      have hnu : ¬ IsUnit (k : ZMod d₀) := by rwa [ZMod.isUnit_iff_coprime]
      rw [χ⁻¹.map_nonunit hnu]
      simp
    · by_cases hlt : d₀ < 2 * k
      · have hmod : 2 * k % d₀ = 2 * k - d₀ := by
          have h1 : 2 * k = d₀ + (2 * k - d₀) := by omega
          have h2 : 2 * k - d₀ < d₀ := by omega
          conv_lhs => rw [h1, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt h2
        simp only [hlt, ↓reduceIte, one_mul, hmod, Nat.cast_sub (by omega : d₀ ≤ 2 * k),
          Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hd0_ne]
        ring
      · have hmod : 2 * k % d₀ = 2 * k := Nat.mod_eq_of_lt (by omega)
        simp only [hlt, ↓reduceIte, zero_mul, hmod, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hd0_ne]
        ring
  have hsecond :
      (1 / (d₀ : ℂ)) * ∑ k ∈ Finset.Ico 1 d₀, ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀) =
        χ (2 : ZMod d₀) * genBernoulli1 χ⁻¹ := by
    by_cases hodd_d : d₀ % 2 = 1
    · -- Case 1: d₀ odd, 2 is a unit mod d₀
      have hcop2 : Nat.Coprime 2 d₀ := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      have hu2 : IsUnit (2 : ZMod d₀) := (ZMod.isUnit_iff_coprime 2 d₀).mpr hcop2
      have hχ2_mul : χ (2 : ZMod d₀) * χ⁻¹ (2 : ZMod d₀) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu2]
      unfold genBernoulli1
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => 2 * k % d₀) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico] at hk ⊢
        refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ (by omega)⟩
        have hdvd : d₀ ∣ 2 * k := Nat.dvd_of_mod_eq_zero h0
        have hdvd' : d₀ ∣ k := hcop2.symm.dvd_of_dvd_mul_left hdvd
        have hle : d₀ ≤ k := Nat.le_of_dvd (by omega) hdvd'
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_Ico] at hk₁ hk₂
        have hz : ((2 : ZMod d₀) * (k₁ : ZMod d₀)) = ((2 : ZMod d₀) * (k₂ : ZMod d₀)) := by
          have := congrArg (fun a : ℕ => (a : ZMod d₀)) heq
          simpa [ZMod.natCast_mod, Nat.cast_mul] using this
        have hkeq : (k₁ : ZMod d₀) = (k₂ : ZMod d₀) := hu2.mul_left_cancel hz
        have := congrArg ZMod.val hkeq
        rwa [ZMod.val_natCast_of_lt hk₁.2, ZMod.val_natCast_of_lt hk₂.2] at this
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        let k_z : ZMod d₀ := (hu2.unit⁻¹ : (ZMod d₀)ˣ) * (b : ZMod d₀)
        have hkz_ne : k_z ≠ 0 := by
          intro h0
          have hb0 : (b : ZMod d₀) = 0 := by
            have := congrArg (fun z : ZMod d₀ => (hu2.unit : ZMod d₀) * z) h0
            rw [mul_zero] at this
            simpa [k_z, ← mul_assoc, ← Units.val_mul] using this
          have hv := congrArg ZMod.val hb0
          rw [ZMod.val_natCast_of_lt hb.2, ZMod.val_zero] at hv
          omega
        refine ⟨k_z.val, Finset.mem_Ico.mpr
          ⟨Nat.pos_of_ne_zero fun h0 => hkz_ne ((ZMod.val_eq_zero _).mp h0), k_z.val_lt⟩, ?_⟩
        have hmul_z : ((2 * k_z.val : ℕ) : ZMod d₀) = (b : ZMod d₀) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          show (2 : ZMod d₀) * ((hu2.unit⁻¹ : (ZMod d₀)ˣ) * (b : ZMod d₀)) = (b : ZMod d₀)
          rw [← mul_assoc]
          have h2u : (2 : ZMod d₀) * (hu2.unit⁻¹ : (ZMod d₀)ˣ) = 1 := by
            simp
          rw [h2u, one_mul]
        have hval := congrArg ZMod.val hmul_z
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hb.2] at hval
        exact hval
      · intro k _
        have hcast : ((2 * k % d₀ : ℕ) : ZMod d₀) = (2 : ZMod d₀) * (k : ZMod d₀) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast, map_mul]
        calc ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀)
            = ((2 * k % d₀ : ℕ) : ℂ) * ((χ (2 : ZMod d₀) * χ⁻¹ (2 : ZMod d₀)) * χ⁻¹ (k : ZMod d₀)) := by
                rw [hχ2_mul, one_mul]
          _ = χ (2 : ZMod d₀) * (((2 * k % d₀ : ℕ) : ℂ) * (χ⁻¹ (2 : ZMod d₀) * χ⁻¹ (k : ZMod d₀))) := by
                ring
    · -- Case 2: 4 ∣ d₀
      have h4 : 4 ∣ d₀ := by omega
      have hnu2 : ¬ IsUnit (2 : ZMod d₀) := by
        have hnu2' : ¬ IsUnit ((2 : ℕ) : ZMod d₀) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc
          have h2d : 2 ∣ Nat.gcd 2 d₀ := Nat.dvd_gcd (dvd_refl 2) (dvd_trans (by decide : 2 ∣ 4) h4)
          rw [hc.gcd_eq_one] at h2d
          omega
        simpa using hnu2'
      rw [χ.map_nonunit hnu2, zero_mul]
      suffices hsum0 :
          ∑ k ∈ Finset.Ico 1 d₀, ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀) = 0 by
        rw [hsum0, mul_zero]
      set ℓ := d₀ / 2 with hℓ_def
      have hd₀_eq : d₀ = 2 * ℓ := by omega
      have hℓ_even : 2 ∣ ℓ := by omega
      have hχu : χ ((1 + ℓ : ℕ) : ZMod d₀) = -1 := primitive_four_dvd_eval_half hprim h4
      have hχinv_u : χ⁻¹ ((1 + ℓ : ℕ) : ZMod d₀) = -1 := by
        rw [MulChar.inv_apply_eq_inv, hχu, Ring.inverse_eq_inv', inv_neg, inv_one]
      have hshift_χ : ∀ k : ℕ, χ⁻¹ ((k + ℓ : ℕ) : ZMod d₀) = -χ⁻¹ (k : ZMod d₀) := by
        intro k
        by_cases hcop : Nat.Coprime k d₀
        · have hk_odd : k % 2 = 1 := by
            by_contra hev
            have h2k : 2 ∣ k := by omega
            have h2g : 2 ∣ Nat.gcd k d₀ := Nat.dvd_gcd h2k (dvd_trans (by decide : 2 ∣ 4) h4)
            rw [hcop.gcd_eq_one] at h2g
            omega
          have hcong : ((k + ℓ : ℕ) : ZMod d₀) = (k : ZMod d₀) * ((1 + ℓ : ℕ) : ZMod d₀) := by
            have hnat : k * (1 + ℓ) = (k + ℓ) + d₀ * (k / 2) := by
              have : k = 2 * (k / 2) + 1 := by omega
              nlinarith
            have := congrArg (fun a : ℕ => (a : ZMod d₀)) hnat
            simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using this.symm
          rw [hcong, map_mul, hχinv_u, mul_neg_one]
        · have hncop' : ¬ Nat.Coprime (k + ℓ) d₀ := by
            intro hc'
            apply hcop
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hgne
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgne
            have hpk : p ∣ k := dvd_trans hpg (Nat.gcd_dvd_left k d₀)
            have hpd : p ∣ d₀ := dvd_trans hpg (Nat.gcd_dvd_right k d₀)
            have hpℓ : p ∣ ℓ := by
              by_cases hp2 : p = 2
              · subst hp2; exact hℓ_even
              · rw [hd₀_eq] at hpd
                refine (hp.dvd_mul.mp hpd).resolve_left fun h => hp2 ?_
                have hle := Nat.le_of_dvd (by decide) h
                have hge := hp.two_le
                omega
            have hpkl : p ∣ k + ℓ := dvd_add hpk hpℓ
            have hpg' : p ∣ Nat.gcd (k + ℓ) d₀ := Nat.dvd_gcd hpkl hpd
            rw [hc'.gcd_eq_one] at hpg'
            exact hp.not_dvd_one hpg'
          rw [χ⁻¹.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),
            χ⁻¹.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), neg_zero]
      have hsplit_ico : Finset.Ico 1 d₀ =
          (Finset.Ico 1 ℓ ∪ {ℓ}) ∪ Finset.Ico (ℓ + 1) d₀ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hd1 : Disjoint (Finset.Ico 1 ℓ ∪ {ℓ}) (Finset.Ico (ℓ + 1) d₀) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hk1 hk2
        omega
      have hd2 : Disjoint (Finset.Ico 1 ℓ) {ℓ} := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hk1 hk2
        omega
      rw [hsplit_ico, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hmid0 : ((2 * ℓ % d₀ : ℕ) : ℂ) * χ⁻¹ (ℓ : ZMod d₀) = 0 := by
        rw [← hd₀_eq, Nat.mod_self, Nat.cast_zero, zero_mul]
      rw [hmid0, add_zero]
      have hhi : ∑ k ∈ Finset.Ico (ℓ + 1) d₀, ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀) =
          -(∑ k ∈ Finset.Ico 1 ℓ, ((2 * k % d₀ : ℕ) : ℂ) * χ⁻¹ (k : ZMod d₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => k - ℓ) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          exact ⟨k + ℓ, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hk_eq : k = (k - ℓ) + ℓ := by omega
          conv_lhs => rw [hk_eq]
          have hmod_eq : 2 * (k - ℓ + ℓ) % d₀ = 2 * (k - ℓ) % d₀ := by
            have : 2 * (k - ℓ + ℓ) = 2 * (k - ℓ) + d₀ := by omega
            rw [this, Nat.add_mod_right]
          rw [hmod_eq, hshift_χ (k - ℓ), mul_neg]
      rw [hhi, add_neg_cancel]
  have heval : hodgeCharEval χ = (2 - χ (2 : ZMod d₀)) * genBernoulli1 χ⁻¹ := by
    rw [hsplit, hsecond]
    ring
  have hfac_ne : (2 : ℂ) - χ (2 : ZMod d₀) ≠ 0 := by
    intro h0
    have hEq : χ (2 : ZMod d₀) = 2 := (sub_eq_zero.mp h0).symm
    have hle : ‖χ (2 : ZMod d₀)‖ ≤ 1 := χ.norm_le_one (2 : ZMod d₀)
    rw [hEq] at hle
    norm_num at hle
  exact ⟨hd3, hmod4, heval, hfac_ne⟩

private theorem card_odd_characters (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    letI := Classical.decPred (fun χ : DirichletCharacter ℂ n => χ.Odd)
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)).card = n.totient / 2 := by
  classical
  have hneg_ne : (-1 : ZMod n) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod n) = 0 := by
      have := sub_eq_zero.mpr h.symm
      simpa [sub_neg_eq_add, one_add_one_eq_two] using this
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsum : ∑ χ : DirichletCharacter ℂ n, χ (-1) = 0 :=
    DirichletCharacter.sum_characters_eq_zero (R := ℂ) hneg_ne
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun χ : DirichletCharacter ℂ n => χ.Odd)] at hsum
  have hodd_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd), χ (-1) =
      -((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)).card : ℂ) := by
    have h1 : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd),
        χ (-1) = -1 := fun χ hχ => (Finset.mem_filter.mp hχ).2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have heven_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd), χ (-1) =
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd)).card : ℂ) := by
    have h1 : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd),
        χ (-1) = 1 := by
      intro χ hχ
      have hnot := (Finset.mem_filter.mp hχ).2
      exact (χ.even_or_odd).resolve_right hnot
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hodd_sum, heven_sum] at hsum
  have hcard_eq :
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)).card =
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd)).card := by
    have hc : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)).card : ℂ) =
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd)).card : ℂ) := by
      linear_combination -hsum
    exact_mod_cast hc
  have htot : (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)).card +
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => ¬ χ.Odd)).card =
      Fintype.card (DirichletCharacter ℂ n) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq, Finset.card_univ]
  have hcard_all : Fintype.card (DirichletCharacter ℂ n) = n.totient := by
    rw [← ZMod.card_units_eq_totient]
    have hsum1 := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod n)
    simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte] at hsum1
    have hnat : (Fintype.card (DirichletCharacter ℂ n) : ℂ) = (Fintype.card (ZMod n)ˣ : ℂ) := by
      simpa [Nat.card_eq_fintype_card] using hsum1
    exact_mod_cast hnat
  omega

private theorem zmod_cast_neg_one {n d : ℕ} (hd : d ∣ n) :
    (ZMod.cast (-1 : ZMod n) : ZMod d) = (-1 : ZMod d) := by
  have h : (ZMod.castHom hd (ZMod d)) (-1 : ZMod n) = -1 := by
    rw [map_neg, map_one]
  simpa using h

theorem lem_4_2_2_hodge_character_sums_and_mt_dim_proved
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
    Set.ncard { χ : DirichletCharacter ℂ n | isActiveHodgeChar n χ } = 1 + n.totient / 2 := by
  classical
  have hiff : ∀ χ : DirichletCharacter ℂ n, isActiveHodgeChar n χ ↔ (χ = 1 ∨ χ.Odd) := by
    intro χ
    constructor
    · rintro ⟨d, hd, hd3, χ_d, hchg, hne0⟩
      have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
      by_cases h1 : χ = 1
      · exact Or.inl h1
      · right
        rcases χ.even_or_odd with heven | hodd
        · exfalso
          have hχd_ne : χ_d ≠ 1 := by
            intro h
            apply h1
            rw [← hchg, h, DirichletCharacter.changeLevel_one]
          have hχd_even : χ_d.Even := by
            change χ_d (-1) = 1
            have hneg := DirichletCharacter.changeLevel_eq_cast_of_dvd χ_d hd (-1 : (ZMod n)ˣ)
            rw [hchg, Units.val_neg, Units.val_one, zmod_cast_neg_one hd] at hneg
            exact hneg.symm.trans heven
          exact hne0 (hodgeCharEval_even_ne_one' d hd3 χ_d hχd_ne hχd_even)
        · exact hodd
    · rintro (rfl | hodd)
      · exact ⟨n, dvd_refl n, hn, 1, DirichletCharacter.changeLevel_one (dvd_refl n),
          (hodgeCharEval_one n hn).2⟩
      · set d₀ := χ.conductor
        have hd₀ : d₀ ∣ n := χ.conductor_dvd_level
        have : NeZero d₀ := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd₀⟩
        set χ₀ := χ.primitiveCharacter
        have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
        have hchg : DirichletCharacter.changeLevel hd₀ χ₀ = χ :=
          χ.changeLevel_primitiveCharacter
        have hodd₀ : χ₀.Odd := by
          change χ₀ (-1) = -1
          have hneg := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd₀ (-1 : (ZMod n)ˣ)
          rw [hchg, Units.val_neg, Units.val_one, zmod_cast_neg_one hd₀] at hneg
          exact hneg.symm.trans hodd
        have hpr := hodgeCharEval_primitive_odd χ₀ hprim hodd₀
        have hinv_prim : χ₀⁻¹.IsPrimitive := by
          unfold DirichletCharacter.IsPrimitive
          rw [DirichletCharacter.conductor_inv]
          exact hprim
        have hinv_odd : χ₀⁻¹.Odd := by
          change χ₀⁻¹ (-1) = -1
          rw [MulChar.inv_apply_eq_inv, hodd₀, Ring.inverse_eq_inv', inv_neg, inv_one]
        have hBne : genBernoulli1 χ₀⁻¹ ≠ 0 := hWas.odd_ne_zero hd₀ χ₀⁻¹ hinv_prim hinv_odd
        refine ⟨d₀, hd₀, hpr.1, χ₀, hchg, ?_⟩
        rw [hpr.2.2.1]
        exact mul_ne_zero hpr.2.2.2 hBne
  refine ⟨fun d _ hd => cmType_props d hd,
    fun d _ hd χ hne heven => hodgeCharEval_even_ne_one' d hd χ hne heven,
    hodgeCharEval_one n hn,
    fun d₀ _ _ χ hprim hodd => hodgeCharEval_primitive_odd χ hprim hodd,
    hiff, ?_⟩
  have hset : { χ : DirichletCharacter ℂ n | isActiveHodgeChar n χ } =
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ = 1 ∨ χ.Odd)) :
        Set (DirichletCharacter ℂ n)) := by
    ext χ
    simp [hiff]
  rw [hset, Set.ncard_coe_finset]
  have hfilt : Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ = 1 ∨ χ.Odd) =
      insert (1 : DirichletCharacter ℂ n)
        (Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd)) := by
    ext χ
    simp [Finset.mem_insert]
  have h1_not_odd : (1 : DirichletCharacter ℂ n) ∉
      Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.Odd) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hodd
    have h1 : (1 : DirichletCharacter ℂ n) (-1) = 1 :=
      MulChar.one_apply (-1 : (ZMod n)ˣ).isUnit
    have hodd' : (1 : DirichletCharacter ℂ n) (-1) = -1 := hodd
    rw [h1] at hodd'
    norm_num at hodd'
  rw [hfilt, Finset.card_insert_of_notMem h1_not_odd, card_odd_characters n hn]
  omega

end RohrlichLang.Proofs
