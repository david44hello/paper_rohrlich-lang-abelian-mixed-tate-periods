/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import RohrlichLang.Defs.Core
import RohrlichLang.Proofs.Disjointness
import RohrlichLang.Proofs.Kubert
import RohrlichLang.Proofs.CyclicCurves

noncomputable section

namespace RohrlichLang.Proofs

open scoped BigOperators TensorProduct Cardinal
open RohrlichLang

/-! ### Part A: Helper lemmas for fibers in `ZMod n` and `2 · Sat(R_n) ≤ R_n` -/

/-- For `m ∣ n` (`m ≥ 1`) and `x ∈ m Q_n` (`∃ y, m * y = x`), `m ∣ x.val` and the fiber
`{y : ZMod n | m * y = x}` equals the injective image of `Finset.range m` under
`k ↦ ((x.val / m + k * (n / m) : ℕ) : ZMod n)`. -/
private lemma zmod_mul_fiber_eq {n m : ℕ} [NeZero n] (hm : m ∣ n) (hm1 : 1 ≤ m)
    {x : Qn n} (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    m ∣ x.val ∧
    Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x) =
      (Finset.range m).image (fun k => ((x.val / m + k * (n / m) : ℕ) : Qn n)) ∧
    Set.InjOn (fun k : ℕ => ((x.val / m + k * (n / m) : ℕ) : Qn n)) (Finset.range m : Set ℕ) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
  have hmdvd : m ∣ x.val := by
    rcases hx with ⟨y, rfl⟩
    have hval : ((m : Qn n) * y).val = (m * y.val) % n := by
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hval]
    exact (Nat.dvd_mod_iff hm).mpr (dvd_mul_right m y.val)
  have hmb : m * (x.val / m) = x.val := Nat.mul_div_cancel' hmdvd
  have hb_lt : x.val / m < n / m := by
    have h1 : m * (x.val / m) < m * (n / m) := by rw [hmb, hmul]; exact x.val_lt
    exact (Nat.mul_lt_mul_left (by omega)).mp h1
  have hinj : Set.InjOn (fun k : ℕ => ((x.val / m + k * (n / m) : ℕ) : Qn n))
      (Finset.range m : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1 : k₁ < m := Finset.mem_range.mp hk₁
    have hk2 : k₂ < m := Finset.mem_range.mp hk₂
    have hlt1 : x.val / m + k₁ * (n / m) < n := by
      have : k₁ * (n / m) + (n / m) ≤ m * (n / m) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk1
      omega
    have hlt2 : x.val / m + k₂ * (n / m) < n := by
      have : k₂ * (n / m) + (n / m) ≤ m * (n / m) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk2
      omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hnm_pos : 0 < n / m := by
      by_contra h0; push Not at h0
      have : n / m = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hmul; omega
    have : k₁ * (n / m) = k₂ * (n / m) := by omega
    exact Nat.eq_of_mul_eq_mul_right hnm_pos this
  refine ⟨hmdvd, ?_, hinj⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    have hval : (m * y.val) % n = x.val := by
      have h1 := congrArg ZMod.val hy
      rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod] at h1
      exact h1
    have hmod_div : m * y.val = x.val + (m * y.val / n) * n := by
      have := (Nat.div_add_mod (m * y.val) n).symm
      rw [hval, mul_comm n] at this
      omega
    let k := m * y.val / n
    have hk_lt : k < m := by
      have h1 : m * y.val < m * n := Nat.mul_lt_mul_of_pos_left y.val_lt (by omega)
      exact Nat.div_lt_of_lt_mul (by linarith)
    refine ⟨k, hk_lt, ?_⟩
    have hy_eq : y.val = x.val / m + k * (n / m) := by
      have h2 : m * y.val = m * (x.val / m + k * (n / m)) := by
        rw [mul_add, hmb, ← mul_assoc, mul_comm m k, mul_assoc, hmul]
        exact hmod_div
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    rw [← hy_eq, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk, rfl⟩
    push_cast
    rw [mul_add, ← Nat.cast_mul, hmb, ZMod.natCast_zmod_val,
      ← mul_assoc, mul_comm (m : Qn n), mul_assoc, ← Nat.cast_mul, hmul,
      ZMod.natCast_self, mul_zero, add_zero]

/-- The canonical `ℤ`-linear map `Φ : ℤ^n → ℤ × (U_ℤ(n) ⧸ W_n)` sending
`e_0 ↦ (2, 0)` and `e_a ↦ (1, [a/n] + W_n)` for `1 ≤ a < n`. -/
private def phiMap (n : ℕ) [NeZero n] : (Fin n → ℤ) →ₗ[ℤ] ℤ × (UZ n ⧸ oddQuotSubmodule n) where
  toFun δ :=
    (2 * δ 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0), δ i,
     ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0),
       δ i • Submodule.Quotient.mk (uzClass n (i.val : Qn n)))
  map_add' a b := by
    ext
    · simp only [Prod.fst_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    · simp only [Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma phiMap_single_zero (n : ℕ) [NeZero n] :
    phiMap n (Pi.single 0 (1 : ℤ)) = (2, 0) := by
  ext
  · simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0),
        (Pi.single (0 : Fin n) (1 : ℤ)) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ 0 := fun h => (Finset.mem_filter.mp hi).2 (by simp [h])
      exact Pi.single_eq_of_ne hne 1
    rw [hsum]; ring
  · simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ 0 := fun h => (Finset.mem_filter.mp hi).2 (by simp [h])
    rw [Pi.single_eq_of_ne hne 1, zero_smul]

private lemma phiMap_single_ne_zero (n : ℕ) [NeZero n] {i : Fin n} (hi : i.val ≠ 0) :
    phiMap n (Pi.single i (1 : ℤ)) = (1, Submodule.Quotient.mk (uzClass n (i.val : Qn n))) := by
  have hi0 : i ≠ 0 := fun h => hi (by simp [h])
  have himem : i ∈ Finset.univ.filter (fun j : Fin n => j.val ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  ext
  · simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hi0.symm, mul_zero,
      zero_add]
    rw [Finset.sum_eq_single i]
    · exact Pi.single_eq_same i 1
    · intro j _ hji; exact Pi.single_eq_of_ne hji 1
    · intro hnot; exact (hnot himem).elim
  · simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hji; rw [Pi.single_eq_of_ne hji 1, zero_smul]
    · intro hnot; exact (hnot himem).elim

private lemma uzClass_mem_oddQuot_zero (n : ℕ) [NeZero n] :
    uzClass n 0 ∈ oddQuotSubmodule n := by
  unfold oddQuotSubmodule
  split_ifs
  · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
  · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))

private lemma uzClass_mem_oddQuot_half (n : ℕ) [NeZero n] (heven : n % 2 = 0) :
    uzClass n ((n / 2 : ℕ) : Qn n) ∈ oddQuotSubmodule n := by
  unfold oddQuotSubmodule
  simp only [heven, ↓reduceIte]
  exact Submodule.mem_sup_left (Submodule.subset_span (by simp))

private lemma uzClass_add_neg_mem_oddQuot (n : ℕ) [NeZero n] (x : Qn n) :
    uzClass n x + uzClass n (-x) ∈ oddQuotSubmodule n := by
  have hmem : uzClass n x + uzClass n (-x) ∈ LinearMap.range (LinearMap.id + uzInvolution n) := by
    refine ⟨uzClass n x, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.id_apply, uzInvolution, uzClass, Submodule.mapQ_apply,
      negMapFree, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  unfold oddQuotSubmodule
  split_ifs
  · exact Submodule.mem_sup_right hmem
  · exact Submodule.mem_sup_right hmem

private lemma uzClass_distRel_eq (n : ℕ) [NeZero n] (m : ℕ) (hm : m ∣ n)
    (x : Qn n) (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uzClass n y = uzClass n x := by
  have hmem : distRel n m x ∈ distSubmodule n :=
    Submodule.subset_span ⟨m, hm, x, hx, rfl⟩
  have hq : Submodule.mkQ (distSubmodule n) (distRel n m x) = 0 :=
    (Submodule.Quotient.mk_eq_zero (distSubmodule n)).mpr hmem
  rw [distRel, map_sub, map_sum] at hq
  exact sub_eq_zero.mp hq

/-- `R_n ≤ ker(phiMap n)` for every `n ≥ 3`. -/
private lemma relationLattice_le_ker_phiMap (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    relationLattice n hn ≤ LinearMap.ker (phiMap n) := by
  rw [relationLattice, Submodule.span_le]
  rintro v (⟨a, ha1, ha2, rfl⟩ | ⟨m, b, hm, hm2, hb1, hb2, rfl⟩)
  · -- Reflection vector `-e_0 + e_a + e_{n - a}`
    rw [SetLike.mem_coe, LinearMap.mem_ker, reflVec, map_add, map_add, map_neg]
    have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    rw [h0, phiMap_single_zero, phiMap_single_ne_zero n (by show a ≠ 0; omega),
      phiMap_single_ne_zero n (by show n - a ≠ 0; omega)]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero, neg_zero, zero_add]
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
      have hneg : ((n - a : ℕ) : Qn n) = -((a : ℕ) : Qn n) := by
        rw [Nat.cast_sub (by omega : a ≤ n), ZMod.natCast_self, zero_sub]
      rw [hneg]
      exact uzClass_add_neg_mem_oddQuot n (a : Qn n)
  · -- Gauss multiplication vector
    rw [SetLike.mem_coe, LinearMap.mem_ker, gaussVec, map_sub, map_add, map_sum]
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
    have hmb_lt : m * b < n := by
      have := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < m)
      omega
    have hmb_ne : m * b ≠ 0 := by positivity
    have hterm_eval : ∀ k ∈ Finset.attach (Finset.range m),
        phiMap n (Pi.single ⟨b + k.1 * (n / m), by
          have hk : k.1 < m := Finset.mem_range.mp k.2
          have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
          omega⟩ (1 : ℤ)) =
          (1, Submodule.Quotient.mk (uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n))) := by
      intro k _
      exact phiMap_single_ne_zero n (by show b + k.1 * (n / m) ≠ 0; omega)
    rw [Finset.sum_congr rfl hterm_eval, phiMap_single_ne_zero n hmb_ne]
    have hfib := zmod_mul_fiber_eq hm (by omega : 1 ≤ m)
      (x := ((m * b : ℕ) : Qn n)) ⟨(b : Qn n), by push_cast; rfl⟩
    have hval_mb : (((m * b : ℕ) : Qn n)).val / m = b := by
      rw [ZMod.val_natCast_of_lt hmb_lt, Nat.mul_div_right b (by omega)]
    have hdist : ∑ k ∈ Finset.attach (Finset.range m),
        uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n) = uzClass n ((m * b : ℕ) : Qn n) := by
      rw [Finset.sum_attach (Finset.range m) (fun k => uzClass n ((b + k * (n / m) : ℕ) : Qn n))]
      have himg : ∑ k ∈ Finset.range m, uzClass n ((b + k * (n / m) : ℕ) : Qn n) =
          ∑ y ∈ (Finset.range m).image (fun k => ((b + k * (n / m) : ℕ) : Qn n)), uzClass n y := by
        symm
        refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq => ?_
        have h3 := hfib.2.2
        rw [hval_mb] at h3
        exact h3 hk₁ hk₂ heq
      have hfib_eq := hfib.2.1
      rw [hval_mb] at hfib_eq
      rw [himg, ← hfib_eq]
      exact uzClass_distRel_eq n m hm ((m * b : ℕ) : Qn n) ⟨(b : Qn n), by push_cast; rfl⟩
    split_ifs with hodd
    · have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [map_smul, h0, phiMap_single_zero]
      ext
      · rw [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
        simp only [Finset.sum_const, Finset.card_attach, Finset.card_range, smul_eq_mul,
          nsmul_eq_mul, mul_one, Prod.fst_zero]
        omega
      · rw [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
        simp only [smul_zero, zero_add, Prod.snd_zero]
        have hsumQ : (∑ k ∈ (Finset.range m).attach,
            (Submodule.Quotient.mk (uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n)) :
              UZ n ⧸ oddQuotSubmodule n)) =
            Submodule.Quotient.mk (∑ k ∈ (Finset.range m).attach,
              uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n)) :=
          (map_sum (Submodule.mkQ (oddQuotSubmodule n)) _ _).symm
        rw [hsumQ, hdist, sub_self]
    · have heven_m : m % 2 = 0 := by omega
      have heven_n : n % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero heven_m) hm)
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [map_sub, map_smul, h0, phiMap_single_zero,
        phiMap_single_ne_zero n (by show n / 2 ≠ 0; omega)]
      ext
      · rw [Prod.fst_sub, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.fst_sum]
        simp only [Finset.sum_const, Finset.card_attach, Finset.card_range, smul_eq_mul,
          nsmul_eq_mul, mul_one, Prod.fst_zero]
        omega
      · rw [Prod.snd_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_sum]
        simp only [smul_zero, zero_sub, Prod.snd_zero]
        have hhalf0 : (Submodule.Quotient.mk (uzClass n ((n / 2 : ℕ) : Qn n)) :
            UZ n ⧸ oddQuotSubmodule n) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (uzClass_mem_oddQuot_half n heven_n)
        rw [hhalf0, neg_zero, zero_add]
        have hsumQ : (∑ k ∈ (Finset.range m).attach,
            (Submodule.Quotient.mk (uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n)) :
              UZ n ⧸ oddQuotSubmodule n)) =
            Submodule.Quotient.mk (∑ k ∈ (Finset.range m).attach,
              uzClass n ((b + k.1 * (n / m) : ℕ) : Qn n)) :=
          (map_sum (Submodule.mkQ (oddQuotSubmodule n)) _ _).symm
        rw [hsumQ, hdist, sub_self]

/-- Clean version of `pair_sum_zero_of_refl` with the explicit even-midpoint hypothesis `e (n/2) = h`
(which holds in BOTH `psiEven` and `invQ`, and vacuously when `n` is odd!). -/
private lemma pair_sum_zero_of_refl' {M : Type*} [AddCommGroup M]
    (n : ℕ) (hn : 3 ≤ n) (h : M) (e : Fin n → M)
    (hrefl : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2),
      e ⟨a, by omega⟩ + e ⟨n - a, by omega⟩ = (2 : ℤ) • h)
    (hhalf : n % 2 = 0 → e ⟨n / 2, by omega⟩ = h)
    (m : ℕ) (hm : m ∣ n) (hm1 : 1 ≤ m) :
    ∑ k ∈ (Finset.Ico 1 m).attach,
      (e ⟨k.1 * (n / m), by
        have hk : k.1 < m := (Finset.mem_Ico.mp k.2).2
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
        have hnm_pos : 0 < n / m := by
          by_contra h0; push Not at h0; have : n / m = 0 := Nat.eq_zero_of_le_zero h0
          rw [this, mul_zero] at hmul; omega
        have := Nat.mul_lt_mul_of_pos_right hk hnm_pos; omega⟩ - h) = 0 := by
  have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
  have hnm_pos : 0 < n / m := by
    by_contra h0; push Not at h0
    have : n / m = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, mul_zero] at hmul; omega
  let f : ℕ → M := fun k =>
    if hk : 1 ≤ k ∧ k < m then
      e ⟨k * (n / m), by
        have := Nat.mul_lt_mul_of_pos_right hk.2 hnm_pos; omega⟩ - h
    else 0
  have hsum_eq : ∑ k ∈ (Finset.Ico 1 m).attach,
      (e ⟨k.1 * (n / m), by
        have hk : k.1 < m := (Finset.mem_Ico.mp k.2).2
        have := Nat.mul_lt_mul_of_pos_right hk hnm_pos; omega⟩ - h) =
      ∑ k ∈ Finset.Ico 1 m, f k := by
    rw [← Finset.sum_attach (Finset.Ico 1 m) f]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk' := Finset.mem_Ico.mp k.2
    simp only [f, hk', and_self, ↓reduceDIte]
  rw [hsum_eq]
  have hpair : ∀ k, 1 ≤ k → k < m → f k + f (m - k) = 0 := by
    intro k hk1 hkm
    have hmk1 : 1 ≤ m - k := by omega
    have hmk2 : m - k < m := by omega
    simp only [f, hk1, hkm, hmk1, hmk2, and_self, ↓reduceDIte]
    have hsub : (m - k) * (n / m) = n - k * (n / m) := by rw [Nat.sub_mul, hmul]
    have hka_pos : 1 ≤ k * (n / m) := Nat.mul_pos (by omega) hnm_pos
    have hka_lt : k * (n / m) < n := by
      have := Nat.mul_lt_mul_of_pos_right hkm hnm_pos; omega
    by_cases hle : k * (n / m) ≤ n / 2
    · have hr := hrefl (k * (n / m)) hka_pos hle
      have hidx : (⟨(m - k) * (n / m), by omega⟩ : Fin n) = ⟨n - k * (n / m), by omega⟩ :=
        Fin.ext hsub
      rw [hidx]
      have : e ⟨k * (n / m), by omega⟩ - h + (e ⟨n - k * (n / m), by omega⟩ - h) =
          (e ⟨k * (n / m), by omega⟩ + e ⟨n - k * (n / m), by omega⟩) - (2 : ℤ) • h := by
        rw [two_zsmul]; abel
      rw [this, hr, sub_self]
    · have hle' : (m - k) * (n / m) ≤ n / 2 := by omega
      have hka'_pos : 1 ≤ (m - k) * (n / m) := Nat.mul_pos (by omega) hnm_pos
      have hr := hrefl ((m - k) * (n / m)) hka'_pos hle'
      have hsub' : k * (n / m) = n - (m - k) * (n / m) := by omega
      have hidx : (⟨k * (n / m), by omega⟩ : Fin n) = ⟨n - (m - k) * (n / m), by omega⟩ :=
        Fin.ext hsub'
      rw [hidx]
      have : e ⟨n - (m - k) * (n / m), by omega⟩ - h + (e ⟨(m - k) * (n / m), by omega⟩ - h) =
          (e ⟨(m - k) * (n / m), by omega⟩ + e ⟨n - (m - k) * (n / m), by omega⟩) - (2 : ℤ) • h := by
        rw [two_zsmul]; abel
      rw [this, hr, sub_self]
  -- Split `Ico 1 m` into lower half `Ico 1 ((m+1)/2)`, optional midpoint `m/2`, and upper half
  have hsplit : ∑ k ∈ Finset.Ico 1 m, f k =
      (∑ k ∈ Finset.Ico 1 ((m + 1) / 2), (f k + f (m - k))) +
      (if m % 2 = 0 then f (m / 2) else 0) := by
    by_cases heven : m % 2 = 0
    · simp only [heven, ↓reduceIte]
      have h1 : (m + 1) / 2 = m / 2 := by omega
      rw [h1]
      have hle1 : 1 ≤ m / 2 := by omega
      have hle2 : m / 2 ≤ m := by omega
      have hle3 : m / 2 + 1 ≤ m := by omega
      rw [← Finset.sum_Ico_consecutive f hle1 hle2,
        ← Finset.sum_Ico_consecutive f (by omega : m / 2 ≤ m / 2 + 1) hle3,
        Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add]
      have hhi : ∑ k ∈ Finset.Ico (m / 2 + 1) m, f k =
          ∑ k ∈ Finset.Ico 1 (m / 2), f (m - k) := by
        refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
      rw [hhi, Finset.sum_add_distrib]
      abel
    · simp only [heven, ↓reduceIte, add_zero]
      have hle1 : 1 ≤ (m + 1) / 2 := by omega
      have hle2 : (m + 1) / 2 ≤ m := by omega
      rw [← Finset.sum_Ico_consecutive f hle1 hle2]
      have hhi : ∑ k ∈ Finset.Ico ((m + 1) / 2) m, f k =
          ∑ k ∈ Finset.Ico 1 ((m + 1) / 2), f (m - k) := by
        refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨m - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
      rw [hhi, Finset.sum_add_distrib]
  rw [hsplit]
  have hsum0 : ∑ k ∈ Finset.Ico 1 ((m + 1) / 2), (f k + f (m - k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    exact hpair k hk'.1 (by omega)
  rw [hsum0, zero_add]
  split_ifs with heven_m
  · have hm2 : 2 ≤ m := by omega
    have h2m : 2 * (m / 2) = m := by omega
    have hkn : (m / 2) * (n / m) = n / 2 := by
      have h2 : 2 * ((m / 2) * (n / m)) = n := by rw [← mul_assoc, h2m, hmul]
      omega
    have heven_n : n % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero heven_m) hm)
    have hcond : 1 ≤ m / 2 ∧ m / 2 < m := ⟨by omega, by omega⟩
    simp only [f, hcond, and_self, ↓reduceDIte]
    have hidx : (⟨(m / 2) * (n / m), by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ := Fin.ext hkn
    rw [hidx, hhalf heven_n, sub_self]
  · rfl

/-- Universal descent lemma: given any `ℤ`-module `M`, an element `h : M`, and `e : Fin n → M`
satisfying `e 0 = 2 • h`, reflection relations, even midpoint `e (n/2) = h`, and Gauss relations,
there exists a `ℤ`-linear map `ψ : ℤ × (U_ℤ(n) ⧸ W_n) →ₗ[ℤ] M` with
`ψ (phiMap n δ) = ∑ i, δ i • e i`. -/
private lemma exists_left_inverse_of_phiMap {M : Type*} [AddCommGroup M]
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (h : M) (e : Fin n → M)
    (he0 : e 0 = (2 : ℤ) • h)
    (hrefl : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2),
      e ⟨a, by omega⟩ + e ⟨n - a, by omega⟩ = (2 : ℤ) • h)
    (hhalf : n % 2 = 0 → e ⟨n / 2, by omega⟩ = h)
    (hgauss : ∀ (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m) (hb1 : 1 ≤ b) (hb2 : b < n / m),
      (∑ k ∈ Finset.attach (Finset.range m),
        (e ⟨b + k.1 * (n / m), by
          have hk : k.1 < m := Finset.mem_range.mp k.2
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
          have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
          omega⟩ - h)) -
      (e ⟨m * b, by
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
        have := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < m)
        omega⟩ - h) = 0) :
    ∃ ψ : ℤ × (UZ n ⧸ oddQuotSubmodule n) →ₗ[ℤ] M,
      ∀ δ : Fin n → ℤ, ψ (phiMap n δ) = ∑ i : Fin n, δ i • e i := by
  let g : Qn n → M := fun x =>
    if hx : x = 0 then 0 else e ⟨x.val, x.val_lt⟩ - h
  let fFree : (Qn n →₀ ℤ) →ₗ[ℤ] M := Finsupp.linearCombination ℤ g
  have hf_dist : distSubmodule n ≤ LinearMap.ker fFree := by
    rw [distSubmodule, Submodule.span_le]
    rintro _ ⟨m, hm, x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, distRel, map_sub, map_sum]
    simp only [fFree, Finsupp.linearCombination_single, one_smul]
    by_cases hm0 : m = 0
    · subst hm0; exact absurd (zero_dvd_iff.mp hm) (NeZero.ne n)
    have hm1 : 1 ≤ m := by omega
    by_cases hm_one : m = 1
    · subst hm_one
      have hfilt : Finset.univ.filter (fun y : Qn n => ((1 : ℕ) : Qn n) * y = x) = {x} := by
        ext y; simp
      rw [hfilt, Finset.sum_singleton, sub_self]
    have hm2 : 2 ≤ m := by omega
    have hfib := zmod_mul_fiber_eq hm hm1 hx
    rw [hfib.2.1, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => hfib.2.2 hk₁ hk₂ heq)]
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
    have hnm_pos : 0 < n / m := by
      by_contra h0; push Not at h0; have : n / m = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, mul_zero] at hmul; omega
    by_cases hx0 : x = 0
    · subst hx0
      simp only [ZMod.val_zero, Nat.zero_div, zero_add]
      have hg0 : g 0 = 0 := dif_pos rfl
      rw [hg0, sub_zero]
      have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), zero_mul, Nat.cast_zero, hg0, zero_add]
      rw [← Finset.sum_attach (Finset.Ico 1 m)]
      have hcongr : ∑ k ∈ (Finset.Ico 1 m).attach, g ((k.1 * (n / m) : ℕ) : Qn n) =
          ∑ k ∈ (Finset.Ico 1 m).attach,
            (e ⟨k.1 * (n / m), by
              have hk : k.1 < m := (Finset.mem_Ico.mp k.2).2
              have := Nat.mul_lt_mul_of_pos_right hk hnm_pos; omega⟩ - h) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := Finset.mem_Ico.mp k.2
        have hlt : k.1 * (n / m) < n := by
          have := Nat.mul_lt_mul_of_pos_right hk.2 hnm_pos; omega
        have hpos : 0 < k.1 * (n / m) := Nat.mul_pos (by omega) hnm_pos
        have hne : ((k.1 * (n / m) : ℕ) : Qn n) ≠ 0 := by
          intro hz
          have := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
          omega
        simp only [g, dif_neg hne]
        congr 2
        exact Fin.ext (ZMod.val_natCast_of_lt hlt)
      rw [hcongr]
      exact pair_sum_zero_of_refl' n hn h e hrefl hhalf m hm hm1
    · set b := x.val / m
      have hmb : m * b = x.val := Nat.mul_div_cancel' hfib.1
      have hmb_lt : m * b < n := by rw [hmb]; exact x.val_lt
      have hxval_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (by omega))
        rw [hb0, mul_zero] at hmb; omega
      have hb2 : b < n / m := by
        have h1 : m * b < m * (n / m) := by rw [hmb, hmul]; exact x.val_lt
        exact (Nat.mul_lt_mul_left (by omega)).mp h1
      rw [← Finset.sum_attach (Finset.range m)]
      have hcongr : ∑ k ∈ (Finset.range m).attach, g ((b + k.1 * (n / m) : ℕ) : Qn n) =
          ∑ k ∈ (Finset.range m).attach,
            (e ⟨b + k.1 * (n / m), by
              have hk : k.1 < m := Finset.mem_range.mp k.2
              have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
              omega⟩ - h) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.1 < m := Finset.mem_range.mp k.2
        have hlt : b + k.1 * (n / m) < n := by
          have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
          omega
        have hne : ((b + k.1 * (n / m) : ℕ) : Qn n) ≠ 0 := by
          intro hz
          have := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
          omega
        simp only [g, hne, ↓reduceDIte]
        congr 2
        exact Fin.ext (ZMod.val_natCast_of_lt hlt)
      rw [hcongr]
      have hgx : g x = e ⟨m * b, hmb_lt⟩ - h := by
        simp only [g, hx0, ↓reduceDIte]
        congr 2
        exact Fin.ext hmb.symm
      rw [hgx]
      exact hgauss m b hm hm2 hb1 hb2
  let fUZ : UZ n →ₗ[ℤ] M := Submodule.liftQ (distSubmodule n) fFree hf_dist
  have hfUZ_class : ∀ x : Qn n, fUZ (uzClass n x) = g x := by
    intro x
    simp [fUZ, uzClass, fFree]
  have hf_W : oddQuotSubmodule n ≤ LinearMap.ker fUZ := by
    have h0 : uzClass n 0 ∈ LinearMap.ker fUZ := by
      rw [LinearMap.mem_ker, hfUZ_class]; exact dif_pos rfl
    have hrange : LinearMap.range (LinearMap.id + uzInvolution n) ≤ LinearMap.ker fUZ := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      induction u using Submodule.Quotient.induction_on with
      | _ v =>
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v₁ v₂ h₁ h₂ =>
          rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂, add_zero]
        | single x c =>
          have hmk : (Submodule.Quotient.mk (Finsupp.single x c) : UZ n) = c • uzClass n x := by
            rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by simp,
              Submodule.Quotient.mk_smul]; rfl
          rw [hmk, map_smul, map_smul]
          suffices h1 : fUZ ((LinearMap.id + uzInvolution n : UZ n →ₗ[ℤ] UZ n) (uzClass n x)) = 0 by
            rw [h1, smul_zero]
          have hinv : uzInvolution n (uzClass n x) = uzClass n (-x) := by
            simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
              Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rw [LinearMap.add_apply, LinearMap.id_apply, hinv, map_add, hfUZ_class, hfUZ_class]
          by_cases hx0 : x = 0
          · subst hx0; simp [g]
          have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
          simp only [g, dif_neg hx0, dif_neg hnx0]
          have hneg_val : (-x).val = n - x.val := by
            have hxpos0 : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
            have hnxpos0 : 0 < (-x).val := Nat.pos_of_ne_zero (fun h0 => hnx0 ((ZMod.val_eq_zero (-x)).mp h0))
            have hsum0 : ((x.val + (-x).val : ℕ) : Qn n) = 0 := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
            have hdvd : n ∣ x.val + (-x).val := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
            rcases hdvd with ⟨q, hq⟩
            have hlt2 : x.val + (-x).val < 2 * n := by have := x.val_lt; have := (-x).val_lt; omega
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq
            omega
          have hxpos : 1 ≤ x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
          have hnx_lt : (-x).val < n := (-x).val_lt
          have hx_lt : x.val < n := x.val_lt
          by_cases hle : x.val ≤ n / 2
          · have hr := hrefl x.val hxpos hle
            have hidx : (⟨(-x).val, hnx_lt⟩ : Fin n) = ⟨n - x.val, by omega⟩ :=
              Fin.ext hneg_val
            rw [hidx]
            have : e ⟨x.val, hx_lt⟩ - h + (e ⟨n - x.val, by omega⟩ - h) =
                (e ⟨x.val, hx_lt⟩ + e ⟨n - x.val, by omega⟩) - (2 : ℤ) • h := by
              rw [two_zsmul]; abel
            rw [this, hr, sub_self]
          · have hle' : (-x).val ≤ n / 2 := by omega
            have hnpos : 1 ≤ (-x).val := by omega
            have hr := hrefl (-x).val hnpos hle'
            have hsub_eq : x.val = n - (-x).val := by omega
            have hidx : (⟨x.val, hx_lt⟩ : Fin n) = ⟨n - (-x).val, by omega⟩ :=
              Fin.ext hsub_eq
            rw [hidx]
            have : e ⟨n - (-x).val, by omega⟩ - h + (e ⟨(-x).val, (-x).val_lt⟩ - h) =
                (e ⟨(-x).val, (-x).val_lt⟩ + e ⟨n - (-x).val, by omega⟩) - (2 : ℤ) • h := by
              rw [two_zsmul]; abel
            rw [this, hr, sub_self]
    unfold oddQuotSubmodule
    split_ifs with heven
    · refine sup_le (Submodule.span_le.mpr ?_) hrange
      rintro u (rfl | rfl)
      · exact h0
      · rw [SetLike.mem_coe, LinearMap.mem_ker, hfUZ_class]
        have hne : ((n / 2 : ℕ) : Qn n) ≠ 0 := by
          intro hz
          have := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
          omega
        simp only [g, dif_neg hne]
        have hidx : (⟨(((n / 2 : ℕ) : Qn n)).val, ZMod.val_lt _⟩ : Fin n) = ⟨n / 2, by omega⟩ :=
          Fin.ext (ZMod.val_natCast_of_lt (by omega))
        rw [hidx, hhalf heven, sub_self]
    · refine sup_le (Submodule.span_le.mpr ?_) hrange
      rintro u rfl; exact h0
  let fQuot : (UZ n ⧸ oddQuotSubmodule n) →ₗ[ℤ] M :=
    Submodule.liftQ (oddQuotSubmodule n) fUZ hf_W
  let ψ : ℤ × (UZ n ⧸ oddQuotSubmodule n) →ₗ[ℤ] M :=
    { toFun := fun p => p.1 • h + fQuot p.2
      map_add' := fun p q => by simp [add_smul, map_add]; abel
      map_smul' := fun c p => by simp [smul_add, mul_smul, map_smul] }
  refine ⟨ψ, fun δ => ?_⟩
  have hdecomp : δ = ∑ i : Fin n, δ i • Pi.single i (1 : ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [phiMap_single_zero]
    simp [ψ, he0]
  · rw [phiMap_single_ne_zero n hi]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, one_smul, fQuot, Submodule.liftQ_apply,
      hfUZ_class]
    have hne : ((i.val : ℕ) : Qn n) ≠ 0 := by
      intro hz
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_zero] at this
      exact hi this
    simp only [g, dif_neg hne]
    have hidx : (⟨((i.val : ℕ) : Qn n).val, ZMod.val_lt _⟩ : Fin n) = i :=
      Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    rw [hidx, add_sub_cancel]

/-- Exact kernel identification: `LinearMap.ker (phiMap n) = relationLattice n hn` for every `n ≥ 3`. -/
private lemma ker_phiMap_eq_relationLattice (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    LinearMap.ker (phiMap n) = relationLattice n hn := by
  apply le_antisymm _ (relationLattice_le_ker_phiMap n hn)
  by_cases heven : n % 2 = 0
  · -- Even `n`: apply `exists_left_inverse_of_phiMap` directly to `M = (Fin n → ℤ) ⧸ R_n` with `h = [e_{n/2}]`
    let mk : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) ⧸ relationLattice n hn :=
      Submodule.mkQ (relationLattice n hn)
    let h : (Fin n → ℤ) ⧸ relationLattice n hn := mk (Pi.single ⟨n / 2, by omega⟩ 1)
    let e : Fin n → (Fin n → ℤ) ⧸ relationLattice n hn := fun i => mk (Pi.single i 1)
    have hR : ∀ v ∈ relationLattice n hn, mk v = 0 := fun v hv =>
      (Submodule.Quotient.mk_eq_zero _).mpr hv
    have he0 : e 0 = (2 : ℤ) • h := by
      have hr := hR (reflVec n hn (n / 2) (by omega) (le_refl _))
        (Submodule.subset_span (Or.inl ⟨n / 2, by omega, le_refl _, rfl⟩))
      simp only [reflVec, map_add, map_neg] at hr
      have hsub : n - n / 2 = n / 2 := by omega
      have hidx : (⟨n - n / 2, by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ := Fin.ext hsub
      rw [hidx] at hr
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [h0] at hr
      rw [two_zsmul]
      change mk (Pi.single 0 1) = mk (Pi.single ⟨n / 2, by omega⟩ 1) + mk (Pi.single ⟨n / 2, by omega⟩ 1)
      have := eq_of_sub_eq_zero (show mk (Pi.single ⟨n / 2, by omega⟩ 1) +
        mk (Pi.single ⟨n / 2, by omega⟩ 1) - mk (Pi.single 0 1) = 0 by
          rw [← hr]; abel)
      exact this.symm
    have hrefl : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2),
        e ⟨a, by omega⟩ + e ⟨n - a, by omega⟩ = (2 : ℤ) • h := by
      intro a ha1 ha2
      have hr := hR (reflVec n hn a ha1 ha2)
        (Submodule.subset_span (Or.inl ⟨a, ha1, ha2, rfl⟩))
      simp only [reflVec, map_add, map_neg] at hr
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [h0] at hr
      rw [← he0]
      exact eq_of_sub_eq_zero (by rw [← hr]; abel)
    have hgauss : ∀ (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m) (hb1 : 1 ≤ b) (hb2 : b < n / m),
        (∑ k ∈ Finset.attach (Finset.range m),
          (e ⟨b + k.1 * (n / m), by
            have hk : k.1 < m := Finset.mem_range.mp k.2
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
            have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
            omega⟩ - h)) -
        (e ⟨m * b, by
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
          have := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < m)
          omega⟩ - h) = 0 := by
      intro m b hm hm2 hb1 hb2
      have hg := hR (gaussVec n hn m b hm hm2 hb1 hb2)
        (Submodule.subset_span (Or.inr ⟨m, b, hm, hm2, hb1, hb2, rfl⟩))
      simp only [gaussVec, map_sub, map_add, map_sum] at hg
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℤ]
      split_ifs at hg with hodd
      · have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
        rw [map_smul, h0] at hg
        have he0' : mk (Pi.single 0 1) = (2 : ℤ) • h := he0
        rw [he0', smul_smul] at hg
        have hcoeff : -((m - 1 : ℤ) / 2) * 2 = -(m - 1 : ℤ) := by omega
        rw [hcoeff] at hg
        have hsub_smul : (-(m - 1 : ℤ)) • h = -((m : ℤ) • h) + h := by
          rw [neg_smul, sub_smul, one_smul]; abel
        rw [hsub_smul] at hg
        rw [← hg]
        abel
      · have heven_m : m % 2 = 0 := by omega
        have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
        rw [map_sub, map_smul, h0] at hg
        have he0' : mk (Pi.single 0 1) = (2 : ℤ) • h := he0
        have hh' : mk (Pi.single ⟨n / 2, by omega⟩ 1) = h := rfl
        rw [he0', hh', smul_smul] at hg
        have hcoeff : -((m - 2 : ℤ) / 2) * 2 = -(m - 2 : ℤ) := by omega
        rw [hcoeff] at hg
        have hcomb : (-(m - 2 : ℤ)) • h - h = -((m : ℤ) • h) + h := by
          rw [neg_smul, sub_smul]; have : (2 : ℤ) • h = h + h := two_zsmul h; rw [this]; abel
        rw [hcomb] at hg
        rw [← hg]
        abel
    rcases exists_left_inverse_of_phiMap n hn h e he0 hrefl (fun _ => rfl) hgauss with ⟨ψ, hψ⟩
    intro δ hδ
    rw [LinearMap.mem_ker] at hδ
    have h0 : ∑ i : Fin n, δ i • e i = 0 := by rw [← hψ δ, hδ, map_zero]
    have hmk : mk δ = 0 := by
      have hdecomp : δ = ∑ i : Fin n, δ i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      simp_rw [map_smul]
      exact h0
    exact (Submodule.Quotient.mk_eq_zero _).mp hmk
  · -- Odd `n`: embed `ℤ^n ↪ ℤ^n` via `e_0 ↦ 2 e_0`, `e_a ↦ e_a` (`a ≠ 0`), then apply `exists_left_inverse_of_phiMap`!
    let embedOdd : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun δ i => if i = 0 then 2 * δ 0 else δ i
        map_add' := fun a b => by ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
        map_smul' := fun c a => by ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm] }
    have hembed_inj : Function.Injective embedOdd := by
      intro a b hab
      ext i
      have hi := congrFun hab i
      by_cases h0 : i = 0
      · subst h0; simp only [embedOdd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] at hi; omega
      · simpa [embedOdd, h0] using hi
    let Rtilde : Submodule ℤ (Fin n → ℤ) := (relationLattice n hn).map embedOdd
    let mk : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) ⧸ Rtilde := Submodule.mkQ Rtilde
    let h : (Fin n → ℤ) ⧸ Rtilde := mk (Pi.single 0 1)
    let e : Fin n → (Fin n → ℤ) ⧸ Rtilde := fun i => mk (embedOdd (Pi.single i 1))
    have hR : ∀ v ∈ relationLattice n hn, mk (embedOdd v) = 0 := fun v hv =>
      (Submodule.Quotient.mk_eq_zero Rtilde).mpr ⟨v, hv, rfl⟩
    have he0 : e 0 = (2 : ℤ) • h := by
      have : embedOdd (Pi.single 0 (1 : ℤ)) = (2 : ℤ) • Pi.single 0 (1 : ℤ) := by
        ext i; by_cases h0 : i = 0 <;> simp [embedOdd, h0]
      simp only [e, h, this, map_smul]
    have hrefl : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2),
        e ⟨a, by omega⟩ + e ⟨n - a, by omega⟩ = (2 : ℤ) • h := by
      intro a ha1 ha2
      have hr := hR (reflVec n hn a ha1 ha2)
        (Submodule.subset_span (Or.inl ⟨a, ha1, ha2, rfl⟩))
      simp only [reflVec, map_add, map_neg] at hr
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [h0] at hr
      rw [← he0]
      exact eq_of_sub_eq_zero (by rw [← hr]; abel)
    have hgauss : ∀ (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m) (hb1 : 1 ≤ b) (hb2 : b < n / m),
        (∑ k ∈ Finset.attach (Finset.range m),
          (e ⟨b + k.1 * (n / m), by
            have hk : k.1 < m := Finset.mem_range.mp k.2
            have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
            have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
            omega⟩ - h)) -
        (e ⟨m * b, by
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
          have := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < m)
          omega⟩ - h) = 0 := by
      intro m b hm hm2 hb1 hb2
      have hodd : m % 2 = 1 := by
        by_contra hne
        have hm2' : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
        exact heven (Nat.mod_eq_zero_of_dvd (dvd_trans hm2' hm))
      have hg := hR (gaussVec n hn m b hm hm2 hb1 hb2)
        (Submodule.subset_span (Or.inr ⟨m, b, hm, hm2, hb1, hb2, rfl⟩))
      simp only [gaussVec, hodd, ↓reduceIte, map_sub, map_add, map_sum, map_smul] at hg
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [h0] at hg
      have he0' : mk (embedOdd (Pi.single 0 1)) = (2 : ℤ) • h := he0
      rw [he0', smul_smul] at hg
      have hcoeff : -((m - 1 : ℤ) / 2) * 2 = -(m - 1 : ℤ) := by omega
      rw [hcoeff] at hg
      have hsub_smul : (-(m - 1 : ℤ)) • h = -((m : ℤ) • h) + h := by
        rw [neg_smul, sub_smul, one_smul]; abel
      rw [hsub_smul] at hg
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℤ, ← hg]
      abel
    rcases exists_left_inverse_of_phiMap n hn h e he0 hrefl (fun h => absurd h heven) hgauss with ⟨ψ, hψ⟩
    intro δ hδ
    rw [LinearMap.mem_ker] at hδ
    have h0 : ∑ i : Fin n, δ i • e i = 0 := by rw [← hψ δ, hδ, map_zero]
    have hmk : mk (embedOdd δ) = 0 := by
      have hdecomp : δ = ∑ i : Fin n, δ i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum, map_sum]
      simp_rw [map_smul]
      exact h0
    rcases (Submodule.Quotient.mk_eq_zero Rtilde).mp hmk with ⟨δ', hδ'mem, hδ'eq⟩
    rw [← hembed_inj hδ'eq]
    exact hδ'mem

theorem thm_1_2_1_square_root_saturation_proved
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (htf : Module.IsTorsionFree ℤ (UZ n)) :
    (∀ δ ∈ latticeSat (relationLattice n hn), (2 : ℤ) • δ ∈ relationLattice n hn) ∧
    Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn))) =
      1 + Module.finrank ℚ (UQMinus n) := by
  have hker := ker_phiMap_eq_relationLattice n hn
  have hsat2 : ∀ δ ∈ latticeSat (relationLattice n hn), (2 : ℤ) • δ ∈ relationLattice n hn := by
    rintro δ ⟨q, hq, hqδ⟩
    rw [← hker, LinearMap.mem_ker] at hqδ ⊢
    rw [map_smul] at hqδ ⊢
    have hfst : (q : ℤ) * (phiMap n δ).1 = 0 := congrArg Prod.fst hqδ
    have hfst0 : (phiMap n δ).1 = 0 :=
      (mul_eq_zero.mp hfst).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq))
    have hsnd : (q : ℤ) • (phiMap n δ).2 = 0 := congrArg Prod.snd hqδ
    rcases Submodule.Quotient.mk_surjective _ (phiMap n δ).2 with ⟨u, hu⟩
    rw [← hu, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsnd
    -- Apply `(id - ι)` to `q • u ∈ W_n`: annihilates `W_n`!
    let diffInv : UZ n →ₗ[ℤ] UZ n := LinearMap.id - uzInvolution n
    have hkill_W : ∀ w ∈ oddQuotSubmodule n, diffInv w = 0 := by
      have hinv_class : ∀ x : Qn n, uzInvolution n (uzClass n x) = uzClass n (-x) := fun x => by
        simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hinv_inv : ∀ z : UZ n, uzInvolution n (uzInvolution n z) = z := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | _ v =>
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add v₁ v₂ h₁ h₂ =>
            rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂]
          | single x c =>
            have hmk : (Submodule.Quotient.mk (Finsupp.single x c) : UZ n) = c • uzClass n x := by
              rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by simp,
                Submodule.Quotient.mk_smul]; rfl
            rw [hmk, map_smul, map_smul, hinv_class, hinv_class, neg_neg]
      have hkill_0 : diffInv (uzClass n 0) = 0 := by
        simp only [diffInv, LinearMap.sub_apply, LinearMap.id_apply, hinv_class, neg_zero, sub_self]
      have hkill_rng : ∀ z ∈ LinearMap.range (LinearMap.id + uzInvolution n), diffInv z = 0 := by
        rintro _ ⟨z, rfl⟩
        simp only [diffInv, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_add, hinv_inv]
        abel
      intro w hw
      unfold oddQuotSubmodule at hw
      split_ifs at hw with heven
      · rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        rw [map_add, hkill_rng w₂ hw₂, add_zero]
        refine Submodule.span_induction ?_ (map_zero _)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hw₁
        rintro _ (rfl | rfl)
        · exact hkill_0
        · simp only [diffInv, LinearMap.sub_apply, LinearMap.id_apply, hinv_class]
          have hneghalf : -((n / 2 : ℕ) : Qn n) = ((n / 2 : ℕ) : Qn n) := by
            apply eq_of_sub_eq_zero
            rw [neg_sub_left, ← two_mul, ← Nat.cast_two, ← Nat.cast_mul,
              show 2 * (n / 2) = n by omega, ZMod.natCast_self, neg_zero]
          rw [hneghalf, sub_self]
      · rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        rw [map_add, hkill_rng w₂ hw₂, add_zero]
        refine Submodule.span_induction ?_ (map_zero _)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hw₁
        rintro _ rfl; exact hkill_0
    have hq_kill : (q : ℤ) • diffInv u = 0 := by
      rw [← map_smul]; exact hkill_W _ hsnd
    have hu_eq : uzInvolution n u = u := by
      have h0 : diffInv u = 0 :=
        (smul_eq_zero.mp hq_kill).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hq))
      simp only [diffInv, LinearMap.sub_apply, LinearMap.id_apply] at h0
      exact (sub_eq_zero.mp h0).symm
    have h2u_mem : (2 : ℤ) • u ∈ oddQuotSubmodule n := by
      have h2u : (2 : ℤ) • u = (LinearMap.id + uzInvolution n : UZ n →ₗ[ℤ] UZ n) u := by
        rw [LinearMap.add_apply, LinearMap.id_apply, hu_eq, two_zsmul]
      rw [h2u]
      unfold oddQuotSubmodule
      split_ifs
      · exact Submodule.mem_sup_right ⟨u, rfl⟩
      · exact Submodule.mem_sup_right ⟨u, rfl⟩
    ext
    · simp [hfst0]
    · simp only [Prod.smul_snd, Prod.snd_zero, ← hu, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact h2u_mem
  refine ⟨hsat2, ?_⟩
  -- Construct explicit `ℚ`-linear equivalence `ℚ ⊗_ℤ (ℤ^n / Sat(R_n)) ≃ₗ[ℚ] ℚ × UQMinus n`!
  let QSat := ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn))
  let mkS : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) ⧸ latticeSat (relationLattice n hn) :=
    Submodule.mkQ (latticeSat (relationLattice n hn))
  -- Forward `ℤ`-linear map `(Fin n → ℤ) → ℚ × UQMinus n`
  let fwdZ : (Fin n → ℤ) →ₗ[ℤ] ℚ × UQMinus n :=
    { toFun := fun δ =>
        (((phiMap n δ).1 : ℚ),
         ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0),
           (δ i : ℚ) • ⟨uqOddProj n (i.val : Qn n), uqOddProj_mem_UQMinus n (i.val : Qn n)⟩)
      map_add' := fun a b => by
        ext
        · simp [map_add]
        · simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext
        · change ((phiMap n (c • a)).1 : ℚ) = (c : ℚ) * ((phiMap n a).1 : ℚ)
          rw [map_smul, Prod.smul_fst, smul_eq_mul, Int.cast_mul]
        · simp [Finset.smul_sum, mul_smul, Int.cast_smul_eq_zsmul] }
  have hfwd_zero_of_R : ∀ δ ∈ relationLattice n hn, fwdZ δ = 0 := by
    intro δ hδ
    have hphi0 : phiMap n δ = 0 := relationLattice_le_ker_phiMap n hn hδ
    have h1 : (phiMap n δ).1 = 0 := congrArg Prod.fst hphi0
    have h2 : (phiMap n δ).2 = 0 := congrArg Prod.snd hphi0
    ext
    · simp [fwdZ, h1]
    · simp only [fwdZ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Submodule.coe_zero,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      have hmemW : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0),
          δ i • uzClass n (i.val : Qn n) ∈ oddQuotSubmodule n := by
        have h2' : Submodule.mkQ (oddQuotSubmodule n)
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0),
              δ i • uzClass n (i.val : Qn n)) = 0 := by
          rw [map_sum]
          simpa [phiMap, map_smul] using h2
        exact (Submodule.Quotient.mk_eq_zero _).mp h2'
      let oddP : UZ n →ₗ[ℤ] UQ n :=
        ((1 / 2 : ℚ) • (LinearMap.id - uqInvolution n)).restrictScalars ℤ |>.comp
          (TensorProduct.mk ℤ ℚ (UZ n) 1)
      have hoddP_class : ∀ x : Qn n, oddP (uzClass n x) = uqOddProj n x := fun x => by
        change (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] uzClass n x - uqInvolution n ((1 : ℚ) ⊗ₜ[ℤ] uzClass n x)) =
          uqOddProj n x
        simp only [uqOddProj, uqClass, uqInvolution, LinearMap.baseChange_tmul]
        congr 3
        simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hoddP_W : ∀ w ∈ oddQuotSubmodule n, oddP w = 0 := by
        have hinv_inv : ∀ z : UQ n, uqInvolution n (uqInvolution n z) = z := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul q u =>
            simp only [uqInvolution, LinearMap.baseChange_tmul]
            congr 1
            induction u using Submodule.Quotient.induction_on with
            | _ v =>
              induction v using Finsupp.induction_linear with
              | zero => simp
              | add v₁ v₂ h₁ h₂ =>
                rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂]
              | single x c =>
                have hmk : (Submodule.Quotient.mk (Finsupp.single x c) : UZ n) = c • uzClass n x := by
                  rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by simp,
                    Submodule.Quotient.mk_smul]; rfl
                rw [hmk, map_smul, map_smul]
                congr 1
                simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
                  Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, neg_neg]
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        intro w hw
        unfold oddQuotSubmodule at hw
        have hkill_rng : ∀ z ∈ LinearMap.range (LinearMap.id + uzInvolution n), oddP z = 0 := by
          rintro _ ⟨z, rfl⟩
          change (1 / 2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (z + uzInvolution n z) -
            uqInvolution n ((1 : ℚ) ⊗ₜ[ℤ] (z + uzInvolution n z))) = 0
          rw [TensorProduct.tmul_add, map_add]
          have h1 : uqInvolution n ((1 : ℚ) ⊗ₜ[ℤ] uzInvolution n z) = (1 : ℚ) ⊗ₜ[ℤ] z := by
            have := hinv_inv ((1 : ℚ) ⊗ₜ[ℤ] z)
            simpa [uqInvolution, LinearMap.baseChange_tmul] using this
          have h2 : uqInvolution n ((1 : ℚ) ⊗ₜ[ℤ] z) = (1 : ℚ) ⊗ₜ[ℤ] uzInvolution n z := rfl
          rw [h1, h2]
          have : (1 : ℚ) ⊗ₜ[ℤ] z + (1 : ℚ) ⊗ₜ[ℤ] uzInvolution n z -
              ((1 : ℚ) ⊗ₜ[ℤ] uzInvolution n z + (1 : ℚ) ⊗ₜ[ℤ] z) = 0 := by abel
          rw [this, smul_zero]
        split_ifs at hw with heven
        · rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          rw [map_add, hkill_rng w₂ hw₂, add_zero]
          refine Submodule.span_induction ?_ (map_zero _)
            (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hw₁
          rintro _ (rfl | rfl)
          · rw [hoddP_class, uqOddProj, neg_zero, sub_self, smul_zero]
          · rw [hoddP_class, uqOddProj]
            have hneghalf : -((n / 2 : ℕ) : Qn n) = ((n / 2 : ℕ) : Qn n) := by
              apply eq_of_sub_eq_zero
              rw [neg_sub_left, ← two_mul, ← Nat.cast_two, ← Nat.cast_mul,
                show 2 * (n / 2) = n by omega, ZMod.natCast_self, neg_zero]
            rw [hneghalf, sub_self, smul_zero]
        · rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          rw [map_add, hkill_rng w₂ hw₂, add_zero]
          refine Submodule.span_induction ?_ (map_zero _)
            (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
            (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hw₁
          rintro _ rfl
          rw [hoddP_class, uqOddProj, neg_zero, sub_self, smul_zero]
      have h0 := hoddP_W _ hmemW
      rw [map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hoddP_class, ← Int.cast_smul_eq_zsmul ℚ]
  have hfwd_Sat : latticeSat (relationLattice n hn) ≤ LinearMap.ker fwdZ := by
    intro δ hδ
    rw [LinearMap.mem_ker]
    have h2 : (2 : ℤ) • fwdZ δ = 0 := by
      rw [← map_smul]; exact hfwd_zero_of_R _ (hsat2 δ hδ)
    have h2' : (2 : ℚ) • fwdZ δ = 0 := by
      rwa [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat] at h2
    exact (smul_eq_zero.mp h2').resolve_left two_ne_zero
  let fwdQuotZ : ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn)) →ₗ[ℤ] ℚ × UQMinus n :=
    Submodule.liftQ (latticeSat (relationLattice n hn)) fwdZ hfwd_Sat
  let fwdBilin : ℚ →ₗ[ℚ] (((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn)) →ₗ[ℤ] ℚ × UQMinus n) :=
    { toFun := fun q => (LinearMap.lsmul ℚ (ℚ × UQMinus n) q).restrictScalars ℤ |>.comp fwdQuotZ
      map_add' := fun a b => by
        apply LinearMap.ext; intro x
        change (a + b) • fwdQuotZ x = a • fwdQuotZ x + b • fwdQuotZ x
        exact add_smul a b (fwdQuotZ x)
      map_smul' := fun c a => by
        apply LinearMap.ext; intro x
        change (c * a) • fwdQuotZ x = c • (a • fwdQuotZ x)
        exact mul_smul c a (fwdQuotZ x) }
  let fwdQ' : QSat →ₗ[ℚ] ℚ × UQMinus n :=
    TensorProduct.AlgebraTensorModule.lift fwdBilin
  let hQ : QSat := (1 / 2 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1)
  let eQ : Fin n → QSat := fun i => (1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single i 1)
  have hS_zero : ∀ v ∈ relationLattice n hn, (1 : ℚ) ⊗ₜ[ℤ] mkS v = (0 : QSat) := by
    intro v hv
    have hmv : mkS v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨1, Nat.one_pos, by simpa using hv⟩
    rw [hmv, TensorProduct.tmul_zero]
  have heQ0 : eQ 0 = (2 : ℤ) • hQ := by
    change (1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1) = (2 : ℤ) • ((1 / 2 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1))
    rw [two_zsmul, ← TensorProduct.add_tmul]
    congr 1
    norm_num
  have hreflQ : ∀ (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ n / 2),
      eQ ⟨a, by omega⟩ + eQ ⟨n - a, by omega⟩ = (2 : ℤ) • hQ := by
    intro a ha1 ha2
    have hr := hS_zero (reflVec n hn a ha1 ha2)
      (Submodule.subset_span (Or.inl ⟨a, ha1, ha2, rfl⟩))
    simp only [reflVec, map_add, map_neg, TensorProduct.tmul_add, TensorProduct.tmul_neg] at hr
    have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
    rw [h0] at hr
    rw [← heQ0]
    exact eq_of_sub_eq_zero (by rw [← hr]; abel)
  have hhalfQ : n % 2 = 0 → eQ ⟨n / 2, by omega⟩ = hQ := by
    intro heven
    have hr := hreflQ (n / 2) (by omega) (le_refl _)
    have hsub : n - n / 2 = n / 2 := by omega
    have hidx : (⟨n - n / 2, by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ := Fin.ext hsub
    rw [hidx, two_zsmul] at hr
    have h2 : (2 : ℚ) • (eQ ⟨n / 2, by omega⟩ - hQ) = 0 := by
      rw [smul_sub, two_smul, two_smul, sub_eq_zero]
      exact hr
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hgaussQ : ∀ (m b : ℕ) (hm : m ∣ n) (hm2 : 2 ≤ m) (hb1 : 1 ≤ b) (hb2 : b < n / m),
      (∑ k ∈ Finset.attach (Finset.range m),
        (eQ ⟨b + k.1 * (n / m), by
          have hk : k.1 < m := Finset.mem_range.mp k.2
          have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
          have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (n / m) hk
          omega⟩ - hQ)) -
      (eQ ⟨m * b, by
        have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
        have := Nat.mul_lt_mul_of_pos_left hb2 (by omega : 0 < m)
        omega⟩ - hQ) = 0 := by
    intro m b hm hm2 hb1 hb2
    have hg := hS_zero (gaussVec n hn m b hm hm2 hb1 hb2)
      (Submodule.subset_span (Or.inr ⟨m, b, hm, hm2, hb1, hb2, rfl⟩))
    simp only [gaussVec, map_sub, map_add, map_sum, TensorProduct.tmul_sub,
      TensorProduct.tmul_add, TensorProduct.tmul_sum] at hg
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℤ]
    split_ifs at hg with hodd
    · have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [map_smul, h0, TensorProduct.tmul_smul] at hg
      have he0' : ((1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1) : QSat) = (2 : ℤ) • hQ := heQ0
      rw [he0', smul_smul] at hg
      have hcoeff : -((m - 1 : ℤ) / 2) * 2 = -(m - 1 : ℤ) := by omega
      rw [hcoeff] at hg
      have hsub_smul : (-(m - 1 : ℤ)) • hQ = -((m : ℤ) • hQ) + hQ := by
        rw [neg_smul, sub_smul, one_smul]; abel
      rw [hsub_smul] at hg
      rw [← hg]
      abel
    · have heven_m : m % 2 = 0 := by omega
      have heven_n : n % 2 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero heven_m) hm)
      have h0 : (⟨0, by omega⟩ : Fin n) = 0 := rfl
      rw [map_sub, map_smul, h0, TensorProduct.tmul_sub, TensorProduct.tmul_smul] at hg
      have he0' : ((1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1) : QSat) = (2 : ℤ) • hQ := heQ0
      have hh' : ((1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single ⟨n / 2, by omega⟩ 1) : QSat) = hQ := hhalfQ heven_n
      rw [he0', hh', smul_smul] at hg
      have hcoeff : -((m - 2 : ℤ) / 2) * 2 = -(m - 2 : ℤ) := by omega
      rw [hcoeff] at hg
      have hcomb : (-(m - 2 : ℤ)) • hQ - hQ = -((m : ℤ) • hQ) + hQ := by
        rw [neg_smul, sub_smul]; have : (2 : ℤ) • hQ = hQ + hQ := two_zsmul hQ; rw [this]; abel
      rw [hcomb] at hg
      rw [← hg]
      abel
  rcases exists_left_inverse_of_phiMap n hn hQ eQ heQ0 hreflQ hhalfQ hgaussQ with ⟨ψZ, hψZ⟩
  let uzToQSatZ : UZ n →ₗ[ℤ] QSat :=
    { toFun := fun u => ψZ (0, Submodule.Quotient.mk u)
      map_add' := fun a b => by
        rw [Submodule.Quotient.mk_add]
        have hp : ((0 : ℤ), (Submodule.Quotient.mk a + Submodule.Quotient.mk b : UZ n ⧸ oddQuotSubmodule n)) =
            ((0 : ℤ), Submodule.Quotient.mk a) + ((0 : ℤ), Submodule.Quotient.mk b) :=
          Prod.ext (by simp) rfl
        rw [hp, map_add]
      map_smul' := fun c a => by
        rw [Submodule.Quotient.mk_smul]
        have hp : ((0 : ℤ), (c • Submodule.Quotient.mk a : UZ n ⧸ oddQuotSubmodule n)) =
            c • ((0 : ℤ), Submodule.Quotient.mk a) :=
          Prod.ext (by simp) rfl
        rw [hp, map_smul]; rfl }
  let uqToQSat : UQ n →ₗ[ℚ] QSat :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun q => (LinearMap.lsmul ℚ QSat q).restrictScalars ℤ |>.comp uzToQSatZ
        map_add' := fun a b => by ext x; simp [add_smul]
        map_smul' := fun c a => by ext x; simp [mul_smul] }
  let invQ : ℚ × UQMinus n →ₗ[ℚ] QSat :=
    { toFun := fun p => p.1 • hQ + uqToQSat p.2.1
      map_add' := fun p q => by simp [add_smul, map_add]; abel
      map_smul' := fun c p => by simp [smul_add, mul_smul, map_smul] }
  have hleft : ∀ x : QSat, invQ (fwdQ' x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul q u =>
      induction u using Submodule.Quotient.induction_on with
      | _ δ =>
        have hdecomp : δ = ∑ i : Fin n, δ i • Pi.single i (1 : ℤ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        change invQ (fwdQ' (q ⊗ₜ[ℤ] mkS δ)) = q ⊗ₜ[ℤ] mkS δ
        have h1 : invQ (fwdQ' (q ⊗ₜ[ℤ] mkS δ)) = q • invQ (fwdQ' ((1 : ℚ) ⊗ₜ[ℤ] mkS δ)) := by
          rw [← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h2 : q ⊗ₜ[ℤ] mkS δ = q • ((1 : ℚ) ⊗ₜ[ℤ] mkS δ) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, h2]; congr 1
        conv_lhs => rw [hdecomp]
        conv_rhs => rw [hdecomp]
        rw [map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, map_smul, map_smul]
        congr 1
        by_cases hi : i.val = 0
        · have hi0 : i = 0 := Fin.ext hi
          subst hi0
          have hfwd0 : fwdQ' ((1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1)) = (2, 0) := by
            change (1 : ℚ) • fwdZ (Pi.single 0 1) = (2, 0)
            rw [one_smul]
            ext
            · simp [fwdZ, phiMap_single_zero]
            · simp only [fwdZ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Submodule.coe_zero,
                AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hne : j ≠ 0 := fun h => (Finset.mem_filter.mp hj).2 (by simp [h])
              rw [Pi.single_eq_of_ne hne 1, Int.cast_zero, zero_smul]
          rw [hfwd0]
          simp only [invQ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, map_zero, add_zero]
          simpa [two_zsmul, two_smul] using heQ0.symm
        · have himem : i ∈ Finset.univ.filter (fun j : Fin n => j.val ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hfwd_i : fwdQ' ((1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single i 1)) =
              (1, ⟨uqOddProj n (i.val : Qn n), uqOddProj_mem_UQMinus n (i.val : Qn n)⟩) := by
            change (1 : ℚ) • fwdZ (Pi.single i 1) = _
            rw [one_smul]
            ext
            · simp [fwdZ, phiMap_single_ne_zero n hi]
            · simp only [fwdZ, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
                SetLike.val_smul]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; rw [Pi.single_eq_of_ne hji 1, Int.cast_zero, zero_smul]
              · intro hnot; exact (hnot himem).elim
          rw [hfwd_i]
          simp only [invQ, LinearMap.coe_mk, AddHom.coe_mk, one_smul]
          have hodd_eval : uqToQSat (uqOddProj n (i.val : Qn n)) = eQ i - hQ := by
            simp only [uqOddProj, map_smul, map_sub]
            have hcls : ∀ x : Qn n, uqToQSat (uqClass n x) = ψZ (0, Submodule.Quotient.mk (uzClass n x)) := by
              intro x; simp [uqToQSat, uqClass, uzToQSatZ]
            rw [hcls, hcls]
            have hneg_W : Submodule.Quotient.mk (uzClass n (-((i.val : ℕ) : Qn n))) =
                -(Submodule.Quotient.mk (uzClass n (i.val : Qn n)) : UZ n ⧸ oddQuotSubmodule n) := by
              apply eq_of_sub_eq_zero
              rw [sub_neg_eq_add, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero, add_comm]
              exact uzClass_add_neg_mem_oddQuot n (i.val : Qn n)
            rw [hneg_W]
            have hneg_pair : ((0 : ℤ), -(Submodule.Quotient.mk (uzClass n (i.val : Qn n)) :
                UZ n ⧸ oddQuotSubmodule n)) =
                -((0 : ℤ), Submodule.Quotient.mk (uzClass n (i.val : Qn n))) := by simp
            rw [hneg_pair, map_neg, sub_neg_eq_add, ← two_smul ℚ, smul_smul]
            norm_num
            have h1 := hψZ (Pi.single i 1)
            rw [phiMap_single_ne_zero n hi, Finset.sum_eq_single i] at h1
            · rw [Pi.single_eq_same, one_smul] at h1
              have hpair : ((1 : ℤ), Submodule.Quotient.mk (uzClass n (i.val : Qn n))) =
                  ((1 : ℤ), (0 : UZ n ⧸ oddQuotSubmodule n)) +
                  ((0 : ℤ), Submodule.Quotient.mk (uzClass n (i.val : Qn n))) :=
                Prod.ext (by simp) (by simp)
              rw [hpair, map_add] at h1
              have hψ10 : ψZ (1, 0) = hQ := by
                have h20 := hψZ (Pi.single 0 1)
                rw [phiMap_single_zero, Finset.sum_eq_single 0] at h20
                · rw [Pi.single_eq_same, one_smul] at h20
                  have h2pair : ((2 : ℤ), (0 : UZ n ⧸ oddQuotSubmodule n)) = (2 : ℤ) • ((1 : ℤ), 0) := by simp
                  rw [h2pair, map_smul, heQ0] at h20
                  have hsub0 : (2 : ℚ) • (ψZ (1, 0) - hQ) = 0 := by
                    rw [smul_sub, show (2 : ℚ) • ψZ (1, 0) = (2 : ℤ) • ψZ (1, 0) by
                      rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num,
                      show (2 : ℚ) • hQ = (2 : ℤ) • hQ by
                        rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num]
                    exact sub_eq_zero.mpr h20
                  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left two_ne_zero)
                · intro j _ hj0; rw [Pi.single_eq_of_ne hj0 1, zero_smul]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
              rw [hψ10] at h1
              exact eq_sub_of_add_eq' h1
            · intro j _ hji; rw [Pi.single_eq_of_ne hji 1, zero_smul]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          rw [hodd_eval, add_sub_cancel]
  have hright : ∀ p : ℚ × UQMinus n, fwdQ' (invQ p) = p := by
    rintro ⟨c, ⟨u, hu⟩⟩
    have hfwd_hQ : fwdQ' hQ = (1, 0) := by
      have h2 : (2 : ℚ) • fwdQ' hQ = (2, 0) := by
        rw [← map_smul, show (2 : ℚ) • hQ = eQ 0 by
          change (2 : ℚ) • ((1 / 2 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1)) = (1 : ℚ) ⊗ₜ[ℤ] mkS (Pi.single 0 1)
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          congr 1
          norm_num]
        change (1 : ℚ) • fwdZ (Pi.single 0 1) = (2, 0)
        rw [one_smul]
        ext
        · simp [fwdZ, phiMap_single_zero]
        · simp only [fwdZ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Submodule.coe_zero,
            AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ 0 := fun h => (Finset.mem_filter.mp hj).2 (by simp [h])
          rw [Pi.single_eq_of_ne hne 1, Int.cast_zero, zero_smul]
      ext
      · have h1 : (2 : ℚ) * (fwdQ' hQ).1 = 2 := congrArg Prod.fst h2
        linarith
      · have h1 : (2 : ℚ) • (fwdQ' hQ).2 = 0 := congrArg Prod.snd h2
        have h0 : (fwdQ' hQ).2 = 0 := (smul_eq_zero.mp h1).resolve_left two_ne_zero
        exact congrArg Subtype.val h0
    have hinv_inv : ∀ z : UQ n, uqInvolution n (uqInvolution n z) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | tmul q v =>
        simp only [uqInvolution, LinearMap.baseChange_tmul]
        congr 1
        induction v using Submodule.Quotient.induction_on with
        | _ f =>
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ h₁ h₂ =>
            rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂]
          | single x a =>
            have hmk : (Submodule.Quotient.mk (Finsupp.single x a) : UZ n) = a • uzClass n x := by
              rw [show Finsupp.single x a = a • Finsupp.single x (1 : ℤ) by simp,
                Submodule.Quotient.mk_smul]; rfl
            rw [hmk, map_smul, map_smul]; congr 1
            simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
              Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, neg_neg]
    let oddProj : UQ n →ₗ[ℚ] UQMinus n :=
      { toFun := fun w => ⟨(1 / 2 : ℚ) • (w - uqInvolution n w), by
          show (uqInvolution n + LinearMap.id : UQ n →ₗ[ℚ] UQ n) ((1 / 2 : ℚ) • (w - uqInvolution n w)) = 0
          rw [LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hinv_inv, ← smul_add]
          have h0 : uqInvolution n w - w + (w - uqInvolution n w) = 0 := by abel
          rw [h0, smul_zero]⟩
        map_add' := fun w₁ w₂ => by
          apply Subtype.ext
          change (1 / 2 : ℚ) • ((w₁ + w₂) - uqInvolution n (w₁ + w₂)) =
            (1 / 2 : ℚ) • (w₁ - uqInvolution n w₁) + (1 / 2 : ℚ) • (w₂ - uqInvolution n w₂)
          rw [map_add, ← smul_add]; congr 1; abel
        map_smul' := fun r w => by
          apply Subtype.ext
          change (1 / 2 : ℚ) • (r • w - uqInvolution n (r • w)) =
            r • ((1 / 2 : ℚ) • (w - uqInvolution n w))
          rw [map_smul, ← smul_sub, smul_comm] }
    have hfwd_uq : ∀ w : UQ n, fwdQ' (uqToQSat w) = (0, oddProj w) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; rfl
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, h₁, h₂]
        ext
        · simp
        · rfl
      | tmul q v =>
        induction v using Submodule.Quotient.induction_on with
        | _ f =>
          induction f using Finsupp.induction_linear with
          | zero =>
            rw [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
            rfl
          | add f₁ f₂ h₁ h₂ =>
            rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add, map_add, map_add, map_add, h₁, h₂]
            ext
            · simp
            · rfl
          | single x a =>
            have hmk : q ⊗ₜ[ℤ] (Submodule.Quotient.mk (Finsupp.single x a) : UZ n) =
                (q * a) • uqClass n x := by
              rw [show Finsupp.single x a = a • Finsupp.single x (1 : ℤ) by simp,
                Submodule.Quotient.mk_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
                uqClass, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
                mul_one, mul_comm]
              rfl
            rw [hmk, map_smul, map_smul, map_smul]
            have hbase : fwdQ' (uqToQSat (uqClass n x)) = (0, oddProj (uqClass n x)) := by
              have hodd_cls : oddProj (uqClass n x) = ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩ := by
                apply Subtype.ext
                change (1 / 2 : ℚ) • (uqClass n x - uqInvolution n (uqClass n x)) = uqOddProj n x
                have hinv_cls : uqInvolution n (uqClass n x) = uqClass n (-x) := by
                  simp only [uqInvolution, uqClass, LinearMap.baseChange_tmul]
                  congr 1
                  simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
                    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
                rw [hinv_cls, uqOddProj]
              rw [hodd_cls]
              by_cases hx0 : x = 0
              · subst hx0
                have h0 : uqToQSat (uqClass n 0) = 0 := by
                  simp only [uqToQSat, uqClass, uzToQSatZ, TensorProduct.AlgebraTensorModule.lift_tmul,
                    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
                    LinearMap.lsmul_apply, one_smul]
                  have h0W : (Submodule.Quotient.mk (uzClass n 0) : UZ n ⧸ oddQuotSubmodule n) = 0 :=
                    (Submodule.Quotient.mk_eq_zero _).mpr (uzClass_mem_oddQuot_zero n)
                  rw [h0W]; exact map_zero ψZ
                rw [h0, map_zero]
                ext
                · rfl
                · simp [uqOddProj]
              · let i : Fin n := ⟨x.val, x.val_lt⟩
                have hi : i.val ≠ 0 := fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
                have huq_eq : uqToQSat (uqClass n x) = eQ i - hQ := by
                  have h1 := hψZ (Pi.single i 1)
                  rw [phiMap_single_ne_zero n hi, Finset.sum_eq_single i] at h1
                  · rw [Pi.single_eq_same, one_smul] at h1
                    have hpair : ((1 : ℤ), Submodule.Quotient.mk (uzClass n (i.val : Qn n))) =
                        ((1 : ℤ), (0 : UZ n ⧸ oddQuotSubmodule n)) +
                        ((0 : ℤ), Submodule.Quotient.mk (uzClass n (i.val : Qn n))) :=
                      Prod.ext (by simp) (by simp)
                    rw [hpair, map_add] at h1
                    have hψ10 : ψZ (1, 0) = hQ := by
                      have h20 := hψZ (Pi.single 0 1)
                      rw [phiMap_single_zero, Finset.sum_eq_single 0] at h20
                      · rw [Pi.single_eq_same, one_smul] at h20
                        have h2pair : ((2 : ℤ), (0 : UZ n ⧸ oddQuotSubmodule n)) = (2 : ℤ) • ((1 : ℤ), 0) := by simp
                        rw [h2pair, map_smul, heQ0] at h20
                        have hsub0 : (2 : ℚ) • (ψZ (1, 0) - hQ) = 0 := by
                          rw [smul_sub, show (2 : ℚ) • ψZ (1, 0) = (2 : ℤ) • ψZ (1, 0) by
                            rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num,
                            show (2 : ℚ) • hQ = (2 : ℤ) • hQ by
                              rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num]
                          exact sub_eq_zero.mpr h20
                        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left two_ne_zero)
                      · intro j _ hj0; rw [Pi.single_eq_of_ne hj0 1, zero_smul]
                      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
                    rw [hψ10] at h1
                    have hx_eq : ((i.val : ℕ) : Qn n) = x := ZMod.natCast_zmod_val x
                    rw [hx_eq] at h1
                    change (1 : ℚ) • ψZ (0, Submodule.Quotient.mk (uzClass n x)) = eQ i - hQ
                    rw [one_smul]
                    exact eq_sub_of_add_eq' h1
                  · intro j _ hji; rw [Pi.single_eq_of_ne hji 1, zero_smul]
                  · intro hnot; exact (hnot (Finset.mem_univ _)).elim
                rw [huq_eq, map_sub, hfwd_hQ]
                have hfwd_i : fwdQ' (eQ i) =
                    (1, ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩) := by
                  change (1 : ℚ) • fwdZ (Pi.single i 1) = _
                  rw [one_smul]
                  have himem : i ∈ Finset.univ.filter (fun j : Fin n => j.val ≠ 0) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                  ext
                  · simp [fwdZ, phiMap_single_ne_zero n hi]
                  · simp only [fwdZ, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
                      SetLike.val_smul]
                    rw [Finset.sum_eq_single i]
                    · simp [i, ZMod.natCast_zmod_val]
                    · intro j _ hji; rw [Pi.single_eq_of_ne hji 1, Int.cast_zero, zero_smul]
                    · intro hnot; exact (hnot himem).elim
                rw [hfwd_i]
                ext
                · simp
                · simp
            rw [hbase]
            ext
            · simp
            · rfl
    change fwdQ' (c • hQ + uqToQSat u) = (c, ⟨u, hu⟩)
    rw [map_add, map_smul, hfwd_hQ, hfwd_uq u]
    have hu_odd : uqInvolution n u = -u := by
      have : uqInvolution n u + u = 0 := hu
      exact eq_neg_of_add_eq_zero_left this
    ext
    · simp
    · change (c • ((1 : ℚ), (0 : UQMinus n))).2.1 + (1 / 2 : ℚ) • (u - uqInvolution n u) = u
      rw [Prod.smul_snd, smul_zero, Submodule.coe_zero, zero_add, hu_odd, sub_neg_eq_add,
        ← two_smul ℚ, smul_smul]
      norm_num
  let eEquiv : QSat ≃ₗ[ℚ] ℚ × UQMinus n :=
    LinearEquiv.ofLinear fwdQ' invQ (LinearMap.ext hright) (LinearMap.ext hleft)
  rw [eEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-! ### Part B: Binomial Ideal Generation & Main Rohrlich–Lang Assembly -/

/-- Helper: `posPart δ - negPart δ = δ` coordinatewise. -/
private lemma posPart_sub_negPart {n : ℕ} (δ : Fin n → ℤ) (i : Fin n) :
    ((posPart δ i : ℤ) - (negPart δ i : ℤ)) = δ i := by
  change ((δ i).toNat : ℤ) - ((-δ i).toNat : ℤ) = δ i
  omega

/-- Helper: for any `c ∈ K` with `algebraMap K L c = v^δ`, `posRootBinomial K δ c` vanishes at `v`. -/
private lemma aeval_posRootBinomial_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (v : Fin n → Lˣ) (δ : Fin n → ℤ) (c : K)
    (hc : algebraMap K L c = laurentEval (fun i => (v i : L)) δ) :
    MvPolynomial.aeval (fun i => (v i : L)) (posRootBinomial K δ c) = 0 := by
  simp only [posRootBinomial, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_monomial,
    map_one, one_mul, hc, laurentEval]
  have hprod : ∀ m : Fin n →₀ ℕ,
      (m.prod fun i k => (v i : L) ^ k) = ∏ i : Fin n, (v i : L) ^ (m i : ℤ) := by
    intro m
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => (zpow_natCast _ _).symm
  rw [hprod, hprod, ← Finset.prod_mul_distrib]
  have heq : ∏ i : Fin n, (v i : L) ^ (posPart δ i : ℤ) =
      ∏ i : Fin n, (v i : L) ^ δ i * (v i : L) ^ (negPart δ i : ℤ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_add₀ (v i).ne_zero]
    congr 1
    have := posPart_sub_negPart δ i
    omega
  rw [heq, sub_self]

/-- Helper: `monomial α 1 - C c * monomial β 1 = monomial (α ⊓ β) 1 * posRootBinomial K (α - β) c`. -/
private lemma binomial_factor_common {K : Type*} [CommRing K] {n : ℕ}
    (α β : Fin n →₀ ℕ) (c : K) :
    MvPolynomial.monomial α (1 : K) - MvPolynomial.C c * MvPolynomial.monomial β 1 =
      MvPolynomial.monomial (α ⊓ β) 1 *
        posRootBinomial K (fun i => (α i : ℤ) - (β i : ℤ)) c := by
  simp only [posRootBinomial, mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul,
    mul_one, one_mul]
  have h1 : α ⊓ β + posPart (fun j => (α j : ℤ) - (β j : ℤ)) = α := by
    ext i
    have hi : (α ⊓ β + posPart (fun j => (α j : ℤ) - (β j : ℤ))) i =
        min (α i) (β i) + ((α i : ℤ) - (β i : ℤ)).toNat := rfl
    rw [hi]; omega
  have h2 : α ⊓ β + negPart (fun j => (α j : ℤ) - (β j : ℤ)) = β := by
    ext i
    have hi : (α ⊓ β + negPart (fun j => (α j : ℤ) - (β j : ℤ))) i =
        min (α i) (β i) + (-((α i : ℤ) - (β i : ℤ))).toNat := rfl
    rw [hi]; omega
  rw [h1, h2]

/-- Helper: if `S` is a saturated `ℤ`-submodule of `Fin n → ℤ`, then `(Fin n → ℤ) ⧸ S` is torsion-free. -/
private lemma isTorsionFree_quotient_of_sat {n : ℕ} (S : Submodule ℤ (Fin n → ℤ))
    (hsat : ∀ (q : ℕ) (δ : Fin n → ℤ), 0 < q → (q : ℤ) • δ ∈ S → δ ∈ S) :
    Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ S) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro c x hcx
  induction x using Submodule.Quotient.induction_on with
  | _ δ =>
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
      rw [Submodule.Quotient.mk_eq_zero]
      have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
      have hmem : (c.natAbs : ℤ) • δ ∈ S := by
        rcases Int.natAbs_eq c with h | h
        · rwa [← h]
        · have : (c.natAbs : ℤ) = -c := by omega
          rw [this, neg_smul]
          exact S.neg_mem hcx
      exact hsat c.natAbs δ hpos hmem

/-- Helper: if `M` has a finite `ℤ`-basis `b : Module.Basis ι ℤ M`, then `finrank ℚ (ℚ ⊗_ℤ M) = card ι`. -/
private lemma finrank_tensor_rat_eq_card {M ι : Type*} [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) :
    Module.finrank ℚ (ℚ ⊗[ℤ] M) = Fintype.card ι :=
  Module.finrank_eq_card_basis (b.baseChange ℚ)

/-- Helper: if `M` has a finite `ℤ`-basis `b`, then `(1 : ℚ) ⊗ₜ[ℤ] x = 0 ↔ x = 0`. -/
private lemma one_tmul_eq_zero_of_basis {M ι : Type*} [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) (x : M) (h0 : ((1 : ℚ) ⊗ₜ[ℤ] x) = 0) : x = 0 := by
  apply b.repr.injective
  ext j
  have hb : (b.baseChange ℚ).repr ((1 : ℚ) ⊗ₜ[ℤ] x) j = (b.repr x j : ℚ) := by
    simp [Module.Basis.baseChange_repr_tmul]
  rw [h0, map_zero, Finsupp.zero_apply] at hb
  rw [map_zero, Finsupp.zero_apply]
  exact_mod_cast hb.symm

/-- Helper: `laurentEval` respects addition and integer scalar multiplication cleanly. -/
private lemma laurentEval_sum_fin {L : Type*} [Field L] {n r : ℕ} (v : Fin n → Lˣ)
    (β : Fin r → (Fin n → ℤ)) (m : Fin r → ℤ) :
    laurentEval (fun i => (v i : L)) (∑ j : Fin r, m j • β j) =
      ∏ j : Fin r, (laurentEval (fun i => (v i : L)) (β j)) ^ (m j) := by
  have hadd : ∀ a b : Fin n → ℤ,
      laurentEval (fun i => (v i : L)) (a + b) =
        laurentEval (fun i => (v i : L)) a * laurentEval (fun i => (v i : L)) b := fun a b => by
    simp only [laurentEval, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (v i).ne_zero (a i) (b i)
  have hsmul : ∀ (k : ℤ) (a : Fin n → ℤ),
      laurentEval (fun i => (v i : L)) (k • a) =
        (laurentEval (fun i => (v i : L)) a) ^ k := fun k a => by
    simp only [laurentEval, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm k (a i), zpow_mul]
  suffices ∀ s : Finset (Fin r),
      laurentEval (fun i => (v i : L)) (∑ j ∈ s, m j • β j) =
        ∏ j ∈ s, (laurentEval (fun i => (v i : L)) (β j)) ^ (m j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [laurentEval]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, hsmul, ih]

theorem thm_1_2_1_binomial_ideal_generation_proved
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
        { δ | (2 : ℤ) • δ ∈ relationLattice n hn } := by
  classical
  let K := multRelKernel (Qbar := Qbar) v
  let S := latticeSat (relationLattice n hn)
  have hS_le_K : S ≤ K := by
    rintro δ ⟨q, hq, hqδ⟩
    exact hker_sat q δ hq (hrel hqδ)
  -- `ℤ^n / K` is finitely generated and torsion-free over the PID `ℤ`, hence free of finite rank `r`
  haveI htfK : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ K) := isTorsionFree_quotient_of_sat K hker_sat
  haveI hfreeK : Module.Free ℤ ((Fin n → ℤ) ⧸ K) := Module.free_of_finite_type_torsion_free'
  let bK := Module.Free.chooseBasis ℤ ((Fin n → ℤ) ⧸ K)
  let r := Fintype.card (Module.Free.ChooseBasisIndex ℤ ((Fin n → ℤ) ⧸ K))
  let eIdx : Module.Free.ChooseBasisIndex ℤ ((Fin n → ℤ) ⧸ K) ≃ Fin r := Fintype.equivFin _
  let b : Module.Basis (Fin r) ℤ ((Fin n → ℤ) ⧸ K) := bK.reindex eIdx
  -- Lift each basis element `b j` to `β j : Fin n → ℤ` and define Laurent monomials `P j := v^(β j)`
  have hlift : ∀ j : Fin r, ∃ β : Fin n → ℤ, Submodule.Quotient.mk β = b j :=
    fun j => Submodule.Quotient.mk_surjective K (b j)
  choose β hβ using hlift
  let P : Fin r → L := fun j => laurentEval (fun i => (v i : L)) (β j)
  have hP_ne : ∀ j : Fin r, P j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (v i).ne_zero)
  -- Every `v^δ` equals `c * ∏ j, (P j)^(b.repr [δ] j)` for some `c : Qbarˣ`!
  have hv_laurent : ∀ δ : Fin n → ℤ, ∃ c : Qbarˣ,
      laurentEval (fun i => (v i : L)) δ =
        algebraMap Qbar L c * ∏ j : Fin r, (P j) ^ (b.repr (Submodule.Quotient.mk δ) j) := by
    intro δ
    let m := b.repr (Submodule.Quotient.mk δ)
    have hdiff_mem : δ - ∑ j : Fin r, m j • β j ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      change Submodule.Quotient.mk δ - Submodule.mkQ K (∑ j : Fin r, m j • β j) = 0
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hβ, m]
      have hrepr : ∑ j : Fin r, b.repr (Submodule.Quotient.mk δ) j • b j =
          Submodule.Quotient.mk δ := b.sum_repr _
      rw [hrepr, sub_self]
    rcases hdiff_mem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 : laurentEval (fun i => (v i : L)) (δ - ∑ j : Fin r, m j • β j) *
        laurentEval (fun i => (v i : L)) (∑ j : Fin r, m j • β j) =
        laurentEval (fun i => (v i : L)) δ := by
      simp only [laurentEval, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_add₀ (v i).ne_zero, Pi.sub_apply, sub_add_cancel]
    have h2 : laurentEval (fun i => (v i : L)) (∑ j : Fin r, m j • β j) =
        ∏ j : Fin r, (P j) ^ (m j) := laurentEval_sum_fin v β m
    rw [← h1, ← hc, h2]
  -- Now `Ln := Qbar(v)` equals `Qbar(P)`!
  let Ln : IntermediateField Qbar L := IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))
  have hP_mem_Ln : ∀ j : Fin r, P j ∈ Ln := fun j =>
    prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin Qbar (Set.range (fun k => (v k : L))) ⟨i, rfl⟩) _
  let P_Ln : Fin r → Ln := fun j => ⟨P j, hP_mem_Ln j⟩
  have hLn_eq_P : IntermediateField.adjoin Qbar (Set.range P) = Ln := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact hP_mem_Ln j
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rcases hv_laurent (Pi.single i 1) with ⟨c, hc⟩
      have hvi : laurentEval (fun j => (v j : L)) (Pi.single i 1) = (v i : L) := by
        simp only [laurentEval]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji 1]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      change (v i : L) ∈ IntermediateField.adjoin Qbar (Set.range P)
      rw [← hvi, hc]
      exact mul_mem (algebraMap_mem _ (c : Qbar))
        (prod_mem fun j _ => zpow_mem (IntermediateField.subset_adjoin Qbar (Set.range P) ⟨j, rfl⟩) _)
  -- `Ln` is algebraic over `Qbar[P_Ln]`
  have hLn_alg : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range P_Ln)) Ln := by
    let F_alg : IntermediateField Qbar L :=
      { carrier := { x | ∃ hx : x ∈ Ln,
          IsAlgebraic (Algebra.adjoin Qbar (Set.range P_Ln)) (⟨x, hx⟩ : Ln) }
        mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨mul_mem ha hb, h1.mul h2⟩
        add_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨add_mem ha hb, h1.add h2⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap_mem Ln c, isAlgebraic_algebraMap (algebraMap Qbar _ c)⟩
        inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨inv_mem ha, h1.inv⟩ }
    have hle : IntermediateField.adjoin Qbar (Set.range P) ≤ F_alg := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      refine ⟨hP_mem_Ln j, ?_⟩
      have hmem : P_Ln j ∈ Algebra.adjoin Qbar (Set.range P_Ln) := Algebra.subset_adjoin ⟨j, rfl⟩
      exact isAlgebraic_algebraMap (⟨P_Ln j, hmem⟩ : Algebra.adjoin Qbar (Set.range P_Ln))
    rw [hLn_eq_P] at hle
    constructor
    intro z; exact (hle z.2).2
  -- Rank comparison: `σ = trdeg Ln ≤ r` AND `r = finrank (ℚ ⊗ ℤ^n/K) ≤ finrank (ℚ ⊗ ℤ^n/S) = σ`!
  have hσ_le_r : σ ≤ r := by
    have h1 : Algebra.trdeg Qbar Ln ≤ #(Set.range P_Ln) :=
      Algebra.IsAlgebraic.trdeg_le_cardinalMk Qbar (Set.range P_Ln)
    have h2 : Cardinal.lift.{0, _} #(Set.range P_Ln) ≤ Cardinal.lift.{_, 0} #(Fin r) :=
      Cardinal.mk_range_le_lift
    rw [Cardinal.lift_id'] at h2
    have h3 : (σ : Cardinal) ≤ (r : Cardinal) := by
      rw [← htrdeg]
      refine le_trans h1 (le_trans h2 ?_)
      rw [Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Nat.cast_le.mp h3
  have hr_eq_finrank : Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ K)) = r := by
    simpa [r] using finrank_tensor_rat_eq_card b
  let surjSK : (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ S)) →ₗ[ℚ] (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ K)) :=
    LinearMap.baseChange ℚ (Submodule.factor hS_le_K)
  have hsurjSK : Function.Surjective surjSK :=
    LinearMap.lTensor_surjective ℚ (Submodule.factor_surjective hS_le_K)
  have hr_le_σ : r ≤ σ := by
    rw [← hr_eq_finrank, ← hrank_sat]
    exact LinearMap.finrank_le_finrank_of_surjective hsurjSK
  have hr_eq_σ : r = σ := le_antisymm hr_le_σ hσ_le_r
  -- Bijectivity of `surjSK` forces `K = S`!
  have hinjSK : Function.Injective surjSK := by
    have hdim : Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ S)) =
        Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ K)) := by
      rw [hrank_sat, hr_eq_finrank, hr_eq_σ]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurjSK
  have hK_eq_S : K = S := by
    apply le_antisymm _ hS_le_K
    intro δ hδ
    have hmap0 : surjSK ((1 : ℚ) ⊗ₜ[ℤ] Submodule.Quotient.mk δ) = 0 := by
      change ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk δ : (Fin n → ℤ) ⧸ K)) = 0
      rw [(Submodule.Quotient.mk_eq_zero K).mpr hδ, TensorProduct.tmul_zero]
    have ht0 : ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk δ : (Fin n → ℤ) ⧸ S)) = 0 :=
      hinjSK (by rw [hmap0, map_zero])
    have hS_sat : ∀ (q : ℕ) (x : Fin n → ℤ), 0 < q → (q : ℤ) • x ∈ S → x ∈ S := by
      rintro q x hq ⟨q', hq', hmem⟩
      refine ⟨q' * q, Nat.mul_pos hq' hq, ?_⟩
      rwa [Nat.cast_mul, mul_smul]
    haveI htfS : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ S) := isTorsionFree_quotient_of_sat S hS_sat
    haveI hfreeS : Module.Free ℤ ((Fin n → ℤ) ⧸ S) := Module.free_of_finite_type_torsion_free'
    let bS := Module.Free.chooseBasis ℤ ((Fin n → ℤ) ⧸ S)
    exact (Submodule.Quotient.mk_eq_zero S).mp (one_tmul_eq_zero_of_basis bS _ ht0)
  -- Now prove `P : Fin r → L` is algebraically independent over `Qbar`!
  have hP_indep : AlgebraicIndependent Qbar P := by
    have htb : IsTranscendenceBasis Qbar P_Ln :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Qbar P_Ln (by
        rw [Cardinal.mk_fin, htrdeg, hr_eq_σ, Cardinal.lift_natCast, Cardinal.lift_natCast])
    have hval : ∀ f : MvPolynomial (Fin r) Qbar,
        ((MvPolynomial.aeval P_Ln f : Ln) : L) = MvPolynomial.aeval P f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, IntermediateField.coe_add, h₁, h₂]
      | mul_X f₁ j h₁ =>
        rw [map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X, h₁]
    rw [algebraicIndependent_iff]
    intro f hf
    exact (algebraicIndependent_iff.mp htb.1) f (Subtype.ext (by rw [hval f, hf]; rfl))
  -- Exact ideal equality: `vanishingIdeal Qbar v = binomialIdeal Qbar v S`!
  have hideal1 : vanishingIdeal Qbar (fun i => (v i : L)) =
      binomialIdeal Qbar (fun i => (v i : L)) (S : Set (Fin n → ℤ)) := by
    apply le_antisymm
    · intro F hF
      let toZ : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun α i => (α i : ℤ)
      let cls : (Fin n →₀ ℕ) → ((Fin n → ℤ) ⧸ K) := fun α => Submodule.Quotient.mk (toZ α)
      let classes : Finset ((Fin n → ℤ) ⧸ K) := F.support.image cls
      -- Pick one representative `rep ξ` in `F.support` for each `ξ ∈ classes`
      have hrep : ∀ ξ ∈ classes, ∃ α ∈ F.support, cls α = ξ := fun ξ hξ =>
        Finset.mem_image.mp hξ
      choose rep hrep_mem hrep_cls using hrep
      -- For each `α ∈ F.support` with `cls α = ξ`, `toZ α - toZ (rep ξ) ∈ K` gives `c_α : Qbarˣ`
      have hdiff_c : ∀ (ξ : (Fin n → ℤ) ⧸ K) (hξ : ξ ∈ classes) (α : Fin n →₀ ℕ),
          α ∈ F.support.filter (fun α => cls α = ξ) →
          ∃ c : Qbarˣ, algebraMap Qbar L c =
            laurentEval (fun i => (v i : L)) (toZ α - toZ (rep ξ hξ)) := by
        intro ξ hξ α hα
        have hcls : cls α = ξ := (Finset.mem_filter.mp hα).2
        have hmemK : toZ α - toZ (rep ξ hξ) ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
          change cls α - cls (rep ξ hξ) = 0
          rw [hcls, hrep_cls ξ hξ, sub_self]
        exact hmemK
      choose cDiff hcDiff using hdiff_c
      -- Each fiber sum `S_ξ := ∑_{α ∈ fiber ξ} F.coeff α * cDiff ξ α` MUST VANISH by `hP_indep`!
      have hfiber_zero : ∀ (ξ : (Fin n → ℤ) ⧸ K) (hξ : ξ ∈ classes),
          ∑ α ∈ (F.support.filter (fun α => cls α = ξ)).attach,
            F.coeff α.1 * (cDiff ξ hξ α.1 α.2 : Qbar) = 0 := by
        -- Multiply `F(v) = 0` by a sufficiently large power `∏ j, (P j)^M` to get a polynomial in `P`!
        let mRep : ∀ ξ, ξ ∈ classes → (Fin r → ℤ) := fun ξ _ => b.repr ξ
        have huRep : ∀ (ξ : (Fin n → ℤ) ⧸ K) (hξ : ξ ∈ classes), ∃ u : Qbarˣ,
            laurentEval (fun i => (v i : L)) (toZ (rep ξ hξ)) =
              algebraMap Qbar L u * ∏ j : Fin r, (P j) ^ (b.repr ξ j) := by
          intro ξ hξ
          rcases hv_laurent (toZ (rep ξ hξ)) with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          have h1 : Submodule.Quotient.mk (toZ (rep ξ hξ)) = ξ := hrep_cls ξ hξ
          simpa [h1] using hu
        choose uRep huRep using huRep
        -- Choose shift `M : ℕ` larger than all `-(b.repr ξ j)` for `ξ ∈ classes`, `j : Fin r`
        let M : ℕ := (classes.sup fun ξ => Finset.univ.sup fun j : Fin r => (-b.repr ξ j).toNat) + 1
        let shiftExp : (Fin n → ℤ) ⧸ K → (Fin r →₀ ℕ) := fun ξ =>
          Finsupp.equivFunOnFinite.symm (fun j => (b.repr ξ j + (M : ℤ)).toNat)
        have hshift_pos : ∀ ξ ∈ classes, ∀ j : Fin r, 0 ≤ b.repr ξ j + (M : ℤ) := by
          intro ξ hξ j
          have h1 : (-b.repr ξ j).toNat ≤ Finset.univ.sup (fun j' : Fin r => (-b.repr ξ j').toNat) :=
            Finset.le_sup (f := fun j' : Fin r => (-b.repr ξ j').toNat) (Finset.mem_univ j)
          have h2 : Finset.univ.sup (fun j' : Fin r => (-b.repr ξ j').toNat) ≤
              classes.sup (fun ξ' => Finset.univ.sup fun j' : Fin r => (-b.repr ξ' j').toNat) :=
            Finset.le_sup (f := fun ξ' => Finset.univ.sup fun j' : Fin r => (-b.repr ξ' j').toNat) hξ
          omega
        have hshift_inj : Set.InjOn shiftExp (classes : Set ((Fin n → ℤ) ⧸ K)) := by
          intro ξ₁ hξ₁ ξ₂ hξ₂ heq
          apply b.repr.injective
          ext j
          have hj : ((b.repr ξ₁ j + (M : ℤ)).toNat : ℤ) = ((b.repr ξ₂ j + (M : ℤ)).toNat : ℤ) :=
            congrArg (fun f : Fin r →₀ ℕ => (f j : ℤ)) heq
          have hp1 := hshift_pos ξ₁ hξ₁ j
          have hp2 := hshift_pos ξ₂ hξ₂ j
          omega
        let fibCoeff : ∀ ξ, ξ ∈ classes → Qbar := fun ξ hξ =>
          (∑ α ∈ (F.support.filter (fun α => cls α = ξ)).attach,
            F.coeff α.1 * (cDiff ξ hξ α.1 α.2 : Qbar)) * (uRep ξ hξ : Qbar)
        let polyP : MvPolynomial (Fin r) Qbar :=
          ∑ ξ ∈ classes.attach, MvPolynomial.monomial (shiftExp ξ.1) (fibCoeff ξ.1 ξ.2)
        have hpolyP_eval : MvPolynomial.aeval P polyP = 0 := by
          have hprodM : (∏ j : Fin r, (P j) ^ (M : ℤ)) * MvPolynomial.aeval (fun i => (v i : L)) F = 0 := by
            rw [show MvPolynomial.aeval (fun i => (v i : L)) F = 0 from hF, mul_zero]
          rw [← hprodM]
          simp only [polyP, map_sum]
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
            ← Finset.sum_fiberwise_of_maps_to (fun α hα => Finset.mem_image_of_mem cls hα),
            Finset.mul_sum, ← Finset.sum_attach classes]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [MvPolynomial.aeval_monomial]
          have hmonP : ((shiftExp ξ.1).prod fun j k => (P j) ^ k) =
              (∏ j : Fin r, (P j) ^ (M : ℤ)) * (∏ j : Fin r, (P j) ^ (b.repr ξ.1 j)) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← zpow_add₀ (hP_ne j), ← zpow_natCast]
            congr 1
            change ((b.repr ξ.1 j + (M : ℤ)).toNat : ℤ) = (M : ℤ) + b.repr ξ.1 j
            have := hshift_pos ξ.1 ξ.2 j
            omega
          rw [hmonP]
          simp only [fibCoeff, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_attach (F.support.filter (fun α => cls α = ξ.1))]
          refine Finset.sum_congr rfl fun α _ => ?_
          have hα_prod : (α.1.prod fun i k => (v i : L) ^ k) =
              laurentEval (fun i => (v i : L)) (toZ α.1) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            simp only [laurentEval, toZ]
            exact Finset.prod_congr rfl fun i _ => (zpow_natCast _ _).symm
          have hsplit_v : laurentEval (fun i => (v i : L)) (toZ α.1) =
              algebraMap Qbar L (cDiff ξ.1 ξ.2 α.1 α.2) *
                laurentEval (fun i => (v i : L)) (toZ (rep ξ.1 ξ.2)) := by
            rw [hcDiff ξ.1 ξ.2 α.1 α.2]
            simp only [laurentEval, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← zpow_add₀ (v i).ne_zero, Pi.sub_apply, sub_add_cancel]
          change (algebraMap Qbar L (F.coeff α.1) * algebraMap Qbar L (cDiff ξ.1 ξ.2 α.1 α.2)) *
              algebraMap Qbar L (uRep ξ.1 ξ.2) *
              ((∏ j : Fin r, (P j) ^ (M : ℤ)) * ∏ j : Fin r, (P j) ^ (b.repr ξ.1 j)) =
            (∏ j : Fin r, (P j) ^ (M : ℤ)) *
              (algebraMap Qbar L (F.coeff α.1) * (α.1.prod fun i k => (v i : L) ^ k))
          rw [hα_prod, hsplit_v, huRep ξ.1 ξ.2]
          ring
        have hpolyP0 : polyP = 0 := (algebraicIndependent_iff.mp hP_indep) polyP hpolyP_eval
        intro ξ hξ
        have hc0 : polyP.coeff (shiftExp ξ) = 0 := by rw [hpolyP0]; rfl
        simp only [polyP, MvPolynomial.coeff_sum] at hc0
        rw [Finset.sum_eq_single ⟨ξ, hξ⟩] at hc0
        · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, fibCoeff] at hc0
          exact (mul_eq_zero.mp hc0).resolve_right (uRep ξ hξ).ne_zero
        · intro ξ' _ hne
          have hne_exp : shiftExp ξ'.1 ≠ shiftExp ξ := fun h =>
            hne (Subtype.ext (hshift_inj ξ'.2 hξ h))
          simp [MvPolynomial.coeff_monomial, hne_exp]
        · intro hnot
          exact (hnot (Finset.mem_attach classes ⟨ξ, hξ⟩)).elim
      -- Now rewrite `F` explicitly as a sum of multiples of `posRootBinomial`s in `S = K`!
      have hF_decomp : F = ∑ ξ ∈ classes.attach,
          ∑ α ∈ (F.support.filter (fun α => cls α = ξ.1)).attach,
            MvPolynomial.C (F.coeff α.1) *
              (MvPolynomial.monomial α.1 1 -
                MvPolynomial.C (cDiff ξ.1 ξ.2 α.1 α.2 : Qbar) *
                  MvPolynomial.monomial (rep ξ.1 ξ.2) 1) := by
        have hF_sum : F = ∑ ξ ∈ classes.attach,
            ∑ α ∈ (F.support.filter (fun α => cls α = ξ.1)).attach,
              MvPolynomial.C (F.coeff α.1) * MvPolynomial.monomial α.1 1 := by
          conv_lhs => rw [F.as_sum]
          rw [← Finset.sum_fiberwise_of_maps_to (fun α hα => Finset.mem_image_of_mem cls hα),
            ← Finset.sum_attach classes]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [← Finset.sum_attach (F.support.filter (fun α => cls α = ξ.1))]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [MvPolynomial.C_mul_monomial, mul_one]
        conv_lhs => rw [hF_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have hsub0 : ∑ α ∈ (F.support.filter (fun α => cls α = ξ.1)).attach,
            MvPolynomial.C (F.coeff α.1) *
              (MvPolynomial.C (cDiff ξ.1 ξ.2 α.1 α.2 : Qbar) *
                MvPolynomial.monomial (rep ξ.1 ξ.2) 1) = 0 := by
          have : ∀ α ∈ (F.support.filter (fun α => cls α = ξ.1)).attach,
              MvPolynomial.C (F.coeff α.1) *
                (MvPolynomial.C (cDiff ξ.1 ξ.2 α.1 α.2 : Qbar) *
                  MvPolynomial.monomial (rep ξ.1 ξ.2) 1) =
              MvPolynomial.C (F.coeff α.1 * (cDiff ξ.1 ξ.2 α.1 α.2 : Qbar)) *
                MvPolynomial.monomial (rep ξ.1 ξ.2) 1 := by
            intro α _; rw [← mul_assoc, ← map_mul]
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum,
            hfiber_zero ξ.1 ξ.2, map_zero, zero_mul]
        rw [← sub_zero (∑ α ∈ (F.support.filter (fun α => cls α = ξ.1)).attach,
          MvPolynomial.C (F.coeff α.1) * MvPolynomial.monomial α.1 1), ← hsub0,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [mul_sub]
      rw [hF_decomp]
      refine Ideal.sum_mem _ fun ξ _ => Ideal.sum_mem _ fun α _ => ?_
      rw [binomial_factor_common]
      apply Ideal.mul_mem_left
      apply Ideal.mul_mem_left
      apply Ideal.subset_span
      refine ⟨toZ α.1 - toZ (rep ξ.1 ξ.2), (cDiff ξ.1 ξ.2 α.1 α.2 : Qbar), ?_, hcDiff ξ.1 ξ.2 α.1 α.2, rfl⟩
      rw [SetLike.mem_coe, ← hK_eq_S]
      exact ⟨cDiff ξ.1 ξ.2 α.1 α.2, hcDiff ξ.1 ξ.2 α.1 α.2⟩
    · rw [binomialIdeal, Ideal.span_le]
      rintro f ⟨δ, c, _, hc, rfl⟩
      exact aeval_posRootBinomial_eq_zero v δ c hc
  have hS_eq_two : (S : Set (Fin n → ℤ)) = { δ | (2 : ℤ) • δ ∈ relationLattice n hn } := by
    ext δ
    constructor
    · intro hδ; exact hsat2 δ hδ
    · intro h2δ; exact ⟨2, by decide, h2δ⟩
  refine ⟨hK_eq_S, hideal1, ?_⟩
  rw [hS_eq_two]

theorem thm_1_2_1_rohrlich_lang_main_proved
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
        { δ | (2 : ℤ) • δ ∈ relationLattice n hn } := by
  classical
  let Ln : IntermediateField Qbar L := IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))
  have hCyc := lem_4_2_2_hodge_character_sums_and_mt_dim_proved n hn hWas
  have hKub := lem_4_1_2_rank_and_integral_freeness_proved n hn hWas
  have hGam := lem_4_1_3_gamma_upper_bound_proved n hn v hrel hWas
  rcases hGam with ⟨φ, hφ_surj, hφ_act, hdimV_le, htrdeg_le_V, hV_le_tot⟩
  have hlow_KA : ((1 + n.totient / 2 : ℕ) : Cardinal) ≤ Algebra.trdeg Qbar K_A := by
    rw [← hCyc.2.2.2.2.2]; exact hOrbit
  have hKA_le_Ln : Algebra.trdeg Qbar K_A ≤ Algebra.trdeg Qbar Ln := trdeg_mono hK_A_le
  have htrdeg_KA : Algebra.trdeg Qbar K_A = ((1 + n.totient / 2 : ℕ) : Cardinal) :=
    le_antisymm (le_trans hKA_le_Ln (le_trans htrdeg_le_V hV_le_tot)) hlow_KA
  have htrdeg_Ln : Algebra.trdeg Qbar Ln = ((1 + n.totient / 2 : ℕ) : Cardinal) :=
    le_antisymm (le_trans htrdeg_le_V hV_le_tot) (le_trans hlow_KA hKA_le_Ln)
  have hdimV_eq : Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) = n.totient / 2 := by
    have hge : 1 + n.totient / 2 ≤ 1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) := by
      have : ((1 + n.totient / 2 : ℕ) : Cardinal) ≤
          ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) := by
        rw [← htrdeg_Ln]; exact htrdeg_le_V
      exact Nat.cast_le.mp this
    omega
  have hφ_bij : Function.Bijective φ := by
    have hdim_eq : Module.finrank ℚ (UQMinus n) =
        Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) := by
      rw [hKub.2.2.1, hdimV_eq]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hφ_surj, hφ_surj⟩
  have hSat := thm_1_2_1_square_root_saturation_proved n hn hKub.2.2.2.2.2
  have hrank_sat : Module.finrank ℚ (ℚ ⊗[ℤ] ((Fin n → ℤ) ⧸ latticeSat (relationLattice n hn))) =
      1 + n.totient / 2 := by
    rw [hSat.2, hKub.2.2.1]
  have hBin := thm_1_2_1_binomial_ideal_generation_proved n hn v (1 + n.totient / 2)
    hrel hSat.1 hrank_sat htrdeg_Ln hker_sat
  -- Odd-distribution basis transfer: `LinearIndependent ℚ [a_j]^- → AlgebraicIndependent Qbar(v_0) (v (a_j))`
  have hBasisTransfer : ∀ (a : Fin (n.totient / 2) → Qn n),
      (∀ j, a j ≠ 0) →
      LinearIndependent ℚ (fun j => (⟨uqOddProj n (a j), uqOddProj_mem_UQMinus n (a j)⟩ : UQMinus n)) →
      AlgebraicIndependent (IntermediateField.adjoin Qbar {(v 0 : L)})
        (fun j => (v ⟨(a j).val, (a j).val_lt⟩ : L)) := by
    intro a ha_ne ha_li
    let k₀ : IntermediateField Qbar L := IntermediateField.adjoin Qbar {(v 0 : L)}
    have hk0_le_Ln : k₀ ≤ Ln := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact IntermediateField.subset_adjoin Qbar _ ⟨0, rfl⟩
    let _ : Algebra k₀ Ln := (IntermediateField.inclusion hk0_le_Ln).toAlgebra
    have htrdeg_k0_le : Algebra.trdeg Qbar k₀ ≤ 1 := by
      -- `k₀ = Qbar(v 0)` is algebraic over `Qbar[v 0]` (1 element)
      have hk0_alg : Algebra.IsAlgebraic (Algebra.adjoin Qbar {(⟨(v 0 : L), IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)}) k₀ := by
        let F_alg : IntermediateField Qbar L :=
          { carrier := { x | ∃ hx : x ∈ k₀,
              IsAlgebraic (Algebra.adjoin Qbar {(⟨(v 0 : L), IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)}) (⟨x, hx⟩ : k₀) }
            mul_mem' := by rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨mul_mem hx hy, h1.mul h2⟩
            add_mem' := by rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨add_mem hx hy, h1.add h2⟩
            algebraMap_mem' := fun c =>
              ⟨algebraMap_mem k₀ c, isAlgebraic_algebraMap (algebraMap Qbar _ c)⟩
            inv_mem' := by rintro x ⟨hx, h1⟩; exact ⟨inv_mem hx, h1.inv⟩ }
        have hle : k₀ ≤ F_alg := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          refine ⟨IntermediateField.subset_adjoin Qbar _ rfl, ?_⟩
          exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin rfl⟩ :
            Algebra.adjoin Qbar {(⟨(v 0 : L), IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)})
        constructor; intro z; exact (hle z.2).2
      have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk Qbar
        ({(⟨(v 0 : L), IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)} : Set k₀)
      simpa using h1
    have hrel_ge : ((n.totient / 2 : ℕ) : Cardinal) ≤ relTrdeg hk0_le_Ln := by
      have htw := trdeg_add_relTrdeg hk0_le_Ln
      rw [htrdeg_Ln] at htw
      rcases exists_nat_of_le_natCast htrdeg_k0_le with ⟨d0, hd0, hd0_le⟩
      have hrel_le : relTrdeg hk0_le_Ln ≤ ((1 + n.totient / 2 : ℕ) : Cardinal) := by
        rw [← htw]; exact le_add_self
      rcases exists_nat_of_le_natCast hrel_le with ⟨dr, hdr, _⟩
      have hsum : d0 + dr = 1 + n.totient / 2 := by
        rw [hd0, hdr] at htw; exact_mod_cast htw
      rw [hdr]; exact_mod_cast (by omega : n.totient / 2 ≤ dr)
    -- The images `φ [a j]^- = gammaQuotClass v (a j)` form a `ℚ`-basis of `V̄_n`!
    have himg_li : LinearIndependent ℚ (fun j => gammaQuotClass (Qbar := Qbar) v (a j)) := by
      have heq : (fun j => gammaQuotClass (Qbar := Qbar) v (a j)) =
          φ ∘ (fun j => ⟨uqOddProj n (a j), uqOddProj_mem_UQMinus n (a j)⟩) := by
        ext j; exact (hφ_act (a j)).symm
      rw [heq]
      exact ha_li.map' φ (LinearMap.ker_eq_bot.mpr hφ_bij.1)
    have himg_span : Submodule.span ℚ (Set.range (fun j => gammaQuotClass (Qbar := Qbar) v (a j))) = ⊤ := by
      haveI : Nonempty (Fin (n.totient / 2)) :=
        Fin.pos_iff_nonempty.mp (by
          have hne_neg1 : (1 : (ZMod n)ˣ) ≠ (-1 : (ZMod n)ˣ) := by
            intro h
            have h1 : (1 : ZMod n) = -1 := congrArg Units.val h
            have h2 : (2 : ZMod n) = 0 := by
              calc (2 : ZMod n) = 1 + 1 := by ring
                _ = 1 + (-1) := by rw [← h1]
                _ = 0 := add_neg_cancel 1
            have h2v : ((2 : ℕ) : ZMod n).val = (0 : ZMod n).val := by
              simpa using congrArg ZMod.val h2
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at h2v
            omega
          have hcard2 : 2 ≤ Fintype.card (ZMod n)ˣ := by
            have hsub : ({1, -1} : Finset (ZMod n)ˣ) ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne_neg1] at hc
            exact hc
          rw [ZMod.card_units_eq_totient] at hcard2
          omega)
      exact himg_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdimV_eq])
    -- Hence every `v i` satisfies a nontrivial monomial relation over `k₀(v (a j))`, so `Ln` is algebraic over `k₀[v (a j)]`!
    let va_Ln : Fin (n.totient / 2) → Ln := fun j =>
      ⟨(v ⟨(a j).val, (a j).val_lt⟩ : L),
        IntermediateField.subset_adjoin Qbar _ ⟨⟨(a j).val, (a j).val_lt⟩, rfl⟩⟩
    have hLn_alg : Algebra.IsAlgebraic (Algebra.adjoin k₀ (Set.range va_Ln)) Ln := by
      let F_alg : IntermediateField Qbar L :=
        { carrier := { x | ∃ hx : x ∈ Ln,
            IsAlgebraic (Algebra.adjoin k₀ (Set.range va_Ln)) (⟨x, hx⟩ : Ln) }
          mul_mem' := by rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨mul_mem hx hy, h1.mul h2⟩
          add_mem' := by rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨add_mem hx hy, h1.add h2⟩
          algebraMap_mem' := fun c =>
            ⟨algebraMap_mem Ln c, isAlgebraic_algebraMap
              (algebraMap k₀ _ ⟨algebraMap Qbar L c, algebraMap_mem k₀ c⟩)⟩
          inv_mem' := by rintro x ⟨hx, h1⟩; exact ⟨inv_mem hx, h1.inv⟩ }
      have hLn_le : Ln ≤ F_alg := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        have hvi_mem : (v i : L) ∈ Ln := IntermediateField.subset_adjoin Qbar _ ⟨i, rfl⟩
        refine ⟨hvi_mem, ?_⟩
        by_cases hi0 : i = 0
        · subst hi0
          exact isAlgebraic_algebraMap
            (algebraMap k₀ _ ⟨(v 0 : L), IntermediateField.subset_adjoin Qbar _ rfl⟩)
        · -- Express `1 ⊗ [e_i] ∈ V̄_n` as a `ℚ`-linear combination of `gammaQuotClass v (a j)`
          let K0 := multRelKernel (Qbar := Qbar) v ⊔ Submodule.span ℤ {Pi.single (0 : Fin n) (1 : ℤ)}
          have hmem_span : ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ K0)) ∈
              Submodule.span ℚ (Set.range (fun j => gammaQuotClass (Qbar := Qbar) v (a j))) := by
            rw [himg_span]; trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
          rcases hmem_span with ⟨c, hc⟩
          -- Clear denominators of `c : Fin (n.totient / 2) → ℚ` by `D := ∏ j, (c j).den ≥ 1`
          let D : ℕ := ∏ j : Fin (n.totient / 2), (c j).den
          have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
          let m : Fin (n.totient / 2) → ℤ := fun j =>
            (c j).num * ((∏ k ∈ Finset.univ.erase j, (c k).den : ℕ) : ℤ)
          have hcm : ∀ j, (D : ℚ) * c j = (m j : ℚ) := by
            intro j
            have hDsplit : D = (c j).den * ∏ k ∈ Finset.univ.erase j, (c k).den :=
              (Finset.mul_prod_erase Finset.univ (fun k => (c k).den) (Finset.mem_univ j)).symm
            rw [hDsplit, Nat.cast_mul, mul_assoc, mul_comm ((∏ k ∈ Finset.univ.erase j, (c k).den : ℕ) : ℚ),
              ← mul_assoc, mul_comm ((c j).den : ℚ) (c j), Rat.mul_den_eq_num]
            simp [m]
          let δ_rel : Fin n → ℤ := (D : ℤ) • Pi.single i 1 -
            ∑ j : Fin (n.totient / 2), m j • Pi.single ⟨(a j).val, (a j).val_lt⟩ 1
          have hrel_t0 : ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk δ_rel : (Fin n → ℤ) ⧸ K0)) = 0 := by
            have hDhc := congrArg (fun x => (D : ℚ) • x) hc
            have hgam : ∀ j : Fin (n.totient / 2),
                gammaQuotClass (Qbar := Qbar) v (a j) =
                  (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨(a j).val, (a j).val_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ K0) :=
              fun j => by simp only [gammaQuotClass, ha_ne j, ↓reduceIte]
            simp only [Finset.smul_sum, smul_smul, hcm, hgam] at hDhc
            have hL : (D : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ K0)) =
                (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk ((D : ℤ) • Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ K0) := by
              rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ,
                Int.cast_natCast]
            have hR : ∑ j : Fin (n.totient / 2),
                (m j : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨(a j).val, (a j).val_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ K0)) =
                (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (∑ j : Fin (n.totient / 2), m j • Pi.single ⟨(a j).val, (a j).val_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ K0) := by
              change _ = (1 : ℚ) ⊗ₜ[ℤ] Submodule.mkQ K0 (∑ j, m j • Pi.single ⟨(a j).val, (a j).val_lt⟩ (1 : ℤ))
              rw [map_sum, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]; rfl
            rw [hL, hR] at hDhc
            rw [show δ_rel = (D : ℤ) • Pi.single i 1 -
              ∑ j, m j • Pi.single ⟨(a j).val, (a j).val_lt⟩ 1 from rfl,
              Submodule.Quotient.mk_sub, TensorProduct.tmul_sub, ← hDhc, sub_self]
          have hex_q : ∃ q : ℕ, 0 < q ∧ (q : ℤ) • δ_rel ∈ K0 := by
            let K0sat := latticeSat K0
            haveI htf0 : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ K0sat) :=
              isTorsionFree_quotient_of_sat K0sat (fun q x hq ⟨q', hq', h⟩ =>
                ⟨q' * q, Nat.mul_pos hq' hq, by rwa [Nat.cast_mul, mul_smul]⟩)
            haveI hfree0 : Module.Free ℤ ((Fin n → ℤ) ⧸ K0sat) :=
              Module.free_of_finite_type_torsion_free'
            let b0 := Module.Free.chooseBasis ℤ ((Fin n → ℤ) ⧸ K0sat)
            have hle : K0 ≤ K0sat := fun x hx => ⟨1, Nat.one_pos, by simpa using hx⟩
            have ht0' : ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk δ_rel : (Fin n → ℤ) ⧸ K0sat)) = 0 := by
              have := congrArg (LinearMap.baseChange ℚ (Submodule.factor hle)) hrel_t0
              simpa [LinearMap.baseChange_tmul, Submodule.factor_mk] using this
            exact (Submodule.Quotient.mk_eq_zero K0sat).mp (one_tmul_eq_zero_of_basis b0 _ ht0')
          rcases hex_q with ⟨q, hq, hqmem⟩
          rcases Submodule.mem_sup.mp hqmem with ⟨δ₁, ⟨u, hu⟩, δ₂, hδ₂, hsum⟩
          rw [Submodule.mem_span_singleton] at hδ₂
          rcases hδ₂ with ⟨k0, rfl⟩
          -- Now `(v i)^(q * D) = u * (v 0)^k0 * ∏ j, (v (a j))^(q * m j)`!
          have hpow_eq : (v i : L) ^ (q * D) =
              (algebraMap Qbar L u * (v 0 : L) ^ k0) *
                ∏ j : Fin (n.totient / 2), (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ ((q : ℤ) * m j) := by
            have hlhs : laurentEval (fun j => (v j : L)) ((q : ℤ) • δ_rel) =
                (v i : L) ^ ((q * D : ℕ) : ℤ) /
                  ∏ j : Fin (n.totient / 2), (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ ((q : ℤ) * m j) := by
              have hδ_eq : (q : ℤ) • δ_rel = ((q * D : ℕ) : ℤ) • Pi.single i 1 -
                  ∑ j : Fin (n.totient / 2), ((q : ℤ) * m j) • Pi.single ⟨(a j).val, (a j).val_lt⟩ 1 := by
                simp only [δ_rel, smul_sub, smul_smul, Finset.smul_sum, Nat.cast_mul]
              rw [hδ_eq]
              have hadd_sub : ∀ a₁ a₂ : Fin n → ℤ,
                  laurentEval (fun j => (v j : L)) (a₁ - a₂) =
                    laurentEval (fun j => (v j : L)) a₁ / laurentEval (fun j => (v j : L)) a₂ := by
                intro a₁ a₂
                simp only [laurentEval, Pi.sub_apply, ← Finset.prod_div_distrib]
                exact Finset.prod_congr rfl fun j _ => zpow_sub₀ (v j).ne_zero (a₁ j) (a₂ j)
              rw [hadd_sub, laurentEval_sum_fin]
              congr 1
              · simp only [laurentEval, Pi.smul_apply, smul_eq_mul]
                rw [Finset.prod_eq_single i]
                · simp
                · intro j _ hji; simp [Pi.single_eq_of_ne hji 1]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
              · refine Finset.prod_congr rfl fun j _ => ?_
                congr 1
                simp only [laurentEval]
                rw [Finset.prod_eq_single ⟨(a j).val, (a j).val_lt⟩]
                · simp
                · intro k _ hkj; simp [Pi.single_eq_of_ne hkj 1]
                · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            have hrhs : laurentEval (fun j => (v j : L)) (δ₁ + k0 • Pi.single 0 1) =
                algebraMap Qbar L u * (v 0 : L) ^ k0 := by
              have hadd : laurentEval (fun j => (v j : L)) (δ₁ + k0 • Pi.single 0 1) =
                  laurentEval (fun j => (v j : L)) δ₁ *
                    laurentEval (fun j => (v j : L)) (k0 • Pi.single 0 1) := by
                simp only [laurentEval, Pi.add_apply, ← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun j _ => zpow_add₀ (v j).ne_zero _ _
              rw [hadd, ← hu]
              congr 1
              simp only [laurentEval, Pi.smul_apply, smul_eq_mul]
              rw [Finset.prod_eq_single 0]
              · simp
              · intro j _ hj0; simp [Pi.single_eq_of_ne hj0 1]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            rw [← hsum, hrhs] at hlhs
            have hden_ne : (∏ j : Fin (n.totient / 2),
                (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ ((q : ℤ) * m j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (v _).ne_zero
            rw [← zpow_natCast]
            exact (div_eq_iff hden_ne).mp hlhs.symm
          let posM : Fin (n.totient / 2) → ℕ := fun j => ((q : ℤ) * m j).toNat
          let negM : Fin (n.totient / 2) → ℕ := fun j => (-((q : ℤ) * m j)).toNat
          have hk0_u0 : algebraMap Qbar L (u : Qbar) * (v 0 : L) ^ k0 ∈ k₀ :=
            mul_mem (algebraMap_mem k₀ (u : Qbar))
              (zpow_mem (IntermediateField.subset_adjoin Qbar {(v 0 : L)} rfl) k0)
          let numA_val : Ln :=
            ⟨(algebraMap Qbar L (u : Qbar) * (v 0 : L) ^ k0) *
                ∏ j, (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ posM j,
              mul_mem (hk0_le_Ln hk0_u0) (prod_mem fun j _ => pow_mem (va_Ln j).2 _)⟩
          have hnumA_mem : numA_val ∈ Algebra.adjoin k₀ (Set.range va_Ln) := by
            have heq : numA_val = algebraMap k₀ Ln ⟨algebraMap Qbar L (u : Qbar) * (v 0 : L) ^ k0, hk0_u0⟩ *
                ∏ j : Fin (n.totient / 2), (va_Ln j) ^ posM j := by
              apply Subtype.ext
              simp only [numA_val, IntermediateField.coe_mul, IntermediateField.coe_pow,
                va_Ln]
              rw [SubmonoidClass.coe_finsetProd]
              rfl
            rw [heq]
            exact mul_mem (algebraMap_mem _ _)
              (prod_mem fun j _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _)
          let denA_val : Ln :=
            ⟨∏ j, (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ negM j,
              prod_mem fun j _ => pow_mem (va_Ln j).2 _⟩
          have hdenA_mem : denA_val ∈ Algebra.adjoin k₀ (Set.range va_Ln) := by
            have heq : denA_val = ∏ j : Fin (n.totient / 2), (va_Ln j) ^ negM j := by
              apply Subtype.ext
              simp only [denA_val, va_Ln]
              rw [SubmonoidClass.coe_finsetProd]
              rfl
            rw [heq]
            exact prod_mem fun j _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _
          let numA : Algebra.adjoin k₀ (Set.range va_Ln) := ⟨numA_val, hnumA_mem⟩
          let denA : Algebra.adjoin k₀ (Set.range va_Ln) := ⟨denA_val, hdenA_mem⟩
          have hdenA_ne : denA ≠ 0 := by
            intro h0
            have hv0 : (∏ j : Fin (n.totient / 2), (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ negM j) = 0 :=
              congrArg (fun z : Algebra.adjoin k₀ (Set.range va_Ln) => (z.1 : L)) h0
            exact (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (v _).ne_zero) hv0
          refine ⟨Polynomial.C denA * Polynomial.X ^ (q * D) - Polynomial.C numA, ?_, ?_⟩
          · intro h0
            have hqD_pos : 0 < q * D := Nat.mul_pos hq hD_pos
            have hc := congrArg (fun f => f.coeff (q * D)) h0
            simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ↓reduceIte, mul_one, Polynomial.coeff_C, Nat.ne_of_gt hqD_pos, sub_zero,
              Polynomial.coeff_zero] at hc
            exact hdenA_ne hc
          · apply Subtype.ext
            simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C,
              Polynomial.aeval_X_pow]
            change (∏ j, (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ negM j) * (v i : L) ^ (q * D) -
              (algebraMap Qbar L (u : Qbar) * (v 0 : L) ^ k0) *
                ∏ j, (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ posM j = 0
            rw [hpow_eq, mul_left_comm, ← Finset.prod_mul_distrib]
            have heq : ∏ j : Fin (n.totient / 2),
                (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ negM j *
                  (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ ((q : ℤ) * m j) =
                ∏ j : Fin (n.totient / 2), (v ⟨(a j).val, (a j).val_lt⟩ : L) ^ posM j := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (v _).ne_zero]
              congr 1; simp only [posM, negM]; omega
            rw [heq, sub_self]
      constructor; intro z; exact (hLn_le z.2).2
    have htb : IsTranscendenceBasis k₀ va_Ln :=
      Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k₀ va_Ln (by
        rw [Cardinal.mk_fin, Cardinal.lift_natCast]
        have hrel' : ((n.totient / 2 : ℕ) : Cardinal) ≤ Algebra.trdeg k₀ Ln := hrel_ge
        simpa [Cardinal.lift_natCast] using Cardinal.lift_le.{0}.mpr hrel')
    have hval : ∀ f : MvPolynomial (Fin (n.totient / 2)) k₀,
        ((MvPolynomial.aeval va_Ln f : Ln) : L) =
          MvPolynomial.aeval (fun j => (v ⟨(a j).val, (a j).val_lt⟩ : L)) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
      | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, IntermediateField.coe_add, h₁, h₂]
      | mul_X f₁ j h₁ =>
        rw [map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X,
          MvPolynomial.aeval_X, h₁]
    rw [algebraicIndependent_iff]
    intro f hf
    exact (algebraicIndependent_iff.mp htb.1) f (Subtype.ext (by rw [hval f, hf]; rfl))
  exact ⟨htrdeg_KA, htrdeg_Ln, ⟨φ, hφ_bij, hφ_act⟩, hBasisTransfer, hBin.1, hSat.1,
    hBin.2.1.trans hBin.2.2⟩

theorem thm_1_2_2_gamma_mtm_linear_disjointness_proved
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
        extendIdeal (vanishingIdeal k₀ Y)) := by
  have hstage : ∀ n i, (asIntermediateFieldOver (le_trans (hkA n) (hkL n))).LinearDisjoint
      (asIntermediateFieldOver (hkW i)) := by
    intro n i
    rcases hpure i with ⟨ρ, y, hy_indep, hy_adjoin⟩
    -- Step 1: `y` is algebraically independent over `K_A n` (via `LinearDisjoint`!)
    have hy_indep_KA : AlgebraicIndependent (asIntermediateFieldOver (hkA n)) y := by
      have hmon_mem : ∀ d : Fin ρ →₀ ℕ, MvPolynomial.aeval y (MvPolynomial.monomial d (1 : k₀)) ∈
          asIntermediateFieldOver (hkW i) := by
        intro d
        rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
        exact prod_mem fun j _ => pow_mem (by rw [← hy_adjoin]; exact IntermediateField.subset_adjoin k₀ _ ⟨j, rfl⟩) _
      let monW : (Fin ρ →₀ ℕ) → asIntermediateFieldOver (hkW i) := fun d =>
        ⟨MvPolynomial.aeval y (MvPolynomial.monomial d (1 : k₀)), hmon_mem d⟩
      have hli_k0 : LinearIndependent k₀ monW := by
        rw [linearIndependent_iff']
        intro s c hsum d hd
        let P : MvPolynomial (Fin ρ) k₀ := ∑ e ∈ s, MvPolynomial.monomial e (c e)
        have hP : MvPolynomial.aeval y P = 0 := by
          simp only [P, map_sum]
          have h1 := congrArg Subtype.val hsum
          simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_smul,
            IntermediateField.coe_zero] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Algebra.smul_def]
          change MvPolynomial.aeval y (MvPolynomial.monomial e (c e)) =
            algebraMap k₀ L (c e) * MvPolynomial.aeval y (MvPolynomial.monomial e (1 : k₀))
          rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul]
        have hP0 : P = 0 := (algebraicIndependent_iff.mp hy_indep) P hP
        have hcoeff : P.coeff d = 0 := by rw [hP0]; rfl
        simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          Finset.sum_ite_eq', hd, ↓reduceIte] at hcoeff
        exact hcoeff
      have hli_KA := (hdisj_A n i).linearIndependent_right hli_k0
      rw [algebraicIndependent_iff]
      intro P hP
      apply MvPolynomial.ext
      intro d
      change P.coeff d = 0
      by_contra hd0
      have hd_mem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hd0
      have hsum0 : ∑ e ∈ P.support, P.coeff e • ((asIntermediateFieldOver (hkW i)).val ∘ monW) e = 0 := by
        rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Algebra.smul_def]
        change (P.coeff e : L) * MvPolynomial.aeval y (MvPolynomial.monomial e (1 : k₀)) =
          (P.coeff e : L) * (e.prod fun j k => y j ^ k)
        rw [MvPolynomial.aeval_monomial, map_one, one_mul]
      exact hd0 ((linearIndependent_iff'.mp hli_KA) P.support (fun e => P.coeff e) hsum0 d hd_mem)
    -- Step 2: Since `L_n / K_A n` is algebraic, `trdeg_{L_n}(L_n ⊔ K_W i) = ρ`!
    let KA := asIntermediateFieldOver (hkA n)
    let Ln := asIntermediateFieldOver (le_trans (hkA n) (hkL n))
    let KW := asIntermediateFieldOver (hkW i)
    have hKA_le_Ln : KA ≤ Ln := hkL n
    have htrdeg_Ln_KW : relTrdeg (le_sup_left : Ln ≤ Ln ⊔ KW) = (ρ : Cardinal) := by
      -- Tower: `relTrdeg (KA ≤ Ln) + relTrdeg (Ln ≤ Ln ⊔ KW) = relTrdeg (KA ≤ KA ⊔ KW) + relTrdeg (KA ⊔ KW ≤ Ln ⊔ KW)`
      have hKA_Ln_zero : relTrdeg hKA_le_Ln = 0 := by
        let _ : Algebra KA Ln := (IntermediateField.inclusion hKA_le_Ln).toAlgebra
        have _ : Algebra.IsAlgebraic KA Ln := halg n
        exact trdeg_eq_zero
      have hKAW_LnW_zero : relTrdeg (sup_le_sup_right hKA_le_Ln KW) = 0 := by
        let _ : Algebra (KA ⊔ KW : IntermediateField k₀ L) (Ln ⊔ KW : IntermediateField k₀ L) :=
          (IntermediateField.inclusion (sup_le_sup_right hKA_le_Ln KW)).toAlgebra
        let _ : Algebra KA Ln := (IntermediateField.inclusion hKA_le_Ln).toAlgebra
        have halg' : Algebra.IsAlgebraic KA Ln := halg n
        have _ : Algebra.IsAlgebraic (KA ⊔ KW : IntermediateField k₀ L)
            (Ln ⊔ KW : IntermediateField k₀ L) := by
          let F_alg : IntermediateField k₀ L :=
            { carrier := { x | ∃ hx : x ∈ (Ln ⊔ KW : IntermediateField k₀ L),
                IsAlgebraic (KA ⊔ KW : IntermediateField k₀ L)
                  (⟨x, hx⟩ : (Ln ⊔ KW : IntermediateField k₀ L)) }
              mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨mul_mem ha hb, h1.mul h2⟩
              add_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨add_mem ha hb, h1.add h2⟩
              algebraMap_mem' := fun c =>
                ⟨algebraMap_mem _ c, isAlgebraic_algebraMap (algebraMap k₀ _ c)⟩
              inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨inv_mem ha, h1.inv⟩ }
          have hLn_le : Ln ≤ F_alg := by
            intro x hx
            refine ⟨(le_sup_left : Ln ≤ Ln ⊔ KW) hx, ?_⟩
            rcases halg'.isAlgebraic ⟨x, hx⟩ with ⟨p, hp0, hpeval⟩
            let φ : KA →+* (KA ⊔ KW : IntermediateField k₀ L) :=
              (IntermediateField.inclusion (le_sup_left : KA ≤ KA ⊔ KW)).toRingHom
            have hφ_inj : Function.Injective φ := IntermediateField.inclusion_injective _
            refine ⟨p.map φ, fun h0 => hp0 (Polynomial.map_injective φ hφ_inj (by rw [h0, Polynomial.map_zero])), ?_⟩
            have hev : ∀ q : Polynomial KA,
                ((Polynomial.eval₂ (algebraMap (KA ⊔ KW : IntermediateField k₀ L) (Ln ⊔ KW : IntermediateField k₀ L))
                  (⟨x, (le_sup_left : Ln ≤ Ln ⊔ KW) hx⟩ : (Ln ⊔ KW : IntermediateField k₀ L))
                  (q.map φ) : (Ln ⊔ KW : IntermediateField k₀ L)) : L) =
                ((Polynomial.eval₂ (algebraMap KA Ln) (⟨x, hx⟩ : Ln) q : Ln) : L) := by
              intro q
              rw [Polynomial.eval₂_map]
              induction q using Polynomial.induction_on' with
              | add p₁ p₂ h₁ h₂ =>
                rw [Polynomial.eval₂_add, Polynomial.eval₂_add, IntermediateField.coe_add,
                  IntermediateField.coe_add, h₁, h₂]
              | monomial m c =>
                rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial,
                  IntermediateField.coe_mul, IntermediateField.coe_mul,
                  IntermediateField.coe_pow, IntermediateField.coe_pow]
                rfl
            apply Subtype.ext
            show ((Polynomial.eval₂ (algebraMap (KA ⊔ KW : IntermediateField k₀ L) (Ln ⊔ KW : IntermediateField k₀ L))
              (⟨x, (le_sup_left : Ln ≤ Ln ⊔ KW) hx⟩ : (Ln ⊔ KW : IntermediateField k₀ L))
              (p.map φ) : (Ln ⊔ KW : IntermediateField k₀ L)) : L) = 0
            rw [hev p]
            have hp' : Polynomial.eval₂ (algebraMap KA Ln) (⟨x, hx⟩ : Ln) p = 0 := hpeval
            rw [hp']; rfl
          have hKW_le : KW ≤ F_alg := by
            intro x hx
            refine ⟨(le_sup_right : KW ≤ Ln ⊔ KW) hx,
              isAlgebraic_algebraMap (⟨x, (le_sup_right : KW ≤ KA ⊔ KW) hx⟩ : (KA ⊔ KW : IntermediateField k₀ L))⟩
          have hle := sup_le hLn_le hKW_le
          constructor; intro z; exact (hle z.2).2
        exact trdeg_eq_zero
      have hKAW_eq : relTrdeg (le_sup_left : KA ≤ KA ⊔ KW) = (ρ : Cardinal) := by
        let _ : Algebra KA (KA ⊔ KW : IntermediateField k₀ L) :=
          (IntermediateField.inclusion (le_sup_left : KA ≤ KA ⊔ KW)).toAlgebra
        have hy_mem_KW : ∀ j : Fin ρ, y j ∈ KW := fun j => by
          show y j ∈ asIntermediateFieldOver (hkW i)
          rw [← hy_adjoin]; exact IntermediateField.subset_adjoin k₀ _ ⟨j, rfl⟩
        let y_sup : Fin ρ → (KA ⊔ KW : IntermediateField k₀ L) :=
          fun j => ⟨y j, (le_sup_right : KW ≤ KA ⊔ KW) (hy_mem_KW j)⟩
        have hy_indep_sup : AlgebraicIndependent KA y_sup := by
          have hval : ∀ p : MvPolynomial (Fin ρ) KA,
              ((MvPolynomial.aeval y_sup p : (KA ⊔ KW : IntermediateField k₀ L)) : L) =
                MvPolynomial.aeval y p := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
            | add p₁ p₂ h₁ h₂ =>
              rw [map_add (MvPolynomial.aeval y_sup), map_add (MvPolynomial.aeval y),
                IntermediateField.coe_add, h₁, h₂]
            | mul_X p₁ j h₁ =>
              rw [map_mul (MvPolynomial.aeval y_sup), map_mul (MvPolynomial.aeval y),
                IntermediateField.coe_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h₁]
          rw [algebraicIndependent_iff]
          intro p hp
          exact (algebraicIndependent_iff.mp hy_indep_KA) p (by rw [← hval p, hp]; rfl)
        have hsup_alg : Algebra.IsAlgebraic (Algebra.adjoin KA (Set.range y_sup))
            (KA ⊔ KW : IntermediateField k₀ L) := by
          let F_alg : IntermediateField k₀ L :=
            { carrier := { x | ∃ hx : x ∈ (KA ⊔ KW : IntermediateField k₀ L),
                IsAlgebraic (Algebra.adjoin KA (Set.range y_sup))
                  (⟨x, hx⟩ : (KA ⊔ KW : IntermediateField k₀ L)) }
              mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨mul_mem ha hb, h1.mul h2⟩
              add_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨add_mem ha hb, h1.add h2⟩
              algebraMap_mem' := fun c =>
                ⟨algebraMap_mem _ c, isAlgebraic_algebraMap (algebraMap KA _ ⟨algebraMap k₀ L c, algebraMap_mem KA c⟩)⟩
              inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨inv_mem ha, h1.inv⟩ }
          have hKA_le : KA ≤ F_alg := fun x hx =>
            ⟨(le_sup_left : KA ≤ KA ⊔ KW) hx, isAlgebraic_algebraMap (algebraMap KA _ ⟨x, hx⟩)⟩
          have hKW_le : KW ≤ F_alg := by
            change asIntermediateFieldOver (hkW i) ≤ F_alg
            rw [← hy_adjoin, IntermediateField.adjoin_le_iff]
            rintro _ ⟨j, rfl⟩
            exact ⟨(le_sup_right : KW ≤ KA ⊔ KW) (hy_mem_KW j),
              isAlgebraic_algebraMap (⟨y_sup j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ :
                Algebra.adjoin KA (Set.range y_sup))⟩
          have hle := sup_le hKA_le hKW_le
          constructor; intro z; exact (hle z.2).2
        have htb : IsTranscendenceBasis KA y_sup :=
          hy_indep_sup.isTranscendenceBasis_iff_isAlgebraic.mpr hsup_alg
        have hcard := htb.lift_cardinalMk_eq_trdeg
        rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at hcard
        exact hcard.symm
      have htw1 := relTrdeg_add_relTrdeg hKA_le_Ln (le_sup_left : Ln ≤ Ln ⊔ KW)
      have htw2 := relTrdeg_add_relTrdeg (le_sup_left : KA ≤ KA ⊔ KW) (sup_le_sup_right hKA_le_Ln KW)
      rw [hKA_Ln_zero, zero_add] at htw1
      rw [hKAW_eq, hKAW_LnW_zero, add_zero] at htw2
      exact htw1.trans htw2.symm
    exact (thm_1_1_step4_pure_transc_linear_disjoint_proved Ln KW y hy_adjoin htrdeg_Ln_KW).2
  have hdirW' : Directed (· ≤ ·) (fun i => asIntermediateFieldOver (hkW i)) := fun i j => hdirW i j
  have hdirL' : Directed (· ≤ ·) (fun n => asIntermediateFieldOver (le_trans (hkA n) (hkL n))) :=
    fun n₁ n₂ => hdirL n₁ n₂
  have hdisj_each_n : ∀ n, (asIntermediateFieldOver (le_trans (hkA n) (hkL n))).LinearDisjoint
      (⨆ i, asIntermediateFieldOver (hkW i) : IntermediateField k₀ L) :=
    fun n => thm_1_1_directed_union_linear_disjoint_proved _ _ hdirW' (hstage n)
  have hdisj : (⨆ n, asIntermediateFieldOver (le_trans (hkA n) (hkL n)) : IntermediateField k₀ L).LinearDisjoint
      (⨆ i, asIntermediateFieldOver (hkW i) : IntermediateField k₀ L) :=
    (thm_1_1_directed_union_linear_disjoint_proved _ _ hdirL' (fun n => (hdisj_each_n n).symm)).symm
  exact ⟨hdisj,
    (thm_1_1_linear_disjoint_consequences_proved.{_, _, 0, 0, 0} _ _ hdisj).2.1,
    fun y hy => (thm_1_1_linear_disjoint_consequences_proved.{_, _, 0, 0, _} _ _ hdisj).2.2 y hy⟩

theorem ex_5_3_joint_gamma_mtm_independence_proved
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
    AlgebraicIndependent Qbar (Sum.elim (fun _ : Unit => piVal) (Sum.elim g Y)) := by
  let k₀ : IntermediateField Qbar L := IntermediateField.adjoin Qbar {piVal}
  have hjoint : AlgebraicIndependent k₀ (Sum.elim g Y) :=
    linearDisjoint_joint_algIndep L_Gamma P_MTM hdisj g Y hg_mem hY_mem hg_indep hY_indep
  have hpi_indep : AlgebraicIndependent Qbar (fun _ : Unit => (⟨piVal, IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    -- Convert `MvPolynomial Unit Qbar` to `Polynomial Qbar` via `MvPolynomial.pUnitAlgEquiv`
    let e := MvPolynomial.uniqueAlgEquiv Qbar Unit
    have hev : Polynomial.aeval piVal (e p) = 0 := by
      have hval : ∀ q : MvPolynomial Unit Qbar,
          ((MvPolynomial.aeval (fun _ : Unit => (⟨piVal, IntermediateField.subset_adjoin Qbar _ rfl⟩ : k₀)) q : k₀) : L) =
            Polynomial.aeval piVal (e q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [e]
        | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, IntermediateField.coe_add, h₁, h₂]
        | mul_X q₁ u h₁ =>
          cases u
          rw [map_mul, map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X, h₁]
          simp [e]
      rw [← hval p, hp]; rfl
    have he0 : e p = 0 := by
      by_contra hne
      exact hpi ⟨e p, hne, hev⟩
    exact e.injective (by rw [he0, map_zero])
  have hcomp := (hpi_indep.sumElim_comp hjoint).comp (Equiv.sumComm Unit (Fin s ⊕ ι))
    (Equiv.sumComm Unit (Fin s ⊕ ι)).injective
  convert hcomp using 1
  ext (u | (a | b)) <;> rfl

end RohrlichLang.Proofs
