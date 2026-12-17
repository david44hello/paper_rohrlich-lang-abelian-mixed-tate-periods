/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import RohrlichLang.Defs.Core
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section

namespace RohrlichLang.Proofs

open scoped BigOperators TensorProduct Cardinal
open RohrlichLang

/-! ### Part 1: Lemma 4.1(1) — Kubert set cardinality, integral spanning, and finrank upper bound -/

private theorem kubertSet_card_one : (kubertSet 1).card = Nat.totient 1 := by
  simp [kubertSet, Nat.totient_one]

private theorem kubertSet_card_prime_pow {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime) (hα : 1 ≤ α) :
    (kubertSet (p ^ α)).card = (p ^ α).totient := by
  have hpf : (p ^ α).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega : α ≠ 0), hp.primeFactors]
  have hfac : (p ^ α).factorization p = α := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hfilt : kubertSet (p ^ α) =
      Finset.univ.filter (fun x : Qn (p ^ α) => x.val < (p - 1) * p ^ (α - 1)) := by
    ext x
    simp only [kubertSet, Finset.mem_filter, Finset.mem_univ, true_and, hpf,
      Finset.mem_singleton, forall_eq, hfac]
    rw [Nat.mod_eq_of_lt x.val_lt]
  rw [hfilt, Nat.totient_prime_pow hp (by omega)]
  have hle : (p - 1) * p ^ (α - 1) ≤ p ^ α := by
    have hpow : p ^ α = p * p ^ (α - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ, mul_comm]
    rw [hpow]
    exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)
  have hbij : (Finset.univ.filter (fun x : Qn (p ^ α) => x.val < (p - 1) * p ^ (α - 1))).card =
      (Finset.range ((p - 1) * p ^ (α - 1))).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.mpr hx
    · intro x₁ _ x₂ _ h
      rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, h]
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k : Qn (p ^ α)), ?_, ZMod.val_natCast_of_lt (lt_of_lt_of_le hk hle)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hk hle)]
      exact hk
  rw [hbij, Finset.card_range, mul_comm]

private theorem kubertSet_card_mul_coprime {a b : ℕ} [NeZero a] [NeZero b] (hcop : a.Coprime b) :
    (kubertSet (a * b)).card = (kubertSet a).card * (kubertSet b).card := by
  have : NeZero (a * b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  have hcast_a : ∀ x : ZMod (a * b), (e x).1.val = x.val % a := by
    intro x
    have h2 : (e x).1 = (x.val : ZMod a) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]; rfl
    rw [h2, ZMod.val_natCast]
  have hcast_b : ∀ x : ZMod (a * b), (e x).2.val = x.val % b := by
    intro x
    have h2 : (e x).2 = (x.val : ZMod b) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]; rfl
    rw [h2, ZMod.val_natCast]
  have hmem : ∀ x : ZMod (a * b), x ∈ kubertSet (a * b) ↔
      (e x).1 ∈ kubertSet a ∧ (e x).2 ∈ kubertSet b := by
    intro x
    simp only [kubertSet, Finset.mem_filter, Finset.mem_univ, true_and, hcast_a, hcast_b]
    have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
      Nat.primeFactors_mul (NeZero.ne a) (NeZero.ne b)
    rw [hpf]
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
        have hnpb : ¬ (p ∣ b) := fun hpb =>
          (Nat.prime_of_mem_primeFactors hp).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        have hfac : (a * b).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (NeZero.ne a) (NeZero.ne b), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnpb, add_zero]
        have hp_dvd_a : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
        have hmod : x.val % a % p ^ a.factorization p = x.val % p ^ a.factorization p :=
          Nat.mod_mod_of_dvd x.val hp_dvd_a
        rw [hmod, ← hfac]
        exact h p (Finset.mem_union_left _ hp)
      · have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
        have hnpa : ¬ (p ∣ a) := fun hpa =>
          (Nat.prime_of_mem_primeFactors hp).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        have hfac : (a * b).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (NeZero.ne a) (NeZero.ne b), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnpa, zero_add]
        have hp_dvd_b : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
        have hmod : x.val % b % p ^ b.factorization p = x.val % p ^ b.factorization p :=
          Nat.mod_mod_of_dvd x.val hp_dvd_b
        rw [hmod, ← hfac]
        exact h p (Finset.mem_union_right _ hp)
    · rintro ⟨ha, hb⟩ p hp
      rcases Finset.mem_union.mp hp with hpa | hpb
      · have hda : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
        have hnpb : ¬ (p ∣ b) := fun hdb =>
          (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
        have hfac : (a * b).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (NeZero.ne a) (NeZero.ne b), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnpb, add_zero]
        have hmod : x.val % a % p ^ a.factorization p = x.val % p ^ a.factorization p :=
          Nat.mod_mod_of_dvd x.val (Nat.ordProj_dvd a p)
        rw [hfac, ← hmod]
        exact ha p hpa
      · have hdb : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
        have hnpa : ¬ (p ∣ a) := fun hda =>
          (Nat.prime_of_mem_primeFactors hpb).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
        have hfac : (a * b).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (NeZero.ne a) (NeZero.ne b), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hnpa, zero_add]
        have hmod : x.val % b % p ^ b.factorization p = x.val % p ^ b.factorization p :=
          Nat.mod_mod_of_dvd x.val (Nat.ordProj_dvd b p)
        rw [hfac, ← hmod]
        exact hb p hpb
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr ((hmem x).mp hx)
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, (hmem (e.symm y)).mpr ?_, e.apply_symm_apply y⟩
    simpa [e.apply_symm_apply] using Finset.mem_product.mp hy

private theorem kubertSet_card (n : ℕ) [NeZero n] : (kubertSet n).card = n.totient := by
  induction hk : n.primeFactors.card using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h1 : n = 1
    · subst h1; exact kubertSet_card_one
    · have hne0 : n ≠ 0 := NeZero.ne n
      have hne_empty : n.primeFactors.Nonempty := by
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hne0⟩⟩
      obtain ⟨p, hp_mem⟩ := hne_empty
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      set α := n.factorization p with hα_def
      have hα_pos : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by simpa [Nat.support_factorization] using hp_mem))
      set a := p ^ α
      set b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have ha_ne0 : a ≠ 0 := pow_ne_zero α hp.ne_zero
      have hb_ne0 : b ≠ 0 := by
        intro hb0; rw [hb0, mul_zero] at hn_eq; exact hne0 hn_eq
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hne0).pow_left α
      have hnp_b : ¬ (p ∣ b) := fun hpb =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) hpb)
      have hb_pf : b.primeFactors = n.primeFactors.erase p := by
        have hmul_pf : n.primeFactors = a.primeFactors ∪ b.primeFactors := by
          rw [hn_eq]; exact Nat.primeFactors_mul ha_ne0 hb_ne0
        have ha_pf : a.primeFactors = {p} := by
          rw [Nat.primeFactors_pow p (by omega : α ≠ 0), hp.primeFactors]
        have hp_not_b : p ∉ b.primeFactors := fun h => hnp_b (Nat.dvd_of_mem_primeFactors h)
        ext q
        rw [Finset.mem_erase, hmul_pf, ha_pf, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hq; exact ⟨fun hqp => hp_not_b (hqp ▸ hq), Or.inr hq⟩
        · rintro ⟨hne, rfl | hq⟩
          · exact (hne rfl).elim
          · exact hq
      have hb_card : b.primeFactors.card < k := by
        rw [hb_pf, Finset.card_erase_of_mem hp_mem, hk]
        exact Nat.pred_lt (hk ▸ Finset.card_ne_zero.mpr ⟨p, hp_mem⟩)
      have : NeZero a := ⟨ha_ne0⟩
      have : NeZero b := ⟨hb_ne0⟩
      have : NeZero (a * b) := ⟨mul_ne_zero ha_ne0 hb_ne0⟩
      have hcard_b : (kubertSet b).card = b.totient := ih b.primeFactors.card hb_card b rfl
      have hcard_a : (kubertSet a).card = a.totient := kubertSet_card_prime_pow hp hα_pos
      have hmul_card : (kubertSet (a * b)).card = (kubertSet a).card * (kubertSet b).card :=
        kubertSet_card_mul_coprime hcop
      have htot : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
      have hn_card : (kubertSet n).card = (kubertSet (a * b)).card := by
        have hcongr : ∀ {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂],
            m₁ = m₂ → (kubertSet m₁).card = (kubertSet m₂).card := by
          rintro m₁ _ _ _ rfl; rfl
        exact hcongr hn_eq
      rw [hn_card, hmul_card, hcard_a, hcard_b, ← htot, ← hn_eq]

private def badCount (n : ℕ) [NeZero n] (x : Qn n) : ℕ :=
  (n.primeFactors.filter fun p =>
    ¬ (x.val % (p ^ n.factorization p) < (p - 1) * p ^ (n.factorization p - 1))).card

private theorem badCount_le (n : ℕ) [NeZero n] (x : Qn n) : badCount n x ≤ n := by
  calc badCount n x ≤ n.primeFactors.card := Finset.card_filter_le _ _
    _ ≤ n := by
      have hsub : n.primeFactors ⊆ Finset.range (n + 1) := by
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.dvd_of_mem_primeFactors hp)))
      have h0 : 0 ∉ n.primeFactors := fun h => (Nat.prime_of_mem_primeFactors h).ne_zero rfl
      have hsub' : n.primeFactors ⊆ Finset.Ico 1 (n + 1) := by
        intro p hp
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hp),
          Finset.mem_range.mp (hsub hp)⟩
      calc n.primeFactors.card ≤ (Finset.Ico 1 (n + 1)).card := Finset.card_le_card hsub'
        _ = n := by rw [Nat.card_Ico]; omega

private theorem uzClass_dist_eq (n m : ℕ) [NeZero n] (hm : m ∣ n) (x : Qn n)
    (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), uzClass n y =
      uzClass n x := by
  have hmem : distRel n m x ∈ distSubmodule n :=
    Submodule.subset_span ⟨m, hm, x, hx, rfl⟩
  have hq0 : (distSubmodule n).mkQ (distRel n m x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  apply sub_eq_zero.mp
  simpa only [distRel, map_sub, map_sum, Submodule.mkQ_apply, uzClass] using hq0

private theorem uzClass_mem_kubert_span (n : ℕ) [NeZero n] :
    Submodule.span ℤ (uzClass n '' (kubertSet n : Set (Qn n))) = ⊤ := by
  set S := Submodule.span ℤ (uzClass n '' (kubertSet n : Set (Qn n)))
  suffices hall : ∀ x : Qn n, uzClass n x ∈ S by
    rw [eq_top_iff]
    intro u _
    refine Submodule.Quotient.induction_on _ u fun f => ?_
    refine Finsupp.induction_linear f ?_ ?_ ?_
    · exact Submodule.zero_mem S
    · intro a b ha hb
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem S ha hb
    · intro x c
      have hsingle : Finsupp.single x c = c • Finsupp.single x (1 : ℤ) := by
        ext y; simp [Finsupp.single_apply]
      rw [hsingle, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem S c (hall x)
  intro x
  induction hM : addOrderOf x * (n + 1) + badCount n x using Nat.strong_induction_on generalizing x with
  | h M ih =>
    by_cases hx : x ∈ kubertSet n
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
    · simp only [kubertSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hx
      obtain ⟨p, hp_mem, hbad⟩ := hx
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      set α := n.factorization p with hα_def
      have hα_pos : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by simpa [Nat.support_factorization] using hp_mem))
      have hne0 : n ≠ 0 := NeZero.ne n
      -- First: p ∣ addOrderOf x, so addOrderOf (p * x) < addOrderOf x
      have hord_x : addOrderOf x = n / n.gcd x.val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact ZMod.addOrderOf_coe x.val hne0
      have hnot_pa_dvd_x : ¬ (p ^ α ∣ x.val) := by
        intro hdvd
        have hmod0 : x.val % p ^ α = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hpos : 0 < (p - 1) * p ^ (α - 1) :=
          Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
        omega
      have hp_dvd_ord : p ∣ addOrderOf x := by
        rw [hord_x]
        have hg_dvd_n : n.gcd x.val ∣ n := Nat.gcd_dvd_left n x.val
        have hg_ne0 : n.gcd x.val ≠ 0 := fun h0 => hne0 (Nat.eq_zero_of_gcd_eq_zero_left h0)
        have hv_lt : (n.gcd x.val).factorization p < α := by
          by_contra hge
          have hge' : α ≤ (n.gcd x.val).factorization p := Nat.le_of_not_lt hge
          have hpa_g : p ^ α ∣ n.gcd x.val :=
            dvd_trans (pow_dvd_pow p hge') (Nat.ordProj_dvd (n.gcd x.val) p)
          exact hnot_pa_dvd_x (dvd_trans hpa_g (Nat.gcd_dvd_right n x.val))
        have hfac_div : (n / n.gcd x.val).factorization p = α - (n.gcd x.val).factorization p := by
          rw [Nat.factorization_div hg_dvd_n, Finsupp.tsub_apply]
        have hfac_pos : 1 ≤ (n / n.gcd x.val).factorization p := by omega
        simpa [pow_one] using dvd_trans (pow_dvd_pow p hfac_pos)
          (Nat.ordProj_dvd (n / n.gcd x.val) p)
      have hord_pos : 0 < addOrderOf x :=
        addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
      have hord_px : addOrderOf ((p : Qn n) * x) < addOrderOf x := by
        have hmul : (p : Qn n) * x = p • x := by simp
        rw [hmul, addOrderOf_nsmul' x hp.ne_zero]
        have hgcd : (addOrderOf x).gcd p = p := Nat.gcd_eq_right hp_dvd_ord
        rw [hgcd]
        exact Nat.div_lt_self hord_pos hp.one_lt
      -- Distribution relation at m = p, target = p * x
      set F := Finset.univ.filter (fun y : Qn n => (p : Qn n) * y = (p : Qn n) * x)
      have hdist : ∑ y ∈ F, uzClass n y = uzClass n ((p : Qn n) * x) :=
        uzClass_dist_eq n p hpd ((p : Qn n) * x) ⟨x, rfl⟩
      have hxF : x ∈ F := by simp [F]
      have hsolve : uzClass n x =
          uzClass n ((p : Qn n) * x) - ∑ y ∈ F.erase x, uzClass n y := by
        rw [← hdist, ← Finset.add_sum_erase F _ hxF]
        abel
      rw [hsolve]
      refine Submodule.sub_mem S ?_ (Submodule.sum_mem S fun y hy => ?_)
      · -- Term [p * x] has strictly smaller measure
        have hlt_M : addOrderOf ((p : Qn n) * x) * (n + 1) + badCount n ((p : Qn n) * x) < M := by
          have hb1 := badCount_le n ((p : Qn n) * x)
          rw [← hM]
          nlinarith
        exact ih _ hlt_M ((p : Qn n) * x) rfl
      · -- Every y ∈ F.erase x has addOrderOf y ≤ addOrderOf x and badCount n y < badCount n x
        have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyF : (p : Qn n) * y = (p : Qn n) * x :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
        have hord_y_le : addOrderOf y ≤ addOrderOf x := by
          rcases hp_dvd_ord with ⟨k, hk⟩
          have hzero : addOrderOf x • y = 0 := by
            have hpy : p • y = p • x := by simpa using hyF
            calc addOrderOf x • y = (p * k) • y := by rw [hk]
              _ = k • (p • y) := mul_nsmul y p k
              _ = k • (p • x) := by rw [hpy]
              _ = (p * k) • x := (mul_nsmul x p k).symm
              _ = addOrderOf x • x := by rw [← hk]
              _ = 0 := addOrderOf_nsmul_eq_zero x
          exact Nat.le_of_dvd hord_pos (addOrderOf_dvd_of_nsmul_eq_zero hzero)
        -- Analyze y - x: p * (y - x) = 0 in ZMod n, so (n / p) ∣ (y - x).val
        have hdiff_zero : (p : Qn n) * (y - x) = 0 := by rw [mul_sub, hyF, sub_self]
        have hnp_dvd : n / p ∣ (y - x).val := by
          have hn_dvd : n ∣ p * (y - x).val := by
            have hz : ((p * (y - x).val : ℕ) : Qn n) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, hdiff_zero]
            exact (ZMod.natCast_eq_zero_iff _ _).mp hz
          have hn_dvd' : p * (n / p) ∣ p * (y - x).val := by
            rwa [Nat.mul_div_cancel' hpd]
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hn_dvd'
        have hy_eq_add : y = x + (y - x) := by abel
        -- Show every prime q ≠ p keeps same coordinate mod q^β, while p becomes GOOD for y!
        have hbad_lt : badCount n y < badCount n x := by
          unfold badCount
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro q hq
            simp only [Finset.mem_filter] at hq ⊢
            refine ⟨hq.1, ?_⟩
            by_cases hqp : q = p
            · subst hqp; exact hbad
            · -- q ≠ p: q^β ∣ n / p ∣ (y - x).val, so y.val % q^β = x.val % q^β
              have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
              have hq_dvd_np : q ^ n.factorization q ∣ n / p := by
                have hq_dvd_n : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
                have hcop_qp : Nat.Coprime (q ^ n.factorization q) p :=
                  (hq_prime.coprime_iff_not_dvd.mpr fun h =>
                    hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp h)).pow_left _
                have hq_dvd_pm : q ^ n.factorization q ∣ p * (n / p) := by
                  rwa [Nat.mul_div_cancel' hpd]
                exact hcop_qp.dvd_of_dvd_mul_left hq_dvd_pm
              have hq_dvd_diff : q ^ n.factorization q ∣ (y - x).val :=
                dvd_trans hq_dvd_np hnp_dvd
              have hcast_eq : (ZMod.cast y : ZMod (q ^ n.factorization q)) =
                  (ZMod.cast x : ZMod (q ^ n.factorization q)) := by
                have hq_dvd_n : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
                let hhom := ZMod.castHom hq_dvd_n (ZMod (q ^ n.factorization q))
                have h0 : hhom (y - x) = 0 := by
                  have h1 : hhom (y - x) = ((y - x).val : ZMod (q ^ n.factorization q)) := by
                    conv_lhs => rw [← ZMod.natCast_zmod_val (y - x)]
                    exact map_natCast hhom _
                  rw [h1]
                  exact (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_diff
                rw [map_sub] at h0
                exact sub_eq_zero.mp (by simpa [hhom] using h0)
              have : NeZero (q ^ n.factorization q) := ⟨pow_ne_zero _ hq_prime.ne_zero⟩
              have hmod_eq : y.val % q ^ n.factorization q = x.val % q ^ n.factorization q := by
                have h1 : (ZMod.cast y : ZMod (q ^ n.factorization q)).val =
                    y.val % q ^ n.factorization q := by
                  have hc : (ZMod.cast y : ZMod (q ^ n.factorization q)) =
                      (y.val : ZMod (q ^ n.factorization q)) := by
                    conv_lhs => rw [← ZMod.natCast_zmod_val y]
                    exact ZMod.cast_natCast (Nat.ordProj_dvd n q) y.val
                  rw [hc, ZMod.val_natCast]
                have h2 : (ZMod.cast x : ZMod (q ^ n.factorization q)).val =
                    x.val % q ^ n.factorization q := by
                  have hc : (ZMod.cast x : ZMod (q ^ n.factorization q)) =
                      (x.val : ZMod (q ^ n.factorization q)) := by
                    conv_lhs => rw [← ZMod.natCast_zmod_val x]
                    exact ZMod.cast_natCast (Nat.ordProj_dvd n q) x.val
                  rw [hc, ZMod.val_natCast]
                rw [← h1, ← h2, hcast_eq]
              rw [← hmod_eq]
              exact hq.2
          · -- Show p is NOT bad for y (it IS bad for x), so the sets differ!
            intro hEq
            have hp_in_y : p ∈ n.primeFactors.filter fun q =>
                ¬ (y.val % q ^ n.factorization q < (q - 1) * q ^ (n.factorization q - 1)) := by
              rw [hEq]
              exact Finset.mem_filter.mpr ⟨hp_mem, hbad⟩
            have hbad_y : ¬ (y.val % p ^ α < (p - 1) * p ^ (α - 1)) :=
              (Finset.mem_filter.mp hp_in_y).2
            -- Both x and y have top base-p digit p - 1 AND same lower digits mod p^(α - 1),
            -- hence y.val ≡ x.val (mod p^α)! Combined with (n / p^α) ∣ (y - x), this forces y = x!
            have hp_sub_dvd_np : p ^ (α - 1) ∣ n / p := by
              have hpa : p ^ α ∣ n := Nat.ordProj_dvd n p
              have h1 : p * p ^ (α - 1) ∣ p * (n / p) := by
                rw [Nat.mul_div_cancel' hpd]
                have hpow : p * p ^ (α - 1) = p ^ α := by
                  conv_rhs => rw [← Nat.sub_add_cancel hα_pos, pow_succ, mul_comm]
                rwa [hpow]
              exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            have hp_sub_dvd_diff : p ^ (α - 1) ∣ (y - x).val :=
              dvd_trans hp_sub_dvd_np hnp_dvd
            have hpa_eq : p ^ α = p * p ^ (α - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hα_pos, pow_succ, mul_comm]
            have hx_lo : (p - 1) * p ^ (α - 1) ≤ x.val % p ^ α := Nat.le_of_not_lt hbad
            have hy_lo : (p - 1) * p ^ (α - 1) ≤ y.val % p ^ α := Nat.le_of_not_lt hbad_y
            have hx_hi : x.val % p ^ α < p ^ α := Nat.mod_lt _ (pow_pos hp.pos α)
            have hy_hi : y.val % p ^ α < p ^ α := Nat.mod_lt _ (pow_pos hp.pos α)
            -- Modulo p^(α - 1), y.val % p^(α - 1) = x.val % p^(α - 1)
            have hmod_low : y.val % p ^ (α - 1) = x.val % p ^ (α - 1) := by
              have hdvd_n : p ^ (α - 1) ∣ n := dvd_trans hp_sub_dvd_np (Nat.div_dvd_of_dvd hpd)
              let hhom := ZMod.castHom hdvd_n (ZMod (p ^ (α - 1)))
              have h0 : hhom (y - x) = 0 := by
                have h1 : hhom (y - x) = ((y - x).val : ZMod (p ^ (α - 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val (y - x)]
                  exact map_natCast hhom _
                rw [h1]
                exact (ZMod.natCast_eq_zero_iff _ _).mpr hp_sub_dvd_diff
              rw [map_sub] at h0
              have hcast_eq : (ZMod.cast y : ZMod (p ^ (α - 1))) =
                  (ZMod.cast x : ZMod (p ^ (α - 1))) := sub_eq_zero.mp (by simpa [hhom] using h0)
              have : NeZero (p ^ (α - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
              have h1 : (ZMod.cast y : ZMod (p ^ (α - 1))).val = y.val % p ^ (α - 1) := by
                have hc : (ZMod.cast y : ZMod (p ^ (α - 1))) =
                    (y.val : ZMod (p ^ (α - 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y]
                  exact ZMod.cast_natCast hdvd_n y.val
                rw [hc, ZMod.val_natCast]
              have h2 : (ZMod.cast x : ZMod (p ^ (α - 1))).val = x.val % p ^ (α - 1) := by
                have hc : (ZMod.cast x : ZMod (p ^ (α - 1))) =
                    (x.val : ZMod (p ^ (α - 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val x]
                  exact ZMod.cast_natCast hdvd_n x.val
                rw [hc, ZMod.val_natCast]
              rw [← h1, ← h2, hcast_eq]
            have hrem_x : x.val % p ^ α - (p - 1) * p ^ (α - 1) = x.val % p ^ (α - 1) := by
              have hdiv_pow : p ^ (α - 1) ∣ p ^ α := ⟨p, by rw [hpa_eq, mul_comm]⟩
              have h1 : (x.val % p ^ α) % p ^ (α - 1) = x.val % p ^ (α - 1) :=
                Nat.mod_mod_of_dvd x.val hdiv_pow
              have h2 : x.val % p ^ α =
                  (p - 1) * p ^ (α - 1) + (x.val % p ^ α - (p - 1) * p ^ (α - 1)) := by omega
              have hlt_rem : x.val % p ^ α - (p - 1) * p ^ (α - 1) < p ^ (α - 1) := by
                have hstep : p * p ^ (α - 1) = (p - 1) * p ^ (α - 1) + p ^ (α - 1) := by
                  calc p * p ^ (α - 1) = ((p - 1) + 1) * p ^ (α - 1) := by
                        rw [Nat.sub_add_cancel hp.one_lt.le]
                    _ = (p - 1) * p ^ (α - 1) + p ^ (α - 1) := by rw [add_mul, one_mul]
                omega
              have hmod_step := congrArg (· % p ^ (α - 1)) h2
              rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_rem] at hmod_step
              exact hmod_step.symm
            have hrem_y : y.val % p ^ α - (p - 1) * p ^ (α - 1) = y.val % p ^ (α - 1) := by
              have hdiv_pow : p ^ (α - 1) ∣ p ^ α := ⟨p, by rw [hpa_eq, mul_comm]⟩
              have h1 : (y.val % p ^ α) % p ^ (α - 1) = y.val % p ^ (α - 1) :=
                Nat.mod_mod_of_dvd y.val hdiv_pow
              have h2 : y.val % p ^ α =
                  (p - 1) * p ^ (α - 1) + (y.val % p ^ α - (p - 1) * p ^ (α - 1)) := by omega
              have hlt_rem : y.val % p ^ α - (p - 1) * p ^ (α - 1) < p ^ (α - 1) := by
                have hstep : p * p ^ (α - 1) = (p - 1) * p ^ (α - 1) + p ^ (α - 1) := by
                  calc p * p ^ (α - 1) = ((p - 1) + 1) * p ^ (α - 1) := by
                        rw [Nat.sub_add_cancel hp.one_lt.le]
                    _ = (p - 1) * p ^ (α - 1) + p ^ (α - 1) := by rw [add_mul, one_mul]
                omega
              have hmod_step := congrArg (· % p ^ (α - 1)) h2
              rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_rem] at hmod_step
              exact hmod_step.symm
            have hmod_pa : y.val % p ^ α = x.val % p ^ α := by omega
            have hpa_dvd_diff : p ^ α ∣ (y - x).val := by
              have hdvd_n : p ^ α ∣ n := Nat.ordProj_dvd n p
              have hhom := ZMod.castHom hdvd_n (ZMod (p ^ α))
              have hcast_eq : (y.val : ZMod (p ^ α)) = (x.val : ZMod (p ^ α)) := by
                rw [ZMod.natCast_eq_natCast_iff', hmod_pa]
              have h0 : hhom (y - x) = 0 := by
                rw [map_sub]
                have hyc : hhom y = (y.val : ZMod (p ^ α)) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val y]
                  exact map_natCast hhom _
                have hxc : hhom x = (x.val : ZMod (p ^ α)) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val x]
                  exact map_natCast hhom _
                rw [hyc, hxc, hcast_eq, sub_self]
              have h1 : hhom (y - x) = ((y - x).val : ZMod (p ^ α)) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val (y - x)]
                exact map_natCast hhom _
              rw [h1] at h0
              exact (ZMod.natCast_eq_zero_iff _ _).mp h0
            have hrest_dvd : n / p ^ α ∣ (y - x).val := by
              have hdiv_dvd : n / p ^ α ∣ n / p := by
                have hpa : p ^ α ∣ n := Nat.ordProj_dvd n p
                have heq : n / p = p ^ (α - 1) * (n / p ^ α) := by
                  apply Nat.eq_of_mul_eq_mul_left hp.pos
                  rw [Nat.mul_div_cancel' hpd, ← mul_assoc]
                  have hpow : p * p ^ (α - 1) = p ^ α := by
                    conv_rhs => rw [← Nat.sub_add_cancel hα_pos, pow_succ, mul_comm]
                  rw [hpow, Nat.mul_div_cancel' hpa]
                exact ⟨p ^ (α - 1), by rw [heq, mul_comm]⟩
              exact dvd_trans hdiv_dvd hnp_dvd
            have hcop_rest : (p ^ α).Coprime (n / p ^ α) := (Nat.coprime_ordCompl hp hne0).pow_left α
            have hn_dvd_diff : n ∣ (y - x).val := by
              have hmul_dvd := hcop_rest.mul_dvd_of_dvd_of_dvd hpa_dvd_diff hrest_dvd
              rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd n p)] at hmul_dvd
            have hdiff0 : y - x = 0 := by
              rw [← ZMod.natCast_zmod_val (y - x)]
              exact (ZMod.natCast_eq_zero_iff _ _).mpr hn_dvd_diff
            exact hy_ne (sub_eq_zero.mp hdiff0)
        have hlt_M : addOrderOf y * (n + 1) + badCount n y < M := by
          rw [← hM]
          nlinarith
        exact ih _ hlt_M y rfl

private theorem uqClass_mem_kubert_span (n : ℕ) [NeZero n] :
    Submodule.span ℚ (uqClass n '' (kubertSet n : Set (Qn n))) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  refine TensorProduct.inductionOn (motive := fun w =>
      w ∈ Submodule.span ℚ (uqClass n '' (kubertSet n : Set (Qn n)))) w ?_ ?_
  · intro q u
    have hu : u ∈ Submodule.span ℤ (uzClass n '' (kubertSet n : Set (Qn n))) := by
      rw [uzClass_mem_kubert_span n]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, rfl⟩
      have h1 : q ⊗ₜ[ℤ] uzClass n x = q • uqClass n x := by
        simp [uqClass, TensorProduct.smul_tmul']
      rw [h1]
      exact Submodule.smul_mem _ q (Submodule.subset_span ⟨x, hx, rfl⟩)
    · simp
    · intro a b _ _ ha hb
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have h1 : q ⊗ₜ[ℤ] (c • a) = (c : ℚ) • (q ⊗ₜ[ℤ] a) := by
        rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul ℚ]
      rw [h1]
      exact Submodule.smul_mem _ _ ha
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem lem_4_1_1_kubert_span_proved
    (n : ℕ) [NeZero n] (_hn : 3 ≤ n) :
    (kubertSet n).card = n.totient ∧
    Submodule.span ℤ (uzClass n '' (kubertSet n : Set (Qn n))) = ⊤ ∧
    Module.finrank ℚ (UQ n) ≤ n.totient := by
  have hcard := kubertSet_card n
  have hspanZ := uzClass_mem_kubert_span n
  have hspanQ := uqClass_mem_kubert_span n
  have hfin : Module.finrank ℚ (UQ n) ≤ n.totient := by
    let f : (kubertSet n → ℚ) →ₗ[ℚ] UQ n :=
      Fintype.linearCombination ℚ (fun x : kubertSet n => uqClass n x.1)
    have hsurj : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      have hrange : Set.range (fun x : kubertSet n => uqClass n x.1) =
          uqClass n '' (kubertSet n : Set (Qn n)) := by
        ext v; simp
      rw [hrange, hspanQ]
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa [Module.finrank_pi, Fintype.card_coe, hcard] using hle
  exact ⟨hcard, hspanZ, hfin⟩

/-! ### Part 2: Lemma 4.1(2a) — Even and odd distribution relations -/

private theorem zmod_fiber_bij_unit {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) (m : ℕ) (x : Qn n)
    {M : Type*} [AddCommMonoid M] (f : Qn n → M) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), f ((a : ZMod n) * y) =
      ∑ y' ∈ Finset.univ.filter (fun y' : Qn n => (m : Qn n) * y' = (a : ZMod n) * x), f y' := by
  refine Finset.sum_bij (fun y _ => (a : ZMod n) * y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [mul_left_comm, hy]
  · intro y₁ _ y₂ _ h
    exact a.isUnit.mul_left_cancel h
  · intro y' hy'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    refine ⟨(a⁻¹ : (ZMod n)ˣ) * y', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := congrArg (fun z : ZMod n => (a⁻¹ : (ZMod n)ˣ) * z) hy'
      simpa [mul_left_comm, ← mul_assoc, ← Units.val_mul] using this
    · simp [← mul_assoc, ← Units.val_mul]
  · intro _ _; rfl

private theorem zmod_fiber_explicit {n m : ℕ} [NeZero n] (hm : m ∣ n) (hm_pos : 0 < m)
    {x : Qn n} (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    m ∣ x.val ∧
    Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x) =
      (Finset.range m).image (fun k => ((x.val / m + k * (n / m) : ℕ) : Qn n)) := by
  have hm_dvd_x : m ∣ x.val := by
    rcases hx with ⟨y, hy⟩
    have hz : ((m * y.val : ℕ) : Qn n) = (x.val : Qn n) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hy]
    have hmod : (m * y.val) % n = x.val := by
      have := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt x.val_lt] at this
    rw [← hmod]
    exact (Nat.dvd_mod_iff hm).mpr (dvd_mul_right m y.val)
  set r := x.val / m
  set q := n / m
  have hmq : m * q = n := Nat.mul_div_cancel' hm
  have hmr : m * r = x.val := Nat.mul_div_cancel' hm_dvd_x
  have hr_lt : r < q := by
    have hlt : m * r < m * q := by rw [hmr, hmq]; exact x.val_lt
    exact (Nat.mul_lt_mul_left hm_pos).mp hlt
  refine ⟨hm_dvd_x, ?_⟩
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hy
    have hz : ((m * y.val : ℕ) : Qn n) = ((m * r : ℕ) : Qn n) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hmr, ZMod.natCast_zmod_val, hy]
    have hdiff : (m : Qn n) * (y - (r : Qn n)) = 0 := by
      rw [mul_sub, hy]
      have : (m : Qn n) * (r : Qn n) = x := by
        rw [← Nat.cast_mul, hmr, ZMod.natCast_zmod_val]
      rw [this, sub_self]
    have hq_dvd_diff : q ∣ (y - (r : Qn n)).val := by
      have hn_dvd : n ∣ m * (y - (r : Qn n)).val := by
        have h0 : ((m * (y - (r : Qn n)).val : ℕ) : Qn n) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, hdiff]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hn_dvd' : m * q ∣ m * (y - (r : Qn n)).val := by rwa [hmq]
      exact (Nat.mul_dvd_mul_iff_left hm_pos).mp hn_dvd'
    rcases hq_dvd_diff with ⟨k, hk⟩
    have hk_lt : k < m := by
      have hlt : q * k < q * m := by
        rw [← hk, mul_comm q m, hmq]
        exact (y - (r : Qn n)).val_lt
      have hq_pos : 0 < q := by
        have := Nat.pos_of_ne_zero (NeZero.ne n)
        nlinarith
      exact (Nat.mul_lt_mul_left hq_pos).mp hlt
    refine ⟨k, hk_lt, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul, mul_comm (k : Qn n) (q : Qn n), ← Nat.cast_mul, ← hk,
      ZMod.natCast_zmod_val]
    abel
  · rintro ⟨k, _, rfl⟩
    rw [Nat.cast_add, mul_add, ← Nat.cast_mul, hmr, ZMod.natCast_zmod_val,
      ← Nat.cast_mul, ← mul_assoc, mul_comm m k, mul_assoc, hmq, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero]

private theorem norm_one_sub_exp_two_pi_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * θ)‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have h1 : (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * θ) =
      Complex.exp (Real.pi * Complex.I * θ) *
        (Complex.exp (-(Real.pi * Complex.I * θ)) - Complex.exp (Real.pi * Complex.I * θ)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Real.pi * Complex.I * θ + -(Real.pi * Complex.I * θ) = 0 := by ring
    have hb : Real.pi * Complex.I * θ + Real.pi * Complex.I * θ =
        2 * Real.pi * Complex.I * θ := by ring
    rw [ha, hb, Complex.exp_zero]
  have h2 : Complex.exp (-(Real.pi * Complex.I * θ)) - Complex.exp (Real.pi * Complex.I * θ) =
      -2 * Complex.I * Complex.sin (Real.pi * θ) := by
    rw [Complex.sin]
    have ha : (Real.pi * θ : ℂ) * Complex.I = Real.pi * Complex.I * θ := by ring
    have hb : -((Real.pi * θ : ℂ)) * Complex.I = -(Real.pi * Complex.I * θ) := by ring
    rw [ha, hb]
    have hI : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hI]
    linear_combination (Complex.exp (-(Real.pi * Complex.I * θ)) -
      Complex.exp (Real.pi * Complex.I * θ)) * Complex.I_sq
  rw [h1, h2, norm_mul]
  have hnorm_exp : ‖Complex.exp (Real.pi * Complex.I * θ)‖ = 1 := by
    have : Real.pi * Complex.I * θ = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_mul, norm_mul, norm_mul]
  have hsin : Complex.sin (Real.pi * θ) = ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsin, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  norm_num

private theorem prod_X_sub_pow_primRoot {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    (Polynomial.X ^ m - 1 : Polynomial ℂ) =
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
  rw [Polynomial.X_pow_sub_one_eq_prod hm hζ]
  symm
  refine Finset.prod_bij (fun k _ => ζ ^ k) ?_ ?_ ?_ ?_
  · intro k _
    rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro k₁ hk₁ k₂ hk₂ h
    exact hζ.injOn_pow hk₁ hk₂ h
  · intro μ hμ
    rw [Polynomial.mem_nthRootsFinset hm] at hμ
    have : NeZero m := ⟨ne_of_gt hm⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨k, Finset.mem_range.mpr hk_lt, hk_eq⟩
  · intro _ _; rfl

private theorem prod_two_abs_sin_div' (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ∏ k ∈ Finset.range m, (2 * |Real.sin (Real.pi * ((t + k) / m))|) =
      2 * |Real.sin (Real.pi * t)| := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (ne_of_gt hm)
  let w : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * t / m))
  have hpoly := prod_X_sub_pow_primRoot hm hζ
  have heval := congrArg (Polynomial.eval w) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at heval
  have hnorm := congrArg (fun z : ℂ => ‖z‖) heval
  rw [norm_prod] at hnorm
  have hwm : ‖w ^ m - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have hpow : w ^ m = Complex.exp (-(2 * Real.pi * Complex.I * t)) := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      congr 1
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
      field_simp [hm_ne]
    rw [hpow]
    have h1 : Complex.exp (-(2 * Real.pi * Complex.I * t)) - 1 =
        Complex.exp (-(2 * Real.pi * Complex.I * t)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * t)) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [h1, norm_mul]
    have hne1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * t))‖ = 1 := by
      have : -(2 * Real.pi * Complex.I * t) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hne1, one_mul, norm_one_sub_exp_two_pi_I]
  have hterm : ∀ k ∈ Finset.range m,
      ‖w - ζ ^ k‖ = 2 * |Real.sin (Real.pi * ((t + (k : ℝ)) / (m : ℝ)))| := by
    intro k _
    have hζk : ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * k / m) := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    rw [hζk]
    have h1 : w - Complex.exp (2 * Real.pi * Complex.I * k / m) =
        w * (1 - Complex.exp (2 * Real.pi * Complex.I * ((t + (k : ℝ)) / (m : ℝ)))) := by
      rw [mul_sub, mul_one]
      congr 1
      dsimp [w]
      rw [← Complex.exp_add]
      congr 1
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
      push_cast
      field_simp [hm_ne]
      ring
    rw [h1, norm_mul]
    have hnw : ‖w‖ = 1 := by
      dsimp [w]
      have : -(2 * Real.pi * Complex.I * t / (m : ℂ)) =
          ((-(2 * Real.pi * t / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have harg : (2 * Real.pi * Complex.I * ((t + (k : ℝ)) / (m : ℝ)) : ℂ) =
        2 * Real.pi * Complex.I * (((t + (k : ℝ)) / (m : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnw, one_mul, harg, norm_one_sub_exp_two_pi_I]
  rw [hwm, Finset.prod_congr rfl hterm] at hnorm
  exact hnorm.symm

private theorem logSinFn_even (n : ℕ) [NeZero n] (a : (ZMod n)ˣ) (x : Qn n) :
    logSinFn n a (-x) = logSinFn n a x := by
  unfold logSinFn
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [if_neg hnx, if_neg hx]
    congr 2
    have hax : (a : ZMod n) * x ≠ 0 := by
      intro h0
      exact hx (a.isUnit.mul_left_cancel (by simpa using h0))
    have hlt := ((a : ZMod n) * x).val_lt
    have hneg_val : ((a : ZMod n) * -x).val = n - ((a : ZMod n) * x).val := by
      rw [mul_neg, ZMod.neg_val']
      have hpos : 0 < ((a : ZMod n) * x).val :=
        Nat.pos_of_ne_zero fun h0 => hax ((ZMod.val_eq_zero _).mp h0)
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg_val, Nat.cast_sub (le_of_lt hlt)]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have harg : Real.pi * ((n : ℝ) - (((a : ZMod n) * x).val : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (((a : ZMod n) * x).val : ℝ) / (n : ℝ) := by
      field_simp [hn_ne]
    rw [harg, Real.sin_pi_sub]

private theorem logSinFn_dist_nonzero (n m : ℕ) [NeZero n] (hm : m ∣ n)
    (a : (ZMod n)ˣ) (x : Qn n) (hx0 : x ≠ 0) (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), logSinFn n a y =
      logSinFn n a x := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hm; exact NeZero.ne n (zero_dvd_iff.mp hm)
  have hax0 : (a : ZMod n) * x ≠ 0 := fun h0 =>
    hx0 (a.isUnit.mul_left_cancel (by simpa using h0))
  have hax_ex : ∃ y' : Qn n, (m : Qn n) * y' = (a : ZMod n) * x := by
    rcases hx with ⟨y, hy⟩
    exact ⟨(a : ZMod n) * y, by rw [mul_left_comm, hy]⟩
  have htrans :
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), logSinFn n a y =
      ∑ y' ∈ Finset.univ.filter (fun y' : Qn n => (m : Qn n) * y' = (a : ZMod n) * x),
        logSinFn n 1 y' := by
    have hfun : ∀ y : Qn n, logSinFn n a y = logSinFn n 1 ((a : ZMod n) * y) := by
      intro y
      unfold logSinFn
      by_cases hy : y = 0
      · simp [hy]
      · have hay : (a : ZMod n) * y ≠ 0 := fun h0 =>
          hy (a.isUnit.mul_left_cancel (by simpa using h0))
        simp [hy, hay]
    simp_rw [hfun]
    exact zmod_fiber_bij_unit a m x (logSinFn n 1)
  have hfun_x : logSinFn n a x = logSinFn n 1 ((a : ZMod n) * x) := by
    unfold logSinFn; simp [hx0, hax0]
  rw [htrans, hfun_x]
  generalize (a : ZMod n) * x = z at hax0 hax_ex
  obtain ⟨hm_dvd_z, hfib⟩ := zmod_fiber_explicit hm hm_pos hax_ex
  set r := z.val / m
  set q := n / m
  have hmq : m * q = n := Nat.mul_div_cancel' hm
  have hmr : m * r = z.val := Nat.mul_div_cancel' hm_dvd_z
  have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hax0 ((ZMod.val_eq_zero _).mp h0)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmr; omega
  have hr_lt : r < q := by
    have hlt : m * r < m * q := by rw [hmr, hmq]; exact z.val_lt
    exact (Nat.mul_lt_mul_left hm_pos).mp hlt
  have hlt_n : ∀ k ∈ Finset.range m, r + k * q < n := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hle : k * q + q ≤ m * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hk'
    linarith [hmq, hr_lt]
  rw [hfib, Finset.sum_image]
  · have hterm : ∀ k ∈ Finset.range m,
        logSinFn n 1 ((r + k * q : ℕ) : Qn n) =
          Real.log (2 * |Real.sin (Real.pi * (((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ)))|) := by
      intro k hk
      have hpos_k : 0 < r + k * q := Nat.add_pos_left hr_pos _
      have hlt_k : r + k * q < n := hlt_n k hk
      have hne_z : ((r + k * q : ℕ) : Qn n) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hlt_k, ZMod.val_zero] at this
        omega
      unfold logSinFn
      rw [if_neg hne_z]
      simp only [Units.val_one, one_mul, ZMod.val_natCast_of_lt hlt_k]
      congr 3
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      have hn_eq : (n : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hmq.symm
      rw [hn_eq]
      push_cast
      field_simp [hq_ne, hm_ne]
    rw [Finset.sum_congr rfl hterm]
    have hpos_each : ∀ k ∈ Finset.range m,
        2 * |Real.sin (Real.pi * (((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ)))| ≠ 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hq_nat : 0 < q := by omega
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_nat
      have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hr_pos' : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      have harg_pos : 0 < Real.pi * (((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ)) := by
        positivity
      have harg_lt : Real.pi * (((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ)) < Real.pi := by
        have h1 : (r : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt)
        have h2 : (r : ℝ) / (q : ℝ) + (k : ℝ) < (m : ℝ) := by
          have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk'
          linarith
        have h3 : ((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ) < 1 := (div_lt_one hm_pos').mpr h2
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (Real.pi * (((r : ℝ) / (q : ℝ) + (k : ℝ)) / (m : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      positivity
    rw [← Real.log_prod hpos_each, prod_two_abs_sin_div' m hm_pos ((r : ℝ) / (q : ℝ))]
    unfold logSinFn
    rw [if_neg hax0]
    simp only [Units.val_one, one_mul]
    congr 3
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
    have hn_eq : (n : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hmq.symm
    have hz_eq : (z.val : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hmr.symm
    rw [hn_eq, hz_eq]
    field_simp [hq_ne, hm_ne]
  · intro k₁ hk₁ k₂ hk₂ heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt_n k₁ hk₁), ZMod.val_natCast_of_lt (hlt_n k₂ hk₂)] at hval
    have hq_pos : 0 < q := by omega
    have hmul : k₁ * q = k₂ * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul

private theorem oddBernoulliDist_odd (n : ℕ) [NeZero n] (a : (ZMod n)ˣ) (x : Qn n) :
    oddBernoulliDist n a (-x) = -oddBernoulliDist n a x := by
  unfold oddBernoulliDist bernoulli1 fracPart
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [if_neg hnx, if_neg hx]
    have hax : (a : ZMod n) * x ≠ 0 := fun h0 =>
      hx (a.isUnit.mul_left_cancel (by simpa using h0))
    have hlt := ((a : ZMod n) * x).val_lt
    have hneg_val : ((a : ZMod n) * -x).val = n - ((a : ZMod n) * x).val := by
      rw [mul_neg, ZMod.neg_val']
      have hpos : 0 < ((a : ZMod n) * x).val :=
        Nat.pos_of_ne_zero fun h0 => hax ((ZMod.val_eq_zero _).mp h0)
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg_val, Nat.cast_sub (le_of_lt hlt)]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn_ne]
    ring

private theorem oddBernoulliDist_dist (n m : ℕ) [NeZero n] (hm : m ∣ n)
    (a : (ZMod n)ˣ) (x : Qn n) (hx : ∃ y : Qn n, (m : Qn n) * y = x) :
    ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), oddBernoulliDist n a y =
      oddBernoulliDist n a x := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hm; exact NeZero.ne n (zero_dvd_iff.mp hm)
  by_cases hx0 : x = 0
  · subst hx0
    have hsum_neg :
        ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0), oddBernoulliDist n a y =
        -(∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0), oddBernoulliDist n a y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [mul_neg, hy, neg_zero]
      · intro y₁ _ y₂ _ h; exact neg_inj.mp h
      · intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [mul_neg, hy, neg_zero]
      · intro y _; rw [oddBernoulliDist_odd, neg_neg]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0),
        oddBernoulliDist n a y = 0 := by linarith
    rw [h0]; simp [oddBernoulliDist]
  · have hax0 : (a : ZMod n) * x ≠ 0 := fun h0 =>
      hx0 (a.isUnit.mul_left_cancel (by simpa using h0))
    have hax_ex : ∃ y' : Qn n, (m : Qn n) * y' = (a : ZMod n) * x := by
      rcases hx with ⟨y, hy⟩
      exact ⟨(a : ZMod n) * y, by rw [mul_left_comm, hy]⟩
    have htrans :
        ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), oddBernoulliDist n a y =
        ∑ y' ∈ Finset.univ.filter (fun y' : Qn n => (m : Qn n) * y' = (a : ZMod n) * x),
          oddBernoulliDist n 1 y' := by
      have hfun : ∀ y : Qn n, oddBernoulliDist n a y = oddBernoulliDist n 1 ((a : ZMod n) * y) := by
        intro y; unfold oddBernoulliDist
        by_cases hy : y = 0
        · simp [hy]
        · have hay : (a : ZMod n) * y ≠ 0 := fun h0 =>
            hy (a.isUnit.mul_left_cancel (by simpa using h0))
          simp [hy, hay]
      simp_rw [hfun]
      exact zmod_fiber_bij_unit a m x (oddBernoulliDist n 1)
    have hfun_x : oddBernoulliDist n a x = oddBernoulliDist n 1 ((a : ZMod n) * x) := by
      unfold oddBernoulliDist; simp [hx0, hax0]
    rw [htrans, hfun_x]
    generalize (a : ZMod n) * x = z at hax0 hax_ex
    obtain ⟨hm_dvd_z, hfib⟩ := zmod_fiber_explicit hm hm_pos hax_ex
    set r := z.val / m
    set q := n / m
    have hmq : m * q = n := Nat.mul_div_cancel' hm
    have hmr : m * r = z.val := Nat.mul_div_cancel' hm_dvd_z
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hax0 ((ZMod.val_eq_zero _).mp h0)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmr; omega
    have hr_lt : r < q := by
      have hlt : m * r < m * q := by rw [hmr, hmq]; exact z.val_lt
      exact (Nat.mul_lt_mul_left hm_pos).mp hlt
    have hlt_n : ∀ k ∈ Finset.range m, r + k * q < n := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hle : k * q + q ≤ m * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hk'
      linarith [hmq, hr_lt]
    rw [hfib, Finset.sum_image]
    · have hterm : ∀ k ∈ Finset.range m,
          oddBernoulliDist n 1 ((r + k * q : ℕ) : Qn n) =
            ((r : ℚ) + (k : ℚ) * (q : ℚ)) / (n : ℚ) - 1 / 2 := by
        intro k hk
        have hlt_k : r + k * q < n := hlt_n k hk
        have hne_z : ((r + k * q : ℕ) : Qn n) ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hlt_k, ZMod.val_zero] at this
          have := Nat.add_pos_left hr_pos (k * q)
          omega
        unfold oddBernoulliDist bernoulli1 fracPart
        rw [if_neg hne_z]
        simp only [Units.val_one, one_mul, ZMod.val_natCast_of_lt hlt_k]
        push_cast; rfl
      rw [Finset.sum_congr rfl hterm]
      have hsum_k : (∑ k ∈ Finset.range m, (k : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
        have hnat : 2 * ∑ k ∈ Finset.range m, k = m * (m - 1) := by
          simpa [mul_comm] using Finset.sum_range_id_mul_two m
        have hq' : (2 : ℚ) * (∑ k ∈ Finset.range m, (k : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) := by
          have := congrArg (fun a : ℕ => (a : ℚ)) hnat
          simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
            Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (ne_of_gt hm_pos)), Nat.cast_one] at this
          exact this
        linarith
      have hsum_eval : ∑ k ∈ Finset.range m, (((r : ℚ) + (k : ℚ) * (q : ℚ)) / (n : ℚ) - 1 / 2) =
          (m : ℚ) * (r : ℚ) / (n : ℚ) + (q : ℚ) / (n : ℚ) * (∑ k ∈ Finset.range m, (k : ℚ)) -
            (m : ℚ) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsplit : ∀ k ∈ Finset.range m,
            ((r : ℚ) + (k : ℚ) * (q : ℚ)) / (n : ℚ) =
              (r : ℚ) / (n : ℚ) + (q : ℚ) / (n : ℚ) * (k : ℚ) := by
          intro k _; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hsum_eval, hsum_k]
      unfold oddBernoulliDist bernoulli1 fracPart
      rw [if_neg hax0]
      simp only [Units.val_one, one_mul]
      have hn_eq : (n : ℚ) = (m : ℚ) * (q : ℚ) := by exact_mod_cast hmq.symm
      have hz_eq : (z.val : ℚ) = (m : ℚ) * (r : ℚ) := by exact_mod_cast hmr.symm
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hz_eq, hn_eq]
      field_simp [hm_ne, hq_ne]
      ring
    · intro k₁ hk₁ k₂ hk₂ heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hlt_n k₁ hk₁), ZMod.val_natCast_of_lt (hlt_n k₂ hk₂)] at hval
      have hq_pos : 0 < q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos (by omega)

theorem lem_4_1_2_even_odd_distributions_proved
    (n : ℕ) [NeZero n] (_hn : 3 ≤ n) :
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
        oddBernoulliDist n a x) := by
  refine ⟨?_, ?_, ?_, ?_, oddBernoulliDist_odd n, fun a m hm x hx => oddBernoulliDist_dist n m hm a x hx⟩
  · intro x; unfold evenIndicatorDist; by_cases hx : x = 0 <;> simp [hx]
  · intro m _ x _
    unfold evenIndicatorDist
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl, Finset.sum_ite_eq']
      simp
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy0 : y ≠ 0 := by
        intro h0; subst h0
        have := (Finset.mem_filter.mp hy).2
        rw [mul_zero] at this
        exact hx this.symm
      rw [if_neg hy0]
  · intro a x
    unfold evenLogSinDiff
    rw [logSinFn_even n a x, logSinFn_even n 1 x]
  · intro a m hm x hx
    unfold evenLogSinDiff
    simp_rw [Complex.ofReal_sub, Finset.sum_sub_distrib, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub]
    congr 1
    by_cases hx0 : x = 0
    · subst hx0
      have heq : ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0), logSinFn n a y =
          ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0), logSinFn n 1 y := by
        have hfun : ∀ y : Qn n, logSinFn n a y = logSinFn n 1 ((a : ZMod n) * y) := by
          intro y; unfold logSinFn
          by_cases hy : y = 0
          · simp [hy]
          · have hay : (a : ZMod n) * y ≠ 0 := fun h0 =>
              hy (a.isUnit.mul_left_cancel (by simpa using h0))
            simp [hy, hay]
        simp_rw [hfun]
        simpa [mul_zero] using zmod_fiber_bij_unit a m (0 : Qn n) (logSinFn n 1)
      rw [heq, sub_self]
      simp [logSinFn]
    · rw [logSinFn_dist_nonzero n m hm a x hx0 hx, logSinFn_dist_nonzero n m hm 1 x hx0 hx]

/-! ### Part 3: Lemma 4.1(2b) — Eigenspace decomposition, Fourier lower bounds, and integral freeness -/

private theorem uzInvolution_uzClass (n : ℕ) [NeZero n] (x : Qn n) :
    uzInvolution n (uzClass n x) = uzClass n (-x) := by
  simp only [uzInvolution, uzClass, Submodule.mapQ_apply, negMapFree,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem uqInvolution_uqClass (n : ℕ) [NeZero n] (x : Qn n) :
    uqInvolution n (uqClass n x) = uqClass n (-x) := by
  simp only [uqInvolution, uqClass, LinearMap.baseChange_tmul, uzInvolution_uzClass]

private theorem uqInvolution_invol (n : ℕ) [NeZero n] (v : UQ n) :
    uqInvolution n (uqInvolution n v) = v := by
  refine TensorProduct.inductionOn (motive := fun v => uqInvolution n (uqInvolution n v) = v) v
    ?_ ?_
  · intro q u
    refine Submodule.Quotient.induction_on _ u fun f => ?_
    refine Finsupp.induction_linear f ?_ ?_ ?_
    · simp
    · intro a b ha hb
      have hadd : q ⊗ₜ[ℤ] (Submodule.Quotient.mk (a + b) : UZ n) =
          q ⊗ₜ[ℤ] (Submodule.Quotient.mk a : UZ n) + q ⊗ₜ[ℤ] (Submodule.Quotient.mk b : UZ n) := by
        rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]
      rw [hadd, map_add, map_add, ha, hb]
    · intro x c
      have hsingle : Finsupp.single x c = c • Finsupp.single x (1 : ℤ) := by
        ext y; simp [Finsupp.single_apply]
      have h1 : q ⊗ₜ[ℤ] (Submodule.Quotient.mk (Finsupp.single x c) : UZ n) =
          (q * (c : ℚ)) • uqClass n x := by
        rw [hsingle, Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul, uqClass,
          TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
        congr 1; ring
      rw [h1, map_smul, map_smul, uqInvolution_uqClass, uqInvolution_uqClass, neg_neg]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

private theorem uq_isCompl (n : ℕ) [NeZero n] : IsCompl (UQPlus n) (UQMinus n) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv1 hv2
    have h1 : uqInvolution n v = v := by
      have h0 : (uqInvolution n - LinearMap.id : UQ n →ₗ[ℚ] UQ n) v = 0 := hv1
      exact sub_eq_zero.mp h0
    have h2 : uqInvolution n v = -v := by
      have h0 : (uqInvolution n + LinearMap.id : UQ n →ₗ[ℚ] UQ n) v = 0 := hv2
      exact eq_neg_of_add_eq_zero_left h0
    have h2v : (2 : ℚ) • v = 0 := by
      rw [two_smul]
      calc v + v = uqInvolution n v + v := by rw [h1]
        _ = -v + v := by rw [h2]
        _ = 0 := neg_add_cancel v
    exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = (1 / 2 : ℚ) • (v + uqInvolution n v) + (1 / 2 : ℚ) • (v - uqInvolution n v) := by
      rw [← smul_add]
      have : (v + uqInvolution n v) + (v - uqInvolution n v) = (2 : ℚ) • v := by
        rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [hv]
    refine Submodule.add_mem_sup ?_ ?_
    · change (uqInvolution n - LinearMap.id : UQ n →ₗ[ℚ] UQ n)
        ((1 / 2 : ℚ) • (v + uqInvolution n v)) = 0
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, uqInvolution_invol]
      module
    · change (uqInvolution n + LinearMap.id : UQ n →ₗ[ℚ] UQ n)
        ((1 / 2 : ℚ) • (v - uqInvolution n v)) = 0
      simp only [LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, uqInvolution_invol]
      module

/-- Lift any distribution `f : Qn n → V` (into a `ℚ`-vector space `V`) to a `ℚ`-linear map
`UQ n →ₗ[ℚ] V` sending `uqClass n x ↦ f x`. -/
private def liftDistToUQ {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Qn n → V)
    (hdist : ∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), f y = f x) :
    UQ n →ₗ[ℚ] V := by
  let fFree : (Qn n →₀ ℤ) →ₗ[ℤ] V := Finsupp.linearCombination ℤ f
  have hker : distSubmodule n ≤ LinearMap.ker fFree := by
    rw [distSubmodule, Submodule.span_le]
    rintro _ ⟨m, hm, x, hx, rfl⟩
    change fFree (distRel n m x) = 0
    simp only [fFree, distRel, map_sub, map_sum, Finsupp.linearCombination_single, one_zsmul]
    exact sub_eq_zero.mpr (hdist m hm x hx)
  let fUZ : UZ n →ₗ[ℤ] V := Submodule.liftQ (distSubmodule n) fFree hker
  let fBilin : ℚ →ₗ[ℤ] UZ n →ₗ[ℤ] V :=
    { toFun := fun q =>
        { toFun := fun u => q • fUZ u
          map_add' := fun u₁ u₂ => by rw [map_add, smul_add]
          map_smul' := fun c u => by
            simp only [RingHom.id_apply, map_zsmul]
            rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_comm] }
      map_add' := fun q₁ q₂ => by apply LinearMap.ext; intro u; simp [add_smul]
      map_smul' := fun c q => by
        apply LinearMap.ext; intro u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          ← Int.cast_smul_eq_zsmul ℚ, smul_eq_mul, mul_smul] }
  let fZ : UQ n →ₗ[ℤ] V := TensorProduct.lift fBilin
  exact
    { toFun := fZ
      map_add' := fZ.map_add'
      map_smul' := fun q w => by
        refine TensorProduct.inductionOn (motive := fun w => fZ (q • w) = q • fZ w) w ?_ ?_
        · intro r u
          change TensorProduct.lift fBilin (q • (r ⊗ₜ[ℤ] u)) = q • TensorProduct.lift fBilin (r ⊗ₜ[ℤ] u)
          rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          simp only [fBilin, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_smul]
        · intro a b ha hb
          rw [smul_add, map_add, map_add, smul_add, ha, hb] }

private theorem liftDistToUQ_uqClass {n : ℕ} [NeZero n] {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : Qn n → V)
    (hdist : ∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x), f y = f x)
    (x : Qn n) :
    liftDistToUQ f hdist (uqClass n x) = f x := by
  unfold liftDistToUQ uqClass
  change TensorProduct.lift _ ((1 : ℚ) ⊗ₜ[ℤ] uzClass n x) = f x
  rw [TensorProduct.lift.tmul]
  simp [uzClass, Finsupp.linearCombination_single]

private theorem finrank_ge_of_complex_linearIndep {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] {ι : Type*} [Fintype ι]
    (L : ι → (V →ₗ[ℚ] ℂ)) (hind : LinearIndependent ℂ L) :
    Fintype.card ι ≤ Module.finrank ℚ V := by
  let b := Module.finBasis ℚ V
  let ev : (V →ₗ[ℚ] ℂ) →ₗ[ℂ] (Fin (Module.finrank ℚ V) → ℂ) :=
    { toFun := fun φ j => φ (b j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro φ₁ φ₂ h
    apply b.ext
    intro j
    exact congrFun h j
  have hind' : LinearIndependent ℂ (ev ∘ L) :=
    hind.map' ev (LinearMap.ker_eq_bot.mpr hev_inj)
  have hle := hind'.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-- Fourier inversion on `(ZMod n)ˣ`: if `∑_{a : (ZMod n)ˣ} C a * χ⁻¹ a = 0` for all
`χ : DirichletCharacter ℂ n`, then `C = 0`. -/
private theorem fourier_inversion_units {n : ℕ} [NeZero n] (C : (ZMod n)ˣ → ℂ)
    (hzero : ∀ χ : DirichletCharacter ℂ n, ∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n) = 0) :
    ∀ a₀ : (ZMod n)ˣ, C a₀ = 0 := by
  intro a₀
  have hsum : ∑ χ : DirichletCharacter ℂ n,
      (∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n)) * χ (a₀ : ZMod n) = 0 := by
    refine Finset.sum_eq_zero fun χ _ => by rw [hzero χ, zero_mul]
  have hswap :
      ∑ χ : DirichletCharacter ℂ n,
        (∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n)) * χ (a₀ : ZMod n) =
      ∑ a : (ZMod n)ˣ,
        C a * (∑ χ : DirichletCharacter ℂ n, χ⁻¹ (a : ZMod n) * χ (a₀ : ZMod n)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hswap] at hsum
  have horth : ∀ a : (ZMod n)ˣ,
      ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (a : ZMod n) * χ (a₀ : ZMod n) =
        if a = a₀ then (Fintype.card (ZMod n)ˣ : ℂ) else 0 := by
    intro a
    have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) a.isUnit (a₀ : ZMod n)
    have hiff : ((a : ZMod n) = (a₀ : ZMod n)) ↔ a = a₀ := Units.ext_iff.symm
    have hcard_eq : (n.totient : ℂ) = (Fintype.card (ZMod n)ˣ : ℂ) := by
      rw [ZMod.card_units_eq_totient]
    have h' : ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (a : ZMod n) * χ (a₀ : ZMod n) =
        ∑ χ : DirichletCharacter ℂ n, (χ (a : ZMod n))⁻¹ * χ (a₀ : ZMod n) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
    rw [h']
    simpa [hiff, hcard_eq] using h
  simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  have hcard_ne : (Fintype.card (ZMod n)ˣ : ℂ) ≠ 0 := by
    rw [ZMod.card_units_eq_totient]
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))).ne'
  exact (mul_eq_zero.mp hsum).resolve_right hcard_ne

/-- Helper: local CM type partition for `n ≥ 3` (self-contained inside `Kubert.lean`). -/
private theorem cmType_partition (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Disjoint (cmType n) ((cmType n).image (fun k => -k)) ∧
    (cmType n) ∪ ((cmType n).image (fun k => -k)) = Finset.univ ∧
    (cmType n).card = n.totient / 2 ∧
    (-1 : (ZMod n)ˣ) ∈ cmType n := by
  haveI : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have hval_pos : ∀ k : (ZMod n)ˣ, 0 < (k : ZMod n).val := fun k =>
    Nat.pos_of_ne_zero fun h0 => Units.ne_zero k ((ZMod.val_eq_zero _).mp h0)
  have hneg_val : ∀ k : (ZMod n)ˣ, ((-k : (ZMod n)ˣ) : ZMod n).val = n - (k : ZMod n).val := by
    intro k
    have hpos := hval_pos k
    have hlt := (k : ZMod n).val_lt
    have : (-(k : ZMod n)).val = n - (k : ZMod n).val := by
      rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
    simpa using this
  have htwo_ne : ∀ k : (ZMod n)ˣ, 2 * (k : ZMod n).val ≠ n := by
    intro k heq
    have hcop := (ZMod.isUnit_iff_coprime (k : ZMod n).val n).mp (by simp)
    have h1 : (k : ZMod n).val = 1 := by
      have hdvd : (k : ZMod n).val ∣ n := ⟨2, by linarith⟩
      have := Nat.dvd_gcd (dvd_refl (k : ZMod n).val) hdvd
      rw [hcop.gcd_eq_one] at this; exact Nat.dvd_one.mp this
    omega
  have hdisj : Disjoint (cmType n) ((cmType n).image (fun k => -k)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
    simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hj
    rw [hneg_val j] at hk1
    have := (j : ZMod n).val_lt; omega
  have hunion : (cmType n) ∪ ((cmType n).image (fun k => -k)) = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true,
      cmType, Finset.mem_filter, true_and]
    by_cases h : n < 2 * (k : ZMod n).val
    · exact Or.inl h
    · right
      refine ⟨-k, ?_, neg_neg k⟩
      rw [hneg_val k]; have := htwo_ne k; have := (k : ZMod n).val_lt; omega
  have hcard : (cmType n).card = n.totient / 2 := by
    have hsum : (cmType n).card + ((cmType n).image (fun k => -k)).card =
        (Finset.univ : Finset (ZMod n)ˣ).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have himg : ((cmType n).image (fun k => -k)).card = (cmType n).card :=
      Finset.card_image_of_injective _ neg_injective
    have huniv : (Finset.univ : Finset (ZMod n)ˣ).card = n.totient := by
      rw [Finset.card_univ, ZMod.card_units_eq_totient]
    omega
  have hm1 : (-1 : (ZMod n)ˣ) ∈ cmType n := by
    simp only [cmType, Finset.mem_filter, Finset.mem_univ, true_and, hneg_val 1, Units.val_one]
    have h1 : (1 : ZMod n).val = 1 := by
      have := ZMod.val_natCast (n := n) 1
      simpa [Nat.mod_eq_of_lt (by omega : 1 < n)] using this
    rw [h1]; omega
  exact ⟨hdisj, hunion, hcard, hm1⟩

private theorem cast_neg_one_zmod {n d : ℕ} (hd : d ∣ n) :
    (ZMod.cast (-1 : ZMod n) : ZMod d) = (-1 : ZMod d) := by
  have h : (ZMod.castHom hd (ZMod d)) (-1 : ZMod n) = -1 := by rw [map_neg, map_one]
  simpa using h

private theorem odd_lower_bound' (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hWas : WashingtonNonvanishing n) :
    n.totient / 2 ≤ Module.finrank ℚ (UQMinus n) := by
  have hdist := lem_4_1_2_even_odd_distributions_proved n hn
  have hcm := cmType_partition n hn
  let B : cmType n → (UQMinus n →ₗ[ℚ] ℂ) := fun a =>
    (liftDistToUQ (fun x => (oddBernoulliDist n a.1 x : ℂ)) (fun m hm x hx => by
      simpa [Complex.ofReal_sum] using congrArg (fun q : ℚ => (q : ℂ))
        (hdist.2.2.2.2.2 a.1 m hm x hx))).comp (UQMinus n).subtype
  have hB_eval : ∀ (a : cmType n) (x : Qn n),
      B a ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩ = (oddBernoulliDist n a.1 x : ℂ) := by
    intro a x
    simp only [B, LinearMap.comp_apply, Submodule.coe_subtype, uqOddProj, map_smul, map_sub,
      liftDistToUQ_uqClass, hdist.2.2.2.2.1 a.1 x, Rat.cast_neg, sub_neg_eq_add]
    rw [Rat.smul_def]; push_cast; ring
  have hind : LinearIndependent ℂ B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let C : (ZMod n)ˣ → ℂ := fun a =>
      if h : a ∈ cmType n then c ⟨a, h⟩
      else if h' : -a ∈ cmType n then -c ⟨-a, h'⟩
      else 0
    have hC_pos : ∀ (a : (ZMod n)ˣ) (ha : a ∈ cmType n), C a = c ⟨a, ha⟩ := fun a ha => by
      simp [C, ha]
    have hC_neg : ∀ (a : (ZMod n)ˣ), C (-a) = -C a := by
      intro a
      by_cases ha : a ∈ cmType n
      · have hna : -a ∉ cmType n := fun h =>
          Finset.disjoint_left.mp hcm.1 h (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        simp [C, ha, hna]
      · have hna : -a ∈ cmType n := by
          have hu : a ∈ (cmType n) ∪ (cmType n).image (fun k => -k) := by
            rw [hcm.2.1]; exact Finset.mem_univ a
          rcases Finset.mem_union.mp hu with h | h
          · exact (ha h).elim
          · rcases Finset.mem_image.mp h with ⟨j, hj, hja⟩
            have : -a = j := by rw [← hja, neg_neg]
            rwa [this]
        simp [C, ha, hna]
    have hodd_a : ∀ (a : (ZMod n)ˣ) (x : Qn n),
        oddBernoulliDist n (-a) x = -oddBernoulliDist n a x := by
      intro a x
      have h1 : oddBernoulliDist n (-a) x = oddBernoulliDist n a (-x) := by
        unfold oddBernoulliDist
        by_cases hx : x = 0
        · simp [hx]
        · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
          rw [if_neg hx, if_neg hnx]
          simp [neg_mul, mul_neg]
      rw [h1, hdist.2.2.2.2.1 a x]
    have hsum_zero : ∀ x : Qn n,
        ∑ a : (ZMod n)ˣ, C a * (oddBernoulliDist n a x : ℂ) = 0 := by
      intro x
      have hhalf : ∑ a : cmType n, c a * (oddBernoulliDist n a.1 x : ℂ) = 0 := by
        have hv := congrArg (fun φ : UQMinus n →ₗ[ℚ] ℂ =>
          φ ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩) hc
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply, hB_eval] at hv
        exact hv
      have hhalf' : ∑ a ∈ cmType n, C a * (oddBernoulliDist n a x : ℂ) = 0 := by
        rw [← Finset.sum_attach (cmType n)]
        refine (Finset.sum_congr rfl fun a _ => ?_).trans hhalf
        rw [hC_pos a.1 a.2]
      have himg : ∑ a ∈ (cmType n).image (fun k => -k), C a * (oddBernoulliDist n a x : ℂ) =
          ∑ a ∈ cmType n, C a * (oddBernoulliDist n a x : ℂ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hC_neg a, hodd_a a x, Rat.cast_neg, neg_mul_neg]
      rw [← hcm.2.1, Finset.sum_union hcm.1, himg, hhalf', add_zero]
    have hfourier : ∀ χ : DirichletCharacter ℂ n,
        ∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n) = 0 := by
      intro χ
      rcases χ.even_or_odd with heven | hodd
      · have hinv_even : χ⁻¹.Even := by
          change χ⁻¹ (-1) = 1
          rw [MulChar.inv_apply_eq_inv, heven, Ring.inverse_one]
        have hneg : ∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n) =
            -(∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact neg_injective h
          · intro a _; exact ⟨-a, Finset.mem_univ _, neg_neg a⟩
          · intro a _
            rw [hC_neg a]
            have h1 : χ⁻¹ ((-a : (ZMod n)ˣ) : ZMod n) = χ⁻¹ (a : ZMod n) := by
              rw [Units.val_neg]
              exact DirichletCharacter.Even.eval_neg χ⁻¹ (a : ZMod n) hinv_even
            rw [h1, neg_mul, neg_neg]
        linear_combination hneg / 2
      · set f := χ.conductor
        have hf_dvd : f ∣ n := χ.conductor_dvd_level
        have : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hf_dvd⟩
        set χ₀ := χ.primitiveCharacter
        have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
        have hchg : DirichletCharacter.changeLevel hf_dvd χ₀ = χ :=
          χ.changeLevel_primitiveCharacter
        have hodd₀ : χ₀.Odd := by
          change χ₀ (-1) = -1
          have hneg := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd (-1 : (ZMod n)ˣ)
          rw [hchg, Units.val_neg, Units.val_one, cast_neg_one_zmod hf_dvd] at hneg
          exact hneg.symm.trans hodd
        have hne1₀ : χ₀ ≠ 1 := by
          intro h1
          have : χ₀ (-1) = 1 := by rw [h1]; exact MulChar.one_apply (-1 : (ZMod f)ˣ).isUnit
          have : (1 : ℂ) = -1 := this.symm.trans hodd₀
          norm_num at this
        have hBne : genBernoulli1 χ₀ ≠ 0 := hWas.odd_ne_zero hf_dvd χ₀ hprim hodd₀
        -- Sum χ₀(j) * hsum_zero (j * (n / f)) over j ∈ Ico 1 f
        have hdouble :
            ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
              (∑ a : (ZMod n)ˣ, C a * (oddBernoulliDist n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hsum_zero, mul_zero]
        have hswap :
            ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
              (∑ a : (ZMod n)ˣ, C a * (oddBernoulliDist n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) =
            ∑ a : (ZMod n)ˣ, C a *
              (∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                (oddBernoulliDist n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hswap] at hdouble
        have hinner : ∀ a : (ZMod n)ˣ,
            ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
              (oddBernoulliDist n a ((j * (n / f) : ℕ) : Qn n) : ℂ) =
            χ⁻¹ (a : ZMod n) * genBernoulli1 χ₀ := by
          intro a
          let af : (ZMod f)ˣ := ZMod.unitsMap hf_dvd a
          have hχ_eq : χ⁻¹ (a : ZMod n) = χ₀⁻¹ (af : ZMod f) := by
            have h1 : χ (a : ZMod n) = χ₀ (af : ZMod f) := by
              have htmp := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd a
              rw [hchg] at htmp
              simpa [af, ZMod.unitsMap_val] using htmp
            rw [MulChar.inv_apply_eq_inv, MulChar.inv_apply_eq_inv, h1]
          rw [hχ_eq]
          have hterm_val : ∀ j ∈ Finset.Ico 1 f,
              (oddBernoulliDist n a ((j * (n / f) : ℕ) : Qn n) : ℂ) =
                ((((af : ZMod f) * (j : ZMod f)).val : ℂ) / (f : ℂ) - 1 / 2) := by
            intro j hj
            have hj_lt : j < f := (Finset.mem_Ico.mp hj).2
            have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
            have hfq : f * (n / f) = n := Nat.mul_div_cancel' hf_dvd
            have hq_pos : 0 < n / f := Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hf_dvd)
              (Nat.pos_of_ne_zero (NeZero.ne f))
            have hlt_n : j * (n / f) < n := by
              calc j * (n / f) < f * (n / f) := Nat.mul_lt_mul_of_pos_right hj_lt hq_pos
                _ = n := hfq
            have hne0 : ((j * (n / f) : ℕ) : Qn n) ≠ 0 := by
              intro h0
              have := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt hlt_n, ZMod.val_zero] at this
              nlinarith
            unfold oddBernoulliDist bernoulli1 fracPart
            rw [if_neg hne0]
            have hval_mul : ((a : ZMod n) * ((j * (n / f) : ℕ) : ZMod n)).val =
                ((af : ZMod f) * (j : ZMod f)).val * (n / f) := by
              have hcast_a : (af : ZMod f) = ((a : ZMod n).val : ZMod f) := by
                change (ZMod.cast (a : ZMod n) : ZMod f) = _
                conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
                exact ZMod.cast_natCast hf_dvd _
              have hmod_f : ((af : ZMod f) * (j : ZMod f)).val =
                  ((a : ZMod n).val * j) % f := by
                rw [hcast_a, ← Nat.cast_mul, ZMod.val_natCast]
              have hmod_n : ((a : ZMod n) * ((j * (n / f) : ℕ) : ZMod n)).val =
                  ((a : ZMod n).val * (j * (n / f))) % n := by
                conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n), ← Nat.cast_mul]
                exact ZMod.val_natCast (n := n) _
              rw [hmod_n, hmod_f, ← mul_assoc]
              have hdiv_mod : (((a : ZMod n).val * j) * (n / f)) % (f * (n / f)) =
                  (((a : ZMod n).val * j) % f) * (n / f) := by
                rw [mul_comm f (n / f), mul_comm ((a : ZMod n).val * j) (n / f),
                  Nat.mul_mod_mul_left, mul_comm (n / f)]
              rwa [hfq] at hdiv_mod
            rw [hval_mul]
            have hq_ne : ((n / f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hf_dvd)
              (Nat.pos_of_ne_zero (NeZero.ne f))))
            have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
            have hn_eq : (n : ℂ) = (f : ℂ) * ((n / f : ℕ) : ℂ) := by exact_mod_cast hfq.symm
            push_cast
            rw [hn_eq]
            field_simp [hq_ne, hf_ne]
          rw [Finset.sum_congr rfl fun j hj => by rw [hterm_val j hj]]
          -- Reindex by b = ((af : ZMod f) * (j : ZMod f)).val
          have hχ_mul : χ₀⁻¹ (af : ZMod f) * χ₀ (af : ZMod f) = 1 := by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply af.isUnit]
          have hbij :
              ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                ((((af : ZMod f) * (j : ZMod f)).val : ℂ) / (f : ℂ) - 1 / 2) =
              χ₀⁻¹ (af : ZMod f) *
                ∑ b ∈ Finset.Ico 1 f, χ₀ (b : ZMod f) * ((b : ℂ) / (f : ℂ) - 1 / 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => ((af : ZMod f) * (j : ZMod f)).val) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_Ico] at hj ⊢
              refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ZMod.val_lt _⟩
              have hzj : (j : ZMod f) = 0 := af.isUnit.mul_left_cancel
                (by simpa using (ZMod.val_eq_zero _).mp h0)
              have hv := congrArg ZMod.val hzj
              rw [ZMod.val_natCast_of_lt hj.2, ZMod.val_zero] at hv
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [Finset.mem_Ico] at hj₁ hj₂
              have hz : (af : ZMod f) * (j₁ : ZMod f) = (af : ZMod f) * (j₂ : ZMod f) := by
                rw [← ZMod.natCast_zmod_val ((af : ZMod f) * (j₁ : ZMod f)),
                  ← ZMod.natCast_zmod_val ((af : ZMod f) * (j₂ : ZMod f)), heq]
              have hj := af.isUnit.mul_left_cancel hz
              have hv := congrArg ZMod.val hj
              rwa [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hv
            · intro b hb
              simp only [Finset.mem_Ico] at hb
              let jz : ZMod f := (af⁻¹ : (ZMod f)ˣ) * (b : ZMod f)
              have hjz_ne : jz ≠ 0 := fun h0 => by
                have hb0 : (b : ZMod f) = 0 := by
                  have := congrArg (fun z : ZMod f => (af : ZMod f) * z) h0
                  rw [mul_zero] at this
                  simpa [jz, ← mul_assoc, ← Units.val_mul] using this
                have hv := congrArg ZMod.val hb0
                rw [ZMod.val_natCast_of_lt hb.2, ZMod.val_zero] at hv
                omega
              refine ⟨jz.val, Finset.mem_Ico.mpr
                ⟨Nat.pos_of_ne_zero fun h0 => hjz_ne ((ZMod.val_eq_zero _).mp h0), jz.val_lt⟩, ?_⟩
              rw [ZMod.natCast_zmod_val]
              have : (af : ZMod f) * jz = (b : ZMod f) := by
                simp [jz, ← mul_assoc, ← Units.val_mul]
              rw [this, ZMod.val_natCast_of_lt hb.2]
            · intro j _
              rw [ZMod.natCast_zmod_val, map_mul]
              calc χ₀ (j : ZMod f) * ((((af : ZMod f) * (j : ZMod f)).val : ℂ) / (f : ℂ) - 1 / 2)
                  = (χ₀⁻¹ (af : ZMod f) * χ₀ (af : ZMod f)) * χ₀ (j : ZMod f) *
                      ((((af : ZMod f) * (j : ZMod f)).val : ℂ) / (f : ℂ) - 1 / 2) := by
                      rw [hχ_mul, one_mul]
                _ = χ₀⁻¹ (af : ZMod f) * (χ₀ (af : ZMod f) * χ₀ (j : ZMod f) *
                      ((((af : ZMod f) * (j : ZMod f)).val : ℂ) / (f : ℂ) - 1 / 2)) := by
                      ring
          rw [hbij]
          congr 1
          -- Show ∑_{b=1}^{f-1} χ₀(b) * (b/f - 1/2) = genBernoulli1 χ₀
          have hsum_χ0 : ∑ b ∈ Finset.Ico 1 f, χ₀ (b : ZMod f) = 0 := by
            have hfull : ∑ x : ZMod f, χ₀ x = 0 := MulChar.sum_eq_zero_of_ne_one hne1₀
            have hsplit : ∑ x : ZMod f, χ₀ x = χ₀ 0 + ∑ b ∈ Finset.Ico 1 f, χ₀ (b : ZMod f) := by
              have hrange : ∑ x : ZMod f, χ₀ x = ∑ b ∈ Finset.range f, χ₀ (b : ZMod f) := by
                refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
                · intro x _; exact Finset.mem_range.mpr x.val_lt
                · intro x₁ _ x₂ _ h
                  rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, h]
                · intro b hb
                  exact ⟨(b : ZMod f), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
                · intro x _; rw [ZMod.natCast_zmod_val]
              rw [hrange, ← Finset.sum_range_add_sum_Ico (fun b => χ₀ (b : ZMod f))
                (Nat.one_le_iff_ne_zero.mpr (NeZero.ne f)), Finset.sum_range_one]
              simp
            have h0_val : χ₀ 0 = 0 := by
              have : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr (by
                intro hf1
                have h1z : (-1 : ZMod f) = 1 := by
                  have hsub : Subsingleton (ZMod f) := by
                    rw [hf1]; infer_instance
                  exact Subsingleton.elim _ _
                have h1 : χ₀ (-1) = 1 := by rw [h1z, map_one]
                have : (1 : ℂ) = -1 := h1.symm.trans hodd₀
                norm_num at this)
              exact χ₀.map_zero
            rw [hsplit, h0_val, zero_add] at hfull
            exact hfull
          unfold genBernoulli1
          have hlin : ∑ b ∈ Finset.Ico 1 f, χ₀ (b : ZMod f) * ((b : ℂ) / (f : ℂ) - 1 / 2) =
              (1 / (f : ℂ)) * (∑ b ∈ Finset.Ico 1 f, (b : ℂ) * χ₀ (b : ZMod f)) -
                (1 / 2) * (∑ b ∈ Finset.Ico 1 f, χ₀ (b : ZMod f)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hlin, hsum_χ0, mul_zero, sub_zero]
        simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul] at hdouble
        exact (mul_eq_zero.mp hdouble).resolve_right hBne
    intro a
    have h0 := fourier_inversion_units C hfourier a.1
    rwa [hC_pos a.1 a.2] at h0
  have hle := finrank_ge_of_complex_linearIndep B hind
  simpa [Fintype.card_coe, hcm.2.2.1] using hle

private theorem even_lower_bound (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hWas : WashingtonNonvanishing n) :
    n.totient / 2 ≤ Module.finrank ℚ (UQPlus n) := by
  have hdist := lem_4_1_2_even_odd_distributions_proved n hn
  have hcm := cmType_partition n hn
  let E : cmType n → (UQPlus n →ₗ[ℚ] ℂ) := fun a =>
    if a.1 = -1 then
      (liftDistToUQ (evenIndicatorDist n) hdist.2.1).comp (UQPlus n).subtype
    else
      (liftDistToUQ (evenLogSinDiff n a.1) (hdist.2.2.2.1 a.1)).comp (UQPlus n).subtype
  have hE_eval : ∀ (a : cmType n) (x : Qn n),
      let v : UQPlus n := ⟨(1 / 2 : ℚ) • (uqClass n x + uqClass n (-x)), by
        change (uqInvolution n - LinearMap.id : UQ n →ₗ[ℚ] UQ n)
          ((1 / 2 : ℚ) • (uqClass n x + uqClass n (-x))) = 0
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add,
          uqInvolution_uqClass, neg_neg]
        module⟩
      E a v = if a.1 = -1 then evenIndicatorDist n x else evenLogSinDiff n a.1 x := by
    intro a x
    dsimp only [E]
    split_ifs with ha
    · simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_smul, map_add,
        liftDistToUQ_uqClass, hdist.1 x]
      rw [Rat.smul_def]; push_cast; ring
    · simp only [LinearMap.comp_apply, Submodule.coe_subtype, map_smul, map_add,
        liftDistToUQ_uqClass, hdist.2.2.1 a.1 x]
      rw [Rat.smul_def]; push_cast; ring
  have hind : LinearIndependent ℂ E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let m1 : cmType n := ⟨-1, hcm.2.2.2⟩
    -- Evaluate at x = 0 to force c m1 = 0
    have hc_m1 : c m1 = 0 := by
      let v0 : UQPlus n := ⟨(1 / 2 : ℚ) • (uqClass n 0 + uqClass n (-0)), by
        change (uqInvolution n - LinearMap.id : UQ n →ₗ[ℚ] UQ n)
          ((1 / 2 : ℚ) • (uqClass n 0 + uqClass n (-0))) = 0
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add,
          uqInvolution_uqClass, neg_neg]
        module⟩
      have hv := congrArg (fun φ : UQPlus n →ₗ[ℚ] ℂ => φ v0) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hv
      have hterm0 : ∀ a : cmType n, c a * E a v0 = if a = m1 then c m1 else 0 := by
        intro a
        have he := hE_eval a 0
        dsimp only at he
        rw [he]
        by_cases ha : a = m1
        · subst ha; simp [m1, evenIndicatorDist]
        · have hne : a.1 ≠ -1 := fun h => ha (Subtype.ext h)
          simp [ha, hne, evenLogSinDiff, logSinFn]
      simp only [hterm0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      exact hv
    -- Define c' on cmType n: c'(a) = c(a) for a ≠ m1, c'(m1) = - ∑_{a ≠ m1} c(a)
    let c' : cmType n → ℂ := fun a =>
      if a = m1 then -(∑ b ∈ Finset.univ.erase m1, c b) else c a
    have hc'_sum : ∑ a : cmType n, c' a = 0 := by
      rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ m1)]
      have h1 : c' m1 = -(∑ b ∈ Finset.univ.erase m1, c b) := by simp [c']
      have h2 : ∑ b ∈ Finset.univ.erase m1, c' b = ∑ b ∈ Finset.univ.erase m1, c b := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp [c', (Finset.mem_erase.mp hb).1]
      rw [h1, h2, neg_add_cancel]
    -- Extend c' to an even function C on (ZMod n)ˣ
    let C : (ZMod n)ˣ → ℂ := fun a =>
      if h : a ∈ cmType n then c' ⟨a, h⟩
      else if h' : -a ∈ cmType n then c' ⟨-a, h'⟩
      else 0
    have hC_pos : ∀ (a : (ZMod n)ˣ) (ha : a ∈ cmType n), C a = c' ⟨a, ha⟩ := fun a ha => by
      simp [C, ha]
    have hC_even : ∀ (a : (ZMod n)ˣ), C (-a) = C a := by
      intro a
      by_cases ha : a ∈ cmType n
      · have hna : -a ∉ cmType n := fun h =>
          Finset.disjoint_left.mp hcm.1 h (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        simp [C, ha, hna]
      · have hna : -a ∈ cmType n := by
          have hu : a ∈ (cmType n) ∪ (cmType n).image (fun k => -k) := by
            rw [hcm.2.1]; exact Finset.mem_univ a
          rcases Finset.mem_union.mp hu with h | h
          · exact (ha h).elim
          · rcases Finset.mem_image.mp h with ⟨j, hj, hja⟩
            have : -a = j := by rw [← hja, neg_neg]
            rwa [this]
        simp [C, ha, hna]
    have hC_sum : ∑ a : (ZMod n)ˣ, C a = 0 := by
      have hhalf : ∑ a ∈ cmType n, C a = 0 := by
        rw [← Finset.sum_attach (cmType n)]
        refine (Finset.sum_congr rfl fun a _ => hC_pos a.1 a.2).trans hc'_sum
      have himg : ∑ a ∈ (cmType n).image (fun k => -k), C a = ∑ a ∈ cmType n, C a := by
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
        exact Finset.sum_congr rfl fun a _ => hC_even a
      rw [← hcm.2.1, Finset.sum_union hcm.1, himg, hhalf, add_zero]
    have hlog_neg_a : ∀ (a : (ZMod n)ˣ) (x : Qn n),
        logSinFn n (-a) x = logSinFn n a x := by
      intro a x
      have h1 : logSinFn n (-a) x = logSinFn n a (-x) := by
        unfold logSinFn
        by_cases hx : x = 0
        · simp [hx]
        · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
          rw [if_neg hx, if_neg hnx]; simp [neg_mul, mul_neg]
      rw [h1, logSinFn_even n a x]
    have hsum_zero : ∀ x : Qn n, x ≠ 0 →
        ∑ a : (ZMod n)ˣ, C a * (logSinFn n a x : ℂ) = 0 := by
      intro x hx0
      let vx : UQPlus n := ⟨(1 / 2 : ℚ) • (uqClass n x + uqClass n (-x)), by
        change (uqInvolution n - LinearMap.id : UQ n →ₗ[ℚ] UQ n)
          ((1 / 2 : ℚ) • (uqClass n x + uqClass n (-x))) = 0
        simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add,
          uqInvolution_uqClass, neg_neg]
        module⟩
      have hv := congrArg (fun φ : UQPlus n →ₗ[ℚ] ℂ => φ vx) hc
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hv
      have hhalf : ∑ a : cmType n, c' a * (logSinFn n a.1 x : ℂ) = 0 := by
        have hstep : ∑ a : cmType n, c' a * (logSinFn n a.1 x : ℂ) =
            ∑ a : cmType n, c a * E a vx := by
          rw [← Finset.add_sum_erase Finset.univ (fun a => c' a * (logSinFn n a.1 x : ℂ))
            (Finset.mem_univ m1)]
          rw [← Finset.add_sum_erase Finset.univ (fun a => c a * E a vx) (Finset.mem_univ m1)]
          rw [hc_m1, zero_mul, zero_add]
          have hm1_log : logSinFn n m1.1 x = logSinFn n 1 x := hlog_neg_a 1 x
          have h1 : c' m1 * (logSinFn n m1.1 x : ℂ) =
              -(∑ b ∈ Finset.univ.erase m1, c b * (logSinFn n 1 x : ℂ)) := by
            simp only [c', ↓reduceIte, hm1_log, neg_mul, Finset.sum_mul]
          have h2 : ∑ b ∈ Finset.univ.erase m1, c' b * (logSinFn n b.1 x : ℂ) =
              ∑ b ∈ Finset.univ.erase m1, c b * (logSinFn n b.1 x : ℂ) := by
            refine Finset.sum_congr rfl fun b hb => by simp [c', (Finset.mem_erase.mp hb).1]
          have h3 : ∑ b ∈ Finset.univ.erase m1, c b * E b vx =
              ∑ b ∈ Finset.univ.erase m1, c b * ((logSinFn n b.1 x : ℂ) - (logSinFn n 1 x : ℂ)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have he := hE_eval b x
            dsimp only at he
            have hne : b.1 ≠ -1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
            rw [he, if_neg hne]
            simp [evenLogSinDiff]
          rw [h1, h2, h3]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          ring
        rw [hstep, hv]
      have hhalf' : ∑ a ∈ cmType n, C a * (logSinFn n a x : ℂ) = 0 := by
        rw [← Finset.sum_attach (cmType n)]
        refine (Finset.sum_congr rfl fun a _ => ?_).trans hhalf
        rw [hC_pos a.1 a.2]
      have himg : ∑ a ∈ (cmType n).image (fun k => -k), C a * (logSinFn n a x : ℂ) =
          ∑ a ∈ cmType n, C a * (logSinFn n a x : ℂ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h)]
        refine Finset.sum_congr rfl fun a _ => by rw [hC_even a, hlog_neg_a a x]
      rw [← hcm.2.1, Finset.sum_union hcm.1, himg, hhalf', add_zero]
    have hfourier : ∀ χ : DirichletCharacter ℂ n,
        ∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n) = 0 := by
      intro χ
      by_cases h1 : χ = 1
      · subst h1
        have htriv : ∀ a : (ZMod n)ˣ, (1 : DirichletCharacter ℂ n)⁻¹ (a : ZMod n) = 1 :=
          fun a => by rw [inv_one]; exact MulChar.one_apply a.isUnit
        simp_rw [htriv, mul_one]
        exact hC_sum
      · rcases χ.even_or_odd with heven | hodd
        · set f := χ.conductor
          have hf_dvd : f ∣ n := χ.conductor_dvd_level
          have : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hf_dvd⟩
          set χ₀ := χ.primitiveCharacter
          have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
          have hchg : DirichletCharacter.changeLevel hf_dvd χ₀ = χ :=
            χ.changeLevel_primitiveCharacter
          have hne1₀ : χ₀ ≠ 1 := fun h => h1 (by rw [← hchg, h, DirichletCharacter.changeLevel_one])
          have heven₀ : χ₀.Even := by
            change χ₀ (-1) = 1
            have hneg := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd (-1 : (ZMod n)ˣ)
            rw [hchg, Units.val_neg, Units.val_one, cast_neg_one_zmod hf_dvd] at hneg
            exact hneg.symm.trans heven
          have hLne : evenLogSum χ₀ ≠ 0 := hWas.even_ne_zero hf_dvd χ₀ hprim hne1₀ heven₀
          have hdouble :
              ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                (∑ a : (ZMod n)ˣ, C a * (logSinFn n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hfq : f * (n / f) = n := Nat.mul_div_cancel' hf_dvd
            have hq_pos : 0 < n / f := Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hf_dvd)
              (Nat.pos_of_ne_zero (NeZero.ne f))
            have hlt_n : j * (n / f) < n := by
              calc j * (n / f) < f * (n / f) := Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp hj).2 hq_pos
                _ = n := hfq
            have hne0 : ((j * (n / f) : ℕ) : Qn n) ≠ 0 := by
              intro h0
              have := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt hlt_n, ZMod.val_zero] at this
              have := (Finset.mem_Ico.mp hj).1; nlinarith
            rw [hsum_zero _ hne0, mul_zero]
          have hswap :
              ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                (∑ a : (ZMod n)ˣ, C a * (logSinFn n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) =
              ∑ a : (ZMod n)ˣ, C a *
                (∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                  (logSinFn n a ((j * (n / f) : ℕ) : Qn n) : ℂ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hswap] at hdouble
          have hinner : ∀ a : (ZMod n)ˣ,
              ∑ j ∈ Finset.Ico 1 f, χ₀ (j : ZMod f) *
                (logSinFn n a ((j * (n / f) : ℕ) : Qn n) : ℂ) =
              χ⁻¹ (a : ZMod n) * evenLogSum χ₀ := by
            intro a
            let af : (ZMod f)ˣ := ZMod.unitsMap hf_dvd a
            have hχ_eq : χ⁻¹ (a : ZMod n) = χ₀⁻¹ (af : ZMod f) := by
              have h1' : χ (a : ZMod n) = χ₀ (af : ZMod f) := by
                have htmp := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd a
                rw [hchg] at htmp
                simpa [af, ZMod.unitsMap_val] using htmp
              rw [MulChar.inv_apply_eq_inv, MulChar.inv_apply_eq_inv, h1']
            rw [hχ_eq]
            have hterm_val : ∀ j ∈ Finset.Ico 1 f,
                (logSinFn n a ((j * (n / f) : ℕ) : Qn n) : ℂ) =
                  (Real.log (2 * |Real.sin (Real.pi * (((af : ZMod f) * (j : ZMod f)).val : ℝ) / (f : ℝ))|) : ℂ) := by
              intro j hj
              have hfq : f * (n / f) = n := Nat.mul_div_cancel' hf_dvd
              have hq_pos : 0 < n / f := Nat.div_pos
                (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hf_dvd)
                (Nat.pos_of_ne_zero (NeZero.ne f))
              have hlt_n : j * (n / f) < n := by
                calc j * (n / f) < f * (n / f) := Nat.mul_lt_mul_of_pos_right (Finset.mem_Ico.mp hj).2 hq_pos
                  _ = n := hfq
              have hne0 : ((j * (n / f) : ℕ) : Qn n) ≠ 0 := by
                intro h0
                have := congrArg ZMod.val h0
                rw [ZMod.val_natCast_of_lt hlt_n, ZMod.val_zero] at this
                have := (Finset.mem_Ico.mp hj).1; nlinarith
              unfold logSinFn
              rw [if_neg hne0]
              congr 4
              have hval_mul : ((a : ZMod n) * ((j * (n / f) : ℕ) : ZMod n)).val =
                  ((af : ZMod f) * (j : ZMod f)).val * (n / f) := by
                have hcast_a : (af : ZMod f) = ((a : ZMod n).val : ZMod f) := by
                  change (ZMod.cast (a : ZMod n) : ZMod f) = _
                  conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n)]
                  exact ZMod.cast_natCast hf_dvd _
                have hmod_f : ((af : ZMod f) * (j : ZMod f)).val =
                    ((a : ZMod n).val * j) % f := by
                  rw [hcast_a, ← Nat.cast_mul, ZMod.val_natCast]
                have hmod_n : ((a : ZMod n) * ((j * (n / f) : ℕ) : ZMod n)).val =
                    ((a : ZMod n).val * (j * (n / f))) % n := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod n), ← Nat.cast_mul]
                  exact ZMod.val_natCast (n := n) _
                rw [hmod_n, hmod_f, ← mul_assoc]
                have hdiv_mod : (((a : ZMod n).val * j) * (n / f)) % (f * (n / f)) =
                    (((a : ZMod n).val * j) % f) * (n / f) := by
                  rw [mul_comm f (n / f), mul_comm ((a : ZMod n).val * j) (n / f),
                    Nat.mul_mod_mul_left, mul_comm (n / f)]
                rwa [hfq] at hdiv_mod
              rw [hval_mul]
              have hq_ne : ((n / f : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
              have hf_ne : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
              have hn_eq : (n : ℝ) = (f : ℝ) * ((n / f : ℕ) : ℝ) := by exact_mod_cast hfq.symm
              push_cast
              rw [hn_eq]
              field_simp [hq_ne, hf_ne]
            rw [Finset.sum_congr rfl fun j hj => by rw [hterm_val j hj]]
            have hχ_mul : χ₀⁻¹ (af : ZMod f) * χ₀ (af : ZMod f) = 1 := by
              rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply af.isUnit]
            unfold evenLogSum
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => ((af : ZMod f) * (j : ZMod f)).val) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_Ico] at hj ⊢
              refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, ZMod.val_lt _⟩
              have hzj : (j : ZMod f) = 0 := af.isUnit.mul_left_cancel
                (by simpa using (ZMod.val_eq_zero _).mp h0)
              have hv := congrArg ZMod.val hzj
              rw [ZMod.val_natCast_of_lt hj.2, ZMod.val_zero] at hv
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [Finset.mem_Ico] at hj₁ hj₂
              have hz : (af : ZMod f) * (j₁ : ZMod f) = (af : ZMod f) * (j₂ : ZMod f) := by
                rw [← ZMod.natCast_zmod_val ((af : ZMod f) * (j₁ : ZMod f)),
                  ← ZMod.natCast_zmod_val ((af : ZMod f) * (j₂ : ZMod f)), heq]
              have hj := af.isUnit.mul_left_cancel hz
              have hv := congrArg ZMod.val hj
              rwa [ZMod.val_natCast_of_lt hj₁.2, ZMod.val_natCast_of_lt hj₂.2] at hv
            · intro b hb
              simp only [Finset.mem_Ico] at hb
              let jz : ZMod f := (af⁻¹ : (ZMod f)ˣ) * (b : ZMod f)
              have hjz_ne : jz ≠ 0 := fun h0 => by
                have hb0 : (b : ZMod f) = 0 := by
                  have := congrArg (fun z : ZMod f => (af : ZMod f) * z) h0
                  rw [mul_zero] at this
                  simpa [jz, ← mul_assoc, ← Units.val_mul] using this
                have hv := congrArg ZMod.val hb0
                rw [ZMod.val_natCast_of_lt hb.2, ZMod.val_zero] at hv
                omega
              refine ⟨jz.val, Finset.mem_Ico.mpr
                ⟨Nat.pos_of_ne_zero fun h0 => hjz_ne ((ZMod.val_eq_zero _).mp h0), jz.val_lt⟩, ?_⟩
              rw [ZMod.natCast_zmod_val]
              have : (af : ZMod f) * jz = (b : ZMod f) := by
                simp [jz, ← mul_assoc, ← Units.val_mul]
              rw [this, ZMod.val_natCast_of_lt hb.2]
            · intro j _
              rw [ZMod.natCast_zmod_val, map_mul]
              calc χ₀ (j : ZMod f) *
                    (Real.log (2 * |Real.sin (Real.pi * (((af : ZMod f) * (j : ZMod f)).val : ℝ) / (f : ℝ))|) : ℂ)
                  = (χ₀⁻¹ (af : ZMod f) * χ₀ (af : ZMod f)) * χ₀ (j : ZMod f) *
                    (Real.log (2 * |Real.sin (Real.pi * (((af : ZMod f) * (j : ZMod f)).val : ℝ) / (f : ℝ))|) : ℂ) := by
                    rw [hχ_mul, one_mul]
                _ = χ₀⁻¹ (af : ZMod f) * (χ₀ (af : ZMod f) * χ₀ (j : ZMod f) *
                    (Real.log (2 * |Real.sin (Real.pi * (((af : ZMod f) * (j : ZMod f)).val : ℝ) / (f : ℝ))|) : ℂ)) := by
                    ring
          simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul] at hdouble
          exact (mul_eq_zero.mp hdouble).resolve_right hLne
        · -- Odd χ: C is even, χ⁻¹ is odd, sum cancels!
          have hinv_odd : χ⁻¹.Odd := by
            change χ⁻¹ (-1) = -1
            rw [MulChar.inv_apply_eq_inv, hodd, Ring.inverse_eq_inv', inv_neg, inv_one]
          have hneg : ∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n) =
              -(∑ a : (ZMod n)ˣ, C a * χ⁻¹ (a : ZMod n)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ h; exact neg_injective h
            · intro a _; exact ⟨-a, Finset.mem_univ _, neg_neg a⟩
            · intro a _
              rw [hC_even a]
              have h1 : χ⁻¹ ((-a : (ZMod n)ˣ) : ZMod n) = -χ⁻¹ (a : ZMod n) := by
                rw [Units.val_neg]
                exact DirichletCharacter.Odd.eval_neg χ⁻¹ (a : ZMod n) hinv_odd
              rw [h1, mul_neg, neg_neg]
          linear_combination hneg / 2
    intro a
    by_cases ha : a = m1
    · subst ha; exact hc_m1
    · have h0 := fourier_inversion_units C hfourier a.1
      rw [hC_pos a.1 a.2] at h0
      simpa [c', ha] using h0
  have hle := finrank_ge_of_complex_linearIndep E hind
  simpa [Fintype.card_coe, hcm.2.2.1] using hle

theorem lem_4_1_2_rank_and_integral_freeness_proved
    (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (hWas : WashingtonNonvanishing n) :
    IsCompl (UQPlus n) (UQMinus n) ∧
    Module.finrank ℚ (UQPlus n) = n.totient / 2 ∧
    Module.finrank ℚ (UQMinus n) = n.totient / 2 ∧
    Module.finrank ℚ (UQ n) = n.totient ∧
    (∃ b : Module.Basis (kubertSet n) ℤ (UZ n), ∀ x : kubertSet n, b x = uzClass n x.1) ∧
    Module.IsTorsionFree ℤ (UZ n) := by
  have hspan := lem_4_1_1_kubert_span_proved n hn
  have hcompl := uq_isCompl n
  -- Finite-dimensionality of UQ n from spanning by kubertSet n
  haveI : Module.Finite ℚ (UQ n) := by
    refine Module.Finite.of_surjective
      (Fintype.linearCombination ℚ (fun x : kubertSet n => uqClass n x.1)) ?_
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hrange : Set.range (fun x : kubertSet n => uqClass n x.1) =
        uqClass n '' (kubertSet n : Set (Qn n)) := by ext v; simp
    rw [hrange, uqClass_mem_kubert_span n]
  have hplus_ge := even_lower_bound n hn hWas
  have hminus_ge := odd_lower_bound' n hn hWas
  have hsum_eq : Module.finrank ℚ (UQPlus n) + Module.finrank ℚ (UQMinus n) =
      Module.finrank ℚ (UQ n) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (UQPlus n) (UQMinus n)
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have htot_even : 2 ∣ n.totient := by
    rcases Nat.totient_even (by omega : 2 < n) with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hplus_eq : Module.finrank ℚ (UQPlus n) = n.totient / 2 := by omega
  have hminus_eq : Module.finrank ℚ (UQMinus n) = n.totient / 2 := by omega
  have htot_eq : Module.finrank ℚ (UQ n) = n.totient := by omega
  -- Integral freeness: fZ : (kubertSet n → ℤ) →ₗ[ℤ] UZ n is bijective!
  let fZ : (kubertSet n → ℤ) →ₗ[ℤ] UZ n :=
    Fintype.linearCombination ℤ (fun x : kubertSet n => uzClass n x.1)
  have hfZ_surj : Function.Surjective fZ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hrange : Set.range (fun x : kubertSet n => uzClass n x.1) =
        uzClass n '' (kubertSet n : Set (Qn n)) := by ext v; simp
    rw [hrange, hspan.2.1]
  let fQ : (kubertSet n → ℚ) →ₗ[ℚ] UQ n :=
    Fintype.linearCombination ℚ (fun x : kubertSet n => uqClass n x.1)
  have hfQ_surj : Function.Surjective fQ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hrange : Set.range (fun x : kubertSet n => uqClass n x.1) =
        uqClass n '' (kubertSet n : Set (Qn n)) := by ext v; simp
    rw [hrange, uqClass_mem_kubert_span n]
  have hfQ_bij : Function.Bijective fQ := by
    refine ⟨?_, hfQ_surj⟩
    have hdim : Module.finrank ℚ (kubertSet n → ℚ) = Module.finrank ℚ (UQ n) := by
      rw [Module.finrank_pi, Fintype.card_coe, hspan.1, htot_eq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hfQ_surj
  have hfZ_inj : Function.Injective fZ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcQ : fQ (fun x => (c x : ℚ)) = 0 := by
      have hlink : fQ (fun x => (c x : ℚ)) = (1 : ℚ) ⊗ₜ[ℤ] (fZ c) := by
        simp only [fQ, fZ, Fintype.linearCombination_apply, uqClass, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      rw [hlink, hc, TensorProduct.tmul_zero]
    have hcz : (fun x => (c x : ℚ)) = 0 := (injective_iff_map_eq_zero fQ).mp hfQ_bij.1 _ hcQ
    ext x
    have hx : (c x : ℚ) = 0 := congrFun hcz x
    exact Int.cast_eq_zero.mp hx
  let e : (kubertSet n → ℤ) ≃ₗ[ℤ] UZ n := LinearEquiv.ofBijective fZ ⟨hfZ_inj, hfZ_surj⟩
  let b : Module.Basis (kubertSet n) ℤ (UZ n) :=
    (Pi.basisFun ℤ (kubertSet n)).map e
  have hb : ∀ x : kubertSet n, b x = uzClass n x.1 := by
    intro x
    dsimp only [b]
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change fZ (Pi.single x (1 : ℤ)) = uzClass n x.1
    simp [fZ, Fintype.linearCombination_apply, Pi.single_apply]
  have htf : Module.IsTorsionFree ℤ (UZ n) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r u hru
    have hre : r • e.symm u = 0 := by
      rw [← map_smul, hru, map_zero]
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have he0 : e.symm u = 0 := by
        ext x
        have hx := congrFun hre x
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
        exact (mul_eq_zero.mp hx).resolve_left hr
      exact e.symm.injective (he0.trans (map_zero _).symm)
  exact ⟨hcompl, hplus_eq, hminus_eq, htot_eq, ⟨b, hb⟩, htf⟩

/-! ### Part 4: Lemma 4.1(3) — Canonical Gamma surjection and transcendence-degree upper bound -/

/-- If `1 ⊗ m = 0` in `ℚ ⊗_ℤ M`, then `∃ N : ℕ, 0 < N ∧ N • m = 0` in `M`. -/
private theorem exists_pos_nsmul_eq_zero_of_tmul_eq_zero {M : Type*} [AddCommGroup M]
    (m : M) (hm : (1 : ℚ) ⊗ₜ[ℤ] m = 0) :
    ∃ N : ℕ, 0 < N ∧ N • m = 0 := by
  let S : Submonoid ℤ := nonZeroDivisors ℤ
  let L := LocalizedModule S M
  have hden_mem : ∀ q : ℚ, (q.den : ℤ) ∈ S := fun q =>
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr q.den_nz)
  have hzsmul_mk : ∀ (s : S) (c : ℤ) (x : M),
      c • LocalizedModule.mk x s = LocalizedModule.mk (c • x) s := by
    intro s c x
    let g : M →+ L :=
      { toFun := fun y => LocalizedModule.mk y s
        map_zero' := LocalizedModule.zero_mk s
        map_add' := fun a b => by
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp [smul_add, mul_smul] }
    exact (g.map_zsmul c x).symm
  let B : ℚ →ₗ[ℤ] M →ₗ[ℤ] L :=
    { toFun := fun q =>
        { toFun := fun x => LocalizedModule.mk (q.num • x) ⟨(q.den : ℤ), hden_mem q⟩
          map_add' := fun x y => by
            rw [smul_add, LocalizedModule.mk_add_mk]
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp [smul_add, mul_smul]
          map_smul' := fun c x => by
            simp only [RingHom.id_apply]
            rw [hzsmul_mk, smul_comm] }
      map_add' := fun q₁ q₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_smul, Submonoid.coe_mul]
        have hq : ((q₁ + q₂).num : ℤ) * ((q₁.den : ℤ) * (q₂.den : ℤ)) =
            ((q₁ + q₂).den : ℤ) * (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) := by
          have hrat : (q₁ + q₂ : ℚ) = ((q₁.num : ℚ) / q₁.den) + ((q₂.num : ℚ) / q₂.den) := by
            rw [Rat.num_div_den, Rat.num_div_den]
          have hrat' : ((q₁ + q₂).num : ℚ) / (q₁ + q₂).den =
              ((q₁.num : ℚ) * q₂.den + (q₂.num : ℚ) * q₁.den) / ((q₁.den : ℚ) * q₂.den) := by
            rw [Rat.num_div_den (q₁ + q₂), hrat]
            have h1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
            have h2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
            field_simp [h1, h2]
          have h1 : ((q₁ + q₂).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz
          have h2 : (q₁.den : ℚ) * q₂.den ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr q₁.den_nz) (Nat.cast_ne_zero.mpr q₂.den_nz)
          have hcross : ((q₁ + q₂).num : ℚ) * ((q₁.den : ℚ) * q₂.den) =
              ((q₁ + q₂).den : ℚ) * ((q₁.num : ℚ) * q₂.den + (q₂.num : ℚ) * q₁.den) := by
            have := (div_eq_div_iff h1 h2).mp hrat'
            linarith
          exact_mod_cast hcross
        calc ((q₁.den : ℤ) * (q₂.den : ℤ)) • (q₁ + q₂).num • x
            = (((q₁ + q₂).num : ℤ) * ((q₁.den : ℤ) * (q₂.den : ℤ))) • x := by
                rw [← mul_smul, mul_comm]
          _ = (((q₁ + q₂).den : ℤ) * (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ))) • x := by
                rw [hq]
          _ = ((q₁ + q₂).den : ℤ) • (((q₂.den : ℤ) • q₁.num • x) + ((q₁.den : ℤ) • q₂.num • x)) := by
                rw [mul_smul, add_smul, mul_smul, mul_smul, smul_comm (q₂.den : ℤ),
                  smul_comm (q₁.den : ℤ)]
      map_smul' := fun c q => by
        apply LinearMap.ext; intro x
        change LocalizedModule.mk ((c • q).num • x) ⟨((c • q).den : ℤ), hden_mem (c • q)⟩ =
          c • LocalizedModule.mk (q.num • x) ⟨(q.den : ℤ), hden_mem q⟩
        simp only [zsmul_eq_mul]
        rw [hzsmul_mk, smul_smul, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_smul]
        have hq : ((c * q).num : ℤ) * (q.den : ℤ) = ((c * q).den : ℤ) * (c * q.num) := by
          have hrat : ((c * q).num : ℚ) / (c * q).den = (c : ℚ) * (q.num : ℚ) / q.den := by
            rw [Rat.num_div_den, mul_div_assoc, Rat.num_div_den]
          have h1 : ((c * q).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c * q).den_nz
          have h2 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
          have hcross := (div_eq_div_iff h1 h2).mp hrat
          have hcross' : (((c : ℚ) * q).num : ℚ) * (q.den : ℚ) =
              (((c : ℚ) * q).den : ℚ) * ((c : ℚ) * (q.num : ℚ)) := by
            linarith [hcross]
          exact_mod_cast hcross'
        calc (q.den : ℤ) • (c * q).num • x
            = ((c * q).num * (q.den : ℤ)) • x := by rw [← mul_smul, mul_comm]
          _ = (((c * q).den : ℤ) * (c * q.num)) • x := by rw [hq]
          _ = ((c * q).den : ℤ) • (c * q.num) • x := by rw [mul_smul] }
  let Φ : (ℚ ⊗[ℤ] M) →ₗ[ℤ] L := TensorProduct.lift B
  have hΦ0 : Φ ((1 : ℚ) ⊗ₜ[ℤ] m) = 0 := by rw [hm, map_zero]
  have hmk : LocalizedModule.mk m 1 = (0 : L) := by
    have hev : Φ ((1 : ℚ) ⊗ₜ[ℤ] m) = LocalizedModule.mk m 1 := by
      change TensorProduct.lift B ((1 : ℚ) ⊗ₜ[ℤ] m) = _
      rw [TensorProduct.lift.tmul]
      simp [B]
      rfl
    exact hev.symm.trans hΦ0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hmk
  rcases hmk with ⟨u, hu⟩
  simp only [OneMemClass.coe_one, one_smul, smul_zero] at hu
  have hu_ne : (u : ℤ) ≠ 0 := nonZeroDivisors.ne_zero u.2
  refine ⟨(u : ℤ).natAbs, Int.natAbs_pos.mpr hu_ne, ?_⟩
  rcases Int.natAbs_eq (u : ℤ) with hpos | hneg
  · have : ((u : ℤ).natAbs : ℤ) • m = 0 := by rw [← hpos]; exact hu
    simpa [natCast_zsmul] using this
  · have : -(((u : ℤ).natAbs : ℤ) • m) = 0 := by rw [← neg_smul, ← hneg]; exact hu
    have h0 := neg_eq_zero.mp this
    simpa [natCast_zsmul] using h0

theorem lem_4_1_3_gamma_upper_bound_proved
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
        ((1 + n.totient / 2 : ℕ) : Cardinal) := by
  set Ksub := multRelKernel (Qbar := Qbar) v ⊔ Submodule.span ℤ {Pi.single (0 : Fin n) (1 : ℤ)}
  have hmk_e0 : (Submodule.Quotient.mk (Pi.single (0 : Fin n) (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) = 0 :=
    (Submodule.Quotient.mk_eq_zero Ksub).mpr (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hmk_R : ∀ w ∈ relationLattice n hn,
      (Submodule.Quotient.mk w : (Fin n → ℤ) ⧸ Ksub) = 0 := fun w hw =>
    (Submodule.Quotient.mk_eq_zero Ksub).mpr (Submodule.mem_sup_left (hrel hw))
  have hgamma_odd : ∀ x : Qn n, gammaQuotClass (Qbar := Qbar) v (-x) =
      -gammaQuotClass (Qbar := Qbar) v x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, gammaQuotClass]
    · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      unfold gammaQuotClass
      rw [if_neg hnx, if_neg hx]
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero _).mp h0)
      have hx_lt : x.val < n := x.val_lt
      have hneg_val : (-x).val = n - x.val := by
        rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
      have hsum0 : (Submodule.Quotient.mk (Pi.single ⟨(-x).val, (-x).val_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) +
          Submodule.Quotient.mk (Pi.single ⟨x.val, hx_lt⟩ (1 : ℤ)) = 0 := by
        rw [← Submodule.Quotient.mk_add]
        by_cases hle : x.val ≤ n / 2
        · have hr : reflVec n hn x.val (by omega) hle ∈ relationLattice n hn :=
            Submodule.subset_span (Or.inl ⟨x.val, by omega, hle, rfl⟩)
          have h0 := hmk_R _ hr
          have hvec : Pi.single ⟨(-x).val, (-x).val_lt⟩ (1 : ℤ) +
              Pi.single ⟨x.val, hx_lt⟩ (1 : ℤ) =
              reflVec n hn x.val (by omega) hle + Pi.single (0 : Fin n) (1 : ℤ) := by
            ext i
            simp only [reflVec, Pi.add_apply, Pi.neg_apply, Pi.single_apply, Fin.ext_iff, hneg_val]
            by_cases h0' : i.val = 0 <;> by_cases ha' : i.val = x.val <;>
              by_cases hna' : i.val = n - x.val <;> simp [h0', ha', hna'] <;> omega
          rw [hvec, Submodule.Quotient.mk_add, h0, hmk_e0, add_zero]
        · have hle' : n - x.val ≤ n / 2 := by omega
          have hr : reflVec n hn (n - x.val) (by omega) hle' ∈ relationLattice n hn :=
            Submodule.subset_span (Or.inl ⟨n - x.val, by omega, hle', rfl⟩)
          have h0 := hmk_R _ hr
          have hvec : Pi.single ⟨(-x).val, (-x).val_lt⟩ (1 : ℤ) +
              Pi.single ⟨x.val, hx_lt⟩ (1 : ℤ) =
              reflVec n hn (n - x.val) (by omega) hle' + Pi.single (0 : Fin n) (1 : ℤ) := by
            ext i
            simp only [reflVec, Pi.add_apply, Pi.neg_apply, Pi.single_apply, Fin.ext_iff, hneg_val]
            have hsub : n - (n - x.val) = x.val := by omega
            rw [hsub]
            by_cases h0' : i.val = 0 <;> by_cases ha' : i.val = x.val <;>
              by_cases hna' : i.val = n - x.val <;> simp [h0', ha', hna'] <;> omega
          rw [hvec, Submodule.Quotient.mk_add, h0, hmk_e0, add_zero]
      have htmul0 : (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨(-x).val, (-x).val_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) +
          (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨x.val, hx_lt⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) = 0 := by
        rw [← TensorProduct.tmul_add, hsum0, TensorProduct.tmul_zero]
      exact eq_neg_of_add_eq_zero_left htmul0
  have hgamma_half_zero : ∀ h2 : 2 ∣ n,
      (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨n / 2, by omega⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) = 0 := by
    intro h2
    have hneg_half : -((n / 2 : ℕ) : Qn n) = ((n / 2 : ℕ) : Qn n) := by
      have hsum : ((n / 2 : ℕ) : Qn n) + ((n / 2 : ℕ) : Qn n) = 0 := by
        rw [← Nat.cast_add]
        have : n / 2 + n / 2 = n := by omega
        rw [this, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum |>.symm
    have ho := hgamma_odd ((n / 2 : ℕ) : Qn n)
    rw [hneg_half] at ho
    have hhalf_ne0 : ((n / 2 : ℕ) : Qn n) ≠ 0 := by
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega : n / 2 < n), ZMod.val_zero] at this
      omega
    have h2z : (2 : ℚ) • gammaQuotClass (Qbar := Qbar) v ((n / 2 : ℕ) : Qn n) = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [ho]
      exact add_neg_cancel _
    have h0 := (smul_eq_zero.mp h2z).resolve_left (by norm_num)
    unfold gammaQuotClass at h0
    rw [if_neg hhalf_ne0] at h0
    have hval : (((n / 2 : ℕ) : Qn n)).val = n / 2 := ZMod.val_natCast_of_lt (by omega)
    simpa [hval] using h0
  have hgamma_dist : ∀ m : ℕ, m ∣ n → ∀ x : Qn n, (∃ y : Qn n, (m : Qn n) * y = x) →
      ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = x),
        gammaQuotClass (Qbar := Qbar) v y = gammaQuotClass (Qbar := Qbar) v x := by
    intro m hm x hx
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0] at hm; exact NeZero.ne n (zero_dvd_iff.mp hm)
    by_cases hm1 : m = 1
    · subst hm1
      have hfilt : Finset.univ.filter (fun y : Qn n => ((1 : ℕ) : Qn n) * y = x) = {x} := by
        ext y; simp
      rw [hfilt, Finset.sum_singleton]
    · have hm2 : 2 ≤ m := by omega
      by_cases hx0 : x = 0
      · subst hx0
        have hsum_neg :
            ∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0),
              gammaQuotClass (Qbar := Qbar) v y =
            -(∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0),
              gammaQuotClass (Qbar := Qbar) v y) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [mul_neg, hy, neg_zero]
          · intro _ _ _ _ h; exact neg_inj.mp h
          · intro y hy
            refine ⟨-y, ?_, neg_neg y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [mul_neg, hy, neg_zero]
          · intro y _; rw [hgamma_odd, neg_neg]
        have h2z : (2 : ℚ) • (∑ y ∈ Finset.univ.filter (fun y : Qn n => (m : Qn n) * y = 0),
            gammaQuotClass (Qbar := Qbar) v y) = 0 := by
          rw [two_smul]
          conv_lhs => rhs; rw [hsum_neg]
          exact add_neg_cancel _
        rw [(smul_eq_zero.mp h2z).resolve_left (by norm_num)]
        simp [gammaQuotClass]
      · obtain ⟨hm_dvd_x, hfib⟩ := zmod_fiber_explicit hm hm_pos hx
        set b := x.val / m
        set q := n / m
        have hmq : m * q = n := Nat.mul_div_cancel' hm
        have hmb : m * b = x.val := Nat.mul_div_cancel' hm_dvd_x
        have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero _).mp h0)
        have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun h0 => by rw [h0, mul_zero] at hmb; omega
        have hb2 : b < n / m := by
          have hlt : m * b < m * q := by rw [hmb, hmq]; exact x.val_lt
          exact (Nat.mul_lt_mul_left hm_pos).mp hlt
        have hlt_n : ∀ k ∈ Finset.range m, b + k * q < n := by
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hle : k * q + q ≤ m * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hk'
          have hb_lt : b < q := hb2
          linarith [hmq, hb_lt]
        have hg_mem : gaussVec n hn m b hm hm2 hb1 hb2 ∈ relationLattice n hn :=
          Submodule.subset_span (Or.inr ⟨m, b, hm, hm2, hb1, hb2, rfl⟩)
        have hg0 : (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (gaussVec n hn m b hm hm2 hb1 hb2) :
            (Fin n → ℤ) ⧸ Ksub) = 0 := by
          rw [hmk_R _ hg_mem, TensorProduct.tmul_zero]
        rw [hfib, Finset.sum_image]
        · have hterm : ∀ (k : ℕ) (hk : k ∈ Finset.range m),
              gammaQuotClass (Qbar := Qbar) v ((b + k * q : ℕ) : Qn n) =
                (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single ⟨b + k * q, hlt_n k hk⟩ (1 : ℤ)) :
                  (Fin n → ℤ) ⧸ Ksub) := by
            intro k hk
            have hlt_k := hlt_n k hk
            have hne_z : ((b + k * q : ℕ) : Qn n) ≠ 0 := by
              intro h0
              have := congrArg ZMod.val h0
              rw [ZMod.val_natCast_of_lt hlt_k, ZMod.val_zero] at this
              have := Nat.add_pos_left (by omega : 0 < b) (k * q)
              omega
            unfold gammaQuotClass
            rw [if_neg hne_z]
            have hval : (((b + k * q : ℕ) : Qn n)).val = b + k * q := ZMod.val_natCast_of_lt hlt_k
            have hval' : ((b : Qn n) + (k : Qn n) * (q : Qn n)).val = b + k * q := by
              rw [← Nat.cast_mul, ← Nat.cast_add]; exact hval
            congr 2; ext i; simp [Pi.single_apply, Fin.ext_iff, hval']
          have h0_fin : (⟨0, by omega⟩ : Fin n) = (0 : Fin n) := Fin.ext rfl
          -- Expand gaussVec in ℚ ⊗_ℤ (ℤ^n / Ksub)
          have hlead0 : (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk
              (if m % 2 = 1 then
                -((m - 1 : ℤ) / 2) • Pi.single ⟨0, by omega⟩ (1 : ℤ)
              else
                -((m - 2 : ℤ) / 2) • Pi.single ⟨0, by omega⟩ (1 : ℤ) -
                  Pi.single ⟨n / 2, by omega⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) = 0 := by
            split_ifs with hodd_m
            · rw [h0_fin, Submodule.Quotient.mk_smul, hmk_e0, smul_zero, TensorProduct.tmul_zero]
            · have h2n : 2 ∣ n := dvd_trans (by omega : 2 ∣ m) hm
              rw [h0_fin, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hmk_e0, smul_zero,
                zero_sub, TensorProduct.tmul_neg, hgamma_half_zero h2n, neg_zero]
          have hgauss_expand :
              (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (gaussVec n hn m b hm hm2 hb1 hb2) :
                (Fin n → ℤ) ⧸ Ksub) =
              (∑ k ∈ Finset.range m, gammaQuotClass (Qbar := Qbar) v ((b + k * q : ℕ) : Qn n)) -
                gammaQuotClass (Qbar := Qbar) v x := by
            unfold gaussVec
            rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add, TensorProduct.tmul_sub,
              TensorProduct.tmul_add, hlead0, zero_add]
            congr 1
            · have hsum_mk : (Submodule.Quotient.mk (∑ k ∈ (Finset.range m).attach,
                  Pi.single ⟨b + k.1 * (n / m), by
                    have hk : k.1 < m := Finset.mem_range.mp k.2
                    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm
                    have hle : k.1 * (n / m) + (n / m) ≤ m * (n / m) := by
                      rw [← Nat.succ_mul]
                      exact Nat.mul_le_mul_right (n / m) hk
                    omega⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) =
                  ∑ k ∈ (Finset.range m).attach, (Submodule.Quotient.mk (Pi.single ⟨b + k.1 * q, hlt_n k.1 k.2⟩ (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) := by
                change Ksub.mkQ _ = _
                rw [map_sum]
                refine Finset.sum_congr rfl fun k _ => rfl
              rw [hsum_mk, TensorProduct.tmul_sum]
              rw [← Finset.sum_attach (Finset.range m)]
              refine Finset.sum_congr rfl fun k _ => (hterm k.1 k.2).symm
            · unfold gammaQuotClass
              rw [if_neg hx0]
              congr 2; ext i; simp [Pi.single_apply, Fin.ext_iff, hmb]
          rw [hgauss_expand] at hg0
          exact sub_eq_zero.mp hg0
        · intro k₁ hk₁ k₂ hk₂ heq
          have hval := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (hlt_n k₁ hk₁), ZMod.val_natCast_of_lt (hlt_n k₂ hk₂)] at hval
          have hq_pos : 0 < q := by omega
          exact Nat.eq_of_mul_eq_mul_right hq_pos (by omega)
  let γQ : UQ n →ₗ[ℚ] gammaQuotSpace (Qbar := Qbar) v :=
    liftDistToUQ (gammaQuotClass (Qbar := Qbar) v) hgamma_dist
  let φ : UQMinus n →ₗ[ℚ] gammaQuotSpace (Qbar := Qbar) v :=
    γQ.comp (UQMinus n).subtype
  have hφ_eval : ∀ x : Qn n,
      φ ⟨uqOddProj n x, uqOddProj_mem_UQMinus n x⟩ = gammaQuotClass (Qbar := Qbar) v x := by
    intro x
    simp only [φ, γQ, LinearMap.comp_apply, Submodule.coe_subtype, uqOddProj, map_smul, map_sub,
      liftDistToUQ_uqClass, hgamma_odd x, sub_neg_eq_add]
    rw [← two_smul ℚ, smul_smul]; norm_num
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro w _
    refine TensorProduct.inductionOn (motive := fun w => w ∈ LinearMap.range φ) w ?_ ?_
    · intro q u
      refine Submodule.Quotient.induction_on _ u fun f => ?_
      have hf : f = ∑ i : Fin n, f i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf]
      have hmk_sum : (Submodule.Quotient.mk (∑ i : Fin n, f i • Pi.single i (1 : ℤ)) :
          (Fin n → ℤ) ⧸ Ksub) =
          ∑ i : Fin n, f i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) := by
        change Ksub.mkQ (∑ i : Fin n, f i • Pi.single i (1 : ℤ)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
      rw [hmk_sum, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsmul : q ⊗ₜ[ℤ] (f i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub)) =
          (q * (f i : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub)) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
        congr 1; ring
      rw [hsmul]
      refine Submodule.smul_mem _ _ ?_
      by_cases hi0 : i.val = 0
      · have hi_eq : i = (0 : Fin n) := Fin.ext hi0
        rw [hi_eq, hmk_e0, TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · have hx_ne : ((i.val : ℕ) : Qn n) ≠ 0 := by
          intro h0
          have := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_zero] at this
          exact hi0 this
        refine ⟨⟨uqOddProj n (i.val : Qn n), uqOddProj_mem_UQMinus n _⟩, ?_⟩
        rw [hφ_eval]
        unfold gammaQuotClass
        rw [if_neg hx_ne]
        have hval : ((i.val : ℕ) : Qn n).val = i.val := ZMod.val_natCast_of_lt i.isLt
        congr 2; ext j; simp [Pi.single_apply, Fin.ext_iff, hval]
    · intro a b ha hb; exact Submodule.add_mem _ ha hb
  have hrank := lem_4_1_2_rank_and_integral_freeness_proved n hn hWas
  haveI : Module.Finite ℚ (UQ n) := by
    refine Module.Finite.of_surjective
      (Fintype.linearCombination ℚ (fun x : kubertSet n => uqClass n x.1)) ?_
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    have hrange : Set.range (fun x : kubertSet n => uqClass n x.1) =
        uqClass n '' (kubertSet n : Set (Qn n)) := by ext w; simp
    rw [hrange, uqClass_mem_kubert_span n]
  have hfin_le : Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) ≤ n.totient / 2 := by
    rw [← hrank.2.2.1]
    exact LinearMap.finrank_le_finrank_of_surjective hφ_surj
  -- Transcendence degree upper bound ≤ 1 + finrank (gammaQuotSpace v)
  haveI : Module.Finite ℚ (gammaQuotSpace (Qbar := Qbar) v) :=
    Module.Finite.of_surjective φ hφ_surj
  let gvec : Fin n → gammaQuotSpace (Qbar := Qbar) v := fun i =>
    (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub)
  have hgvec_span : Submodule.span ℚ (Set.range gvec) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine TensorProduct.inductionOn (motive := fun w => w ∈ Submodule.span ℚ (Set.range gvec)) w
      ?_ ?_
    · intro q u
      refine Submodule.Quotient.induction_on _ u fun f => ?_
      have hf : f = ∑ i : Fin n, f i • Pi.single i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf]
      have hmk_sum : (Submodule.Quotient.mk (∑ i : Fin n, f i • Pi.single i (1 : ℤ)) :
          (Fin n → ℤ) ⧸ Ksub) =
          ∑ i : Fin n, f i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) := by
        change Ksub.mkQ (∑ i : Fin n, f i • Pi.single i (1 : ℤ)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
      rw [hmk_sum, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hsmul : q ⊗ₜ[ℤ] (f i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub)) =
          (q * (f i : ℚ)) • gvec i := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, zsmul_eq_mul]
        show (f i * q) ⊗ₜ[ℤ] _ = (q * (f i : ℚ) * 1) ⊗ₜ[ℤ] _
        congr 1; ring
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro a b ha hb; exact Submodule.add_mem _ ha hb
  -- Choose a basis subset of Set.range gvec, indexed by a Finset I ⊆ Fin n of card ≤ finrank
  classical
  obtain ⟨s_vec, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℚ (Set.range gvec)
  have hs_fin : s_vec.Finite := (Set.finite_range gvec).subset hs_sub
  letI : Fintype s_vec := hs_fin.fintype
  have hs_card_le : s_vec.toFinset.card ≤ Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) := by
    have hle := hs_ind.fintype_card_le_finrank
    have hce : s_vec.toFinset.card = Fintype.card s_vec := Set.toFinset_card s_vec
    rw [hce]
    exact hle
  let pickIdx : gammaQuotSpace (Qbar := Qbar) v → Fin n := fun w =>
    if hw : w ∈ Set.range gvec then hw.choose else (0 : Fin n)
  let I : Finset (Fin n) := s_vec.toFinset.image pickIdx
  have hI_card : I.card ≤ Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) :=
    le_trans Finset.card_image_le hs_card_le
  have hI_span : Submodule.span ℚ (gvec '' (I : Set (Fin n))) = ⊤ := by
    rw [eq_top_iff, ← hgvec_span, ← hs_span, Submodule.span_le]
    intro w hw
    apply Submodule.subset_span
    refine ⟨pickIdx w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hs_fin.mem_toFinset.mpr hw, rfl⟩), ?_⟩
    have hwr : w ∈ Set.range gvec := hs_sub hw
    simp only [pickIdx, hwr, ↓reduceDIte]
    exact hwr.choose_spec
  -- Build the ambient field K = Qbar(v₀, ..., v_{n-1}) and its finite generating subset S_fin
  let Kfield := IntermediateField.adjoin Qbar (Set.range (fun i : Fin n => (v i : L)))
  let vK : Fin n → Kfield := fun i =>
    ⟨(v i : L), IntermediateField.subset_adjoin Qbar _ ⟨i, rfl⟩⟩
  let I0 : Finset (Fin n) := insert (0 : Fin n) I
  let S_fin : Finset Kfield := I0.image vK
  have hS_card : S_fin.card ≤ 1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) := by
    have h1 : S_fin.card ≤ I0.card := Finset.card_image_le
    have h2 : I0.card ≤ I.card + 1 := Finset.card_insert_le (0 : Fin n) I
    omega
  let A_sub : Subalgebra Qbar Kfield := Algebra.adjoin Qbar (S_fin : Set Kfield)
  let F_sub : IntermediateField Qbar Kfield := IntermediateField.adjoin Qbar (S_fin : Set Kfield)
  have hA_le_F : (A_sub : Set Kfield) ⊆ (F_sub : Set Kfield) := by
    intro x hx
    change x ∈ F_sub.toSubalgebra
    have hle : A_sub ≤ F_sub.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      exact IntermediateField.subset_adjoin Qbar _ hy
    exact hle hx
  -- Every generator vK j is algebraic over F_sub!
  have hvK_alg_F : ∀ j : Fin n, IsAlgebraic F_sub (vK j) := by
    intro j
    have hmem : gvec j ∈ Submodule.span ℚ (gvec '' (I : Set (Fin n))) := by
      rw [hI_span]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
    rcases hmem with ⟨c, hc_supp, hc_eq⟩
    let D : ℕ := ∏ i ∈ c.support, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
    have hden_dvd : ∀ i ∈ c.support, (c i).den ∣ D := fun i hi =>
      Finset.dvd_prod_of_mem (fun k => (c k).den) hi
    let a : Fin n → ℤ := fun i =>
      if i ∈ c.support then (c i).num * ((D / (c i).den : ℕ) : ℤ) else 0
    have ha_rat : ∀ i ∈ c.support, (a i : ℚ) = (D : ℚ) * c i := by
      intro i hi
      simp only [a, hi, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      have hmul : (c i).den * (D / (c i).den) = D := Nat.mul_div_cancel' (hden_dvd i hi)
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      have hmulQ : ((c i).den : ℚ) * ((D / (c i).den : ℕ) : ℚ) = (D : ℚ) := by exact_mod_cast hmul
      have hrat_ci : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := (Rat.num_div_den (c i)).symm
      conv_rhs => rw [hrat_ci]
      field_simp [hden_ne]
      rw [mul_assoc, mul_comm ((D / (c i).den : ℕ) : ℚ), hmulQ]
    let diffZ : Fin n → ℤ := (D : ℤ) • Pi.single j (1 : ℤ) - ∑ i ∈ c.support, a i • Pi.single i (1 : ℤ)
    have htmul0 : (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk diffZ : (Fin n → ℤ) ⧸ Ksub) = 0 := by
      have hexp : (1 : ℚ) ⊗ₜ[ℤ] (Submodule.Quotient.mk diffZ : (Fin n → ℤ) ⧸ Ksub) =
          (D : ℚ) • gvec j - ∑ i ∈ c.support, (a i : ℚ) • gvec i := by
        have hmk_diff : (Submodule.Quotient.mk diffZ : (Fin n → ℤ) ⧸ Ksub) =
            (D : ℤ) • (Submodule.Quotient.mk (Pi.single j (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) -
              ∑ i ∈ c.support, a i • (Submodule.Quotient.mk (Pi.single i (1 : ℤ)) : (Fin n → ℤ) ⧸ Ksub) := by
          change Ksub.mkQ ((D : ℤ) • Pi.single j (1 : ℤ) - ∑ i ∈ c.support, a i • Pi.single i (1 : ℤ)) = _
          simp only [map_sub, map_zsmul, map_sum, Submodule.mkQ_apply]
        rw [hmk_diff, TensorProduct.tmul_sub]
        congr 1
        · rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
        · rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      rw [hexp]
      have hsum_eq : ∑ i ∈ c.support, (a i : ℚ) • gvec i = (D : ℚ) • gvec j := by
        calc ∑ i ∈ c.support, (a i : ℚ) • gvec i
            = ∑ i ∈ c.support, ((D : ℚ) * c i) • gvec i :=
                Finset.sum_congr rfl fun i hi => by rw [ha_rat i hi]
          _ = (D : ℚ) • (∑ i ∈ c.support, c i • gvec i) := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
          _ = (D : ℚ) • gvec j := by
                have hlc : ∑ i ∈ c.support, c i • gvec i = Finsupp.linearCombination ℚ gvec c := by
                  simp [Finsupp.linearCombination_apply, Finsupp.sum]
                rw [hlc, hc_eq]
      rw [hsum_eq, sub_self]
    obtain ⟨M, hM_pos, hM_zero⟩ :=
      exists_pos_nsmul_eq_zero_of_tmul_eq_zero (Submodule.Quotient.mk diffZ : (Fin n → ℤ) ⧸ Ksub) htmul0
    have hM_mem : (M : ℤ) • diffZ ∈ Ksub := by
      have hq : (Submodule.Quotient.mk ((M : ℤ) • diffZ) : (Fin n → ℤ) ⧸ Ksub) = 0 := by
        rw [Submodule.Quotient.mk_smul, natCast_zsmul]
        exact hM_zero
      exact (Submodule.Quotient.mk_eq_zero Ksub).mp hq
    rw [Submodule.mem_sup] at hM_mem
    rcases hM_mem with ⟨w, hw_ker, z0, hz0_span, hwz⟩
    rw [Submodule.mem_span_singleton] at hz0_span
    rcases hz0_span with ⟨k0, rfl⟩
    rcases hw_ker with ⟨q, hq_eq⟩
    set N := M * D with hN_def
    have hN_pos : 0 < N := Nat.mul_pos hM_pos hD_pos
    let δ' : Fin n → ℤ := k0 • Pi.single (0 : Fin n) (1 : ℤ) +
      ∑ i ∈ c.support, ((M : ℤ) * a i) • Pi.single i (1 : ℤ)
    have hw_eq : w = (N : ℤ) • Pi.single j (1 : ℤ) - δ' := by
      have h1 : (M : ℤ) • diffZ = (N : ℤ) • Pi.single j (1 : ℤ) -
          ∑ i ∈ c.support, ((M : ℤ) * a i) • Pi.single i (1 : ℤ) := by
        dsimp [diffZ]
        rw [smul_sub, smul_smul, ← Nat.cast_mul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      rw [h1] at hwz
      ext i
      have hi := congrFun hwz i
      simp only [δ', Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    have hsupp_δ' : ∀ i : Fin n, i ∉ I0 → δ' i = 0 := by
      intro i hi
      have hi0 : i ≠ 0 := fun h => hi (h ▸ Finset.mem_insert_self 0 I)
      have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
      have hic : i ∉ c.support := fun h => hiI (Finset.mem_coe.mp (hc_supp h))
      simp only [δ', Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.single_apply]
      have h1 : (if i = 0 then (1 : ℤ) else 0) = 0 := by simp [hi0]
      have h2 : ∑ k ∈ c.support, ((M : ℤ) * a k) • (if i = k then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hik : i ≠ k := fun h => hic (h ▸ hk)
        simp [hik]
      rw [h1, smul_zero, h2, add_zero]
    -- Compute vK j ^ N in F_sub!
    have hpow_L : ((v j : L) ^ N) =
        algebraMap Qbar L (q : Qbar) * ∏ i ∈ I0, ((v i : L) ^ (δ' i)) := by
      have hsplit : laurentEval (fun i => (v i : L)) w =
          (v j : L) ^ N * (∏ i : Fin n, (v i : L) ^ (δ' i))⁻¹ := by
        unfold laurentEval
        have hterm : ∀ i : Fin n, (v i : L) ^ (w i) =
            (v i : L) ^ ((((N : ℤ) • (Pi.single j (1 : ℤ) : Fin n → ℤ)) i : ℤ)) *
              ((v i : L) ^ (δ' i))⁻¹ := by
          intro i
          rw [hw_eq, Pi.sub_apply, zpow_sub₀ (v i).ne_zero, div_eq_mul_inv]
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
        congr 1
        have hsing : ∀ i : Fin n,
            (v i : L) ^ ((((N : ℤ) • (Pi.single j (1 : ℤ) : Fin n → ℤ)) i : ℤ)) =
              if i = j then (v j : L) ^ N else 1 := by
          intro i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp only [hsing, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hprod_I0 : ∏ i : Fin n, (v i : L) ^ (δ' i) = ∏ i ∈ I0, (v i : L) ^ (δ' i) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ I0) fun i _ hi => ?_
        rw [hsupp_δ' i hi, zpow_zero]
      rw [hsplit, hprod_I0] at hq_eq
      have hne : ∏ i ∈ I0, (v i : L) ^ (δ' i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (v i).ne_zero
      have := congrArg (· * ∏ i ∈ I0, (v i : L) ^ (δ' i)) hq_eq
      simpa [mul_assoc, inv_mul_cancel₀ hne] using this.symm
    let rhsK : Kfield := algebraMap Qbar Kfield (q : Qbar) * ∏ i ∈ I0, (vK i) ^ (δ' i)
    have hrhs_mem : rhsK ∈ F_sub := by
      refine F_sub.mul_mem (F_sub.algebraMap_mem _) ?_
      refine F_sub.prod_mem fun i hi => ?_
      refine zpow_mem ?_ _
      exact IntermediateField.subset_adjoin Qbar _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have hpow_K : (vK j) ^ N = rhsK := by
      apply Subtype.ext
      have hcoe : ((vK j) ^ N : Kfield).1 = (v j : L) ^ N := by simp [vK]
      have hrhs_coe : (rhsK : L) = algebraMap Qbar L (q : Qbar) * ∏ i ∈ I0, ((v i : L) ^ (δ' i)) := by
        dsimp [rhsK]
        show (algebraMap Qbar L (q : Qbar)) * (Kfield.val (∏ i ∈ I0, (vK i) ^ (δ' i))) = _
        congr 1
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => map_zpow₀ Kfield.val (vK i) (δ' i)
      rw [hcoe, hrhs_coe]
      exact hpow_L
    refine ⟨Polynomial.X ^ N - Polynomial.C ⟨rhsK, hrhs_mem⟩, ?_, ?_⟩
    · intro h0
      have hcoeff := congrArg (fun p : Polynomial F_sub => p.coeff N) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C,
        Polynomial.coeff_zero] at hcoeff
      have hN0 : N ≠ 0 := ne_of_gt hN_pos
      simp [hN0] at hcoeff
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
      change (vK j) ^ N - rhsK = 0
      rw [hpow_K, sub_self]
  -- All of Kfield is algebraic over F_sub!
  have hK_alg_F : Algebra.IsAlgebraic F_sub Kfield := by
    let algSub : IntermediateField Qbar Kfield :=
      { carrier := { x : Kfield | IsAlgebraic F_sub x }
        mul_mem' := fun hx hy => IsAlgebraic.mul hx hy
        add_mem' := fun hx hy => IsAlgebraic.add hx hy
        inv_mem' := fun _ hx => IsAlgebraic.inv hx
        algebraMap_mem' := fun r => isAlgebraic_algebraMap (⟨algebraMap Qbar Kfield r, F_sub.algebraMap_mem r⟩ : F_sub) }
    have htop : algSub = ⊤ := by
      rw [eq_top_iff]
      intro x _
      -- x.1 ∈ IntermediateField.adjoin Qbar (Set.range (fun i => (v i : L)))
      let algL : IntermediateField Qbar L :=
        { carrier := { y : L | ∃ hy : y ∈ Kfield, (⟨y, hy⟩ : Kfield) ∈ algSub }
          mul_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨Kfield.mul_mem ha hb, algSub.mul_mem ha' hb'⟩
          add_mem' := by
            rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
            exact ⟨Kfield.add_mem ha hb, algSub.add_mem ha' hb'⟩
          inv_mem' := by
            rintro a ⟨ha, ha'⟩
            exact ⟨Kfield.inv_mem ha, algSub.inv_mem ha'⟩
          algebraMap_mem' := fun r => ⟨Kfield.algebraMap_mem r, algSub.algebraMap_mem r⟩ }
      have hle : Kfield ≤ algL := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact ⟨(vK j).2, hvK_alg_F j⟩
      obtain ⟨_, hx'⟩ := hle x.2
      exact hx'
    exact ⟨fun x => by
      have : x ∈ algSub := by rw [htop]; trivial
      exact this⟩
  -- F_sub is algebraic over A_sub (every element of IntermediateField.adjoin Qbar S is a fraction of A_sub)!
  let _ : Algebra A_sub F_sub := RingHom.toAlgebra
    { toFun := fun a => ⟨a.1, hA_le_F a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have : IsScalarTower A_sub F_sub Kfield :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hF_alg_A : Algebra.IsAlgebraic A_sub F_sub := by
    let fracSub : IntermediateField Qbar Kfield :=
      { carrier := { x : Kfield | ∃ a ∈ A_sub, ∃ b ∈ A_sub, b ≠ 0 ∧ b * x = a }
        mul_mem' := by
          rintro x y ⟨a1, ha1, b1, hb1, hb1_ne, h1⟩ ⟨a2, ha2, b2, hb2, hb2_ne, h2⟩
          refine ⟨a1 * a2, A_sub.mul_mem ha1 ha2, b1 * b2, A_sub.mul_mem hb1 hb2,
            mul_ne_zero hb1_ne hb2_ne, ?_⟩
          calc (b1 * b2) * (x * y) = (b1 * x) * (b2 * y) := by ring
            _ = a1 * a2 := by rw [h1, h2]
        add_mem' := by
          rintro x y ⟨a1, ha1, b1, hb1, hb1_ne, h1⟩ ⟨a2, ha2, b2, hb2, hb2_ne, h2⟩
          refine ⟨a1 * b2 + a2 * b1, A_sub.add_mem (A_sub.mul_mem ha1 hb2) (A_sub.mul_mem ha2 hb1),
            b1 * b2, A_sub.mul_mem hb1 hb2, mul_ne_zero hb1_ne hb2_ne, ?_⟩
          calc (b1 * b2) * (x + y) = (b1 * x) * b2 + (b2 * y) * b1 := by ring
            _ = a1 * b2 + a2 * b1 := by rw [h1, h2]
        inv_mem' := by
          rintro x ⟨a, ha, b, hb, hb_ne, h⟩
          by_cases ha0 : a = 0
          · subst ha0
            have hx0 : x = 0 := (mul_eq_zero.mp h).resolve_left hb_ne
            rw [hx0, inv_zero]
            exact ⟨0, A_sub.zero_mem, 1, A_sub.one_mem, one_ne_zero, by simp⟩
          · refine ⟨b, hb, a, ha, ha0, ?_⟩
            have hx_ne : x ≠ 0 := fun hx0 => ha0 (by rw [hx0, mul_zero] at h; exact h.symm)
            rw [← h, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
        algebraMap_mem' := fun r => ⟨algebraMap Qbar Kfield r, A_sub.algebraMap_mem r,
          1, A_sub.one_mem, one_ne_zero, one_mul _⟩ }
    have hFle : F_sub ≤ fracSub := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      exact ⟨y, Algebra.subset_adjoin hy, 1, A_sub.one_mem, one_ne_zero, one_mul y⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb_ne, hbx⟩ := hFle x.2
    refine ⟨Polynomial.C ⟨b, hb⟩ * Polynomial.X - Polynomial.C ⟨a, ha⟩, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial A_sub => p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, ↓reduceIte,
        mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
      exact hb_ne (congrArg Subtype.val hc)
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      apply Subtype.ext
      change b * x.1 - a = 0
      rw [hbx, sub_self]
  have : Algebra.IsAlgebraic F_sub Kfield := hK_alg_F
  have : Algebra.IsAlgebraic A_sub F_sub := hF_alg_A
  have : Algebra.IsAlgebraic A_sub Kfield := Algebra.IsAlgebraic.trans A_sub F_sub Kfield
  have htrdeg_le : Algebra.trdeg Qbar Kfield ≤
      ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) := by
    calc Algebra.trdeg Qbar Kfield ≤ #(S_fin : Set Kfield) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk Qbar (S_fin : Set Kfield)
      _ = (S_fin.card : Cardinal) := by simp
      _ ≤ ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) := by
          exact_mod_cast hS_card
  have hcard_le : ((1 + Module.finrank ℚ (gammaQuotSpace (Qbar := Qbar) v) : ℕ) : Cardinal) ≤
      ((1 + n.totient / 2 : ℕ) : Cardinal) := by
    exact_mod_cast Nat.add_le_add_left hfin_le 1
  exact ⟨φ, hφ_surj, hφ_eval, hfin_le, htrdeg_le, hcard_le⟩

end RohrlichLang.Proofs
