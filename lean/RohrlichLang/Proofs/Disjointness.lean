/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import RohrlichLang.Defs.Core
import RohrlichLang.Proofs.Goursat

noncomputable section

namespace RohrlichLang.Proofs

open scoped BigOperators Cardinal
open Classical in
open RohrlichLang

/-! ### Helper lemmas for transcendence degree and intermediate fields -/

/-- Every element of `IntermediateField.adjoin F s` can be written as `a / b` with `a, b` in
`Algebra.adjoin F s` and `b ≠ 0`. -/
lemma mem_adjoin_eq_div {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Set L) {x : L} (hx : x ∈ IntermediateField.adjoin F s) :
    ∃ a b : L, a ∈ Algebra.adjoin F s ∧ b ∈ Algebra.adjoin F s ∧ b ≠ 0 ∧ x = a / b := by
  let K : IntermediateField F L :=
    { carrier := { z | ∃ a b : L, a ∈ Algebra.adjoin F s ∧ b ∈ Algebra.adjoin F s ∧ b ≠ 0 ∧ z = a / b }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, mul_mem ha₁ ha₂, mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0,
          by field_simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, ha₁, hb₁, hb₁0, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, rfl⟩
        exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          add_mem (mul_mem ha₁ hb₂) (mul_mem ha₂ hb₁), mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by field_simp⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap F L c, 1, algebraMap_mem _ c, one_mem _, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, ha, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · subst ha0
          exact ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, by simp⟩
        · exact ⟨b, a, hb, ha, ha0, by field_simp⟩ }
  have hle : IntermediateField.adjoin F s ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    exact ⟨y, 1, Algebra.subset_adjoin hy, one_mem _, one_ne_zero, by simp⟩
  exact hle hx

/-- Tower law for `relTrdeg`: `trdeg Qbar A + relTrdeg (A ≤ B) = trdeg Qbar B`. -/
lemma trdeg_add_relTrdeg {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {A B : IntermediateField Qbar L} (h : A ≤ B) :
    Algebra.trdeg Qbar A + relTrdeg h = Algebra.trdeg Qbar B := by
  let _ : Algebra A B := (IntermediateField.inclusion h).toAlgebra
  have _ : IsScalarTower Qbar A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact trdeg_add_eq Qbar A

/-- Tower law for nested `relTrdeg`: `relTrdeg (A ≤ B) + relTrdeg (B ≤ C) = relTrdeg (A ≤ C)`. -/
lemma relTrdeg_add_relTrdeg {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {A B C : IntermediateField Qbar L} (hAB : A ≤ B) (hBC : B ≤ C) :
    relTrdeg hAB + relTrdeg hBC = relTrdeg (le_trans hAB hBC) := by
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  let _ : Algebra B C := (IntermediateField.inclusion hBC).toAlgebra
  let _ : Algebra A C := (IntermediateField.inclusion (le_trans hAB hBC)).toAlgebra
  have _ : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact trdeg_add_eq A B

/-- Monotonicity of `Algebra.trdeg` for intermediate fields `A ≤ B`. -/
lemma trdeg_mono {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {A B : IntermediateField Qbar L} (h : A ≤ B) :
    Algebra.trdeg Qbar A ≤ Algebra.trdeg Qbar B := by
  rw [← trdeg_add_relTrdeg h]
  exact le_self_add

/-- Relative transcendence degree is invariant under equality of the upper intermediate field. -/
lemma relTrdeg_eq_of_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A B₁ B₂ : IntermediateField F L} (h1 : A ≤ B₁) (h2 : A ≤ B₂) (heq : B₁ = B₂) :
    relTrdeg h1 = relTrdeg h2 := by
  subst heq; rfl

/-- Relative transcendence degree `relTrdeg` is unchanged by viewing `A ≤ B` over `k₀`. -/
lemma relTrdeg_asIntermediateFieldOver_eq {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {k₀ A B : IntermediateField Qbar L} (hkA : k₀ ≤ A) (hAB : A ≤ B) :
    relTrdeg (show asIntermediateFieldOver hkA ≤ asIntermediateFieldOver (le_trans hkA hAB) from hAB) =
      relTrdeg hAB := by
  unfold relTrdeg
  rfl

/-- Subadditivity: `relTrdeg (K₁ ≤ K₁ ⊔ K₂) ≤ relTrdeg (k₀ ≤ K₂)` whenever `k₀ ≤ K₁, K₂`. -/
private lemma relTrdeg_sup_le {Qbar L : Type*} [Field Qbar] [Field L] [Algebra Qbar L]
    {k₀ K₁ K₂ : IntermediateField Qbar L} (hk1 : k₀ ≤ K₁) (hk2 : k₀ ≤ K₂) :
    relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) ≤ relTrdeg hk2 := by
  let _ : Algebra k₀ K₂ := (IntermediateField.inclusion hk2).toAlgebra
  let _ : Algebra K₁ (K₁ ⊔ K₂ : IntermediateField Qbar L) :=
    (IntermediateField.inclusion (le_sup_left : K₁ ≤ K₁ ⊔ K₂)).toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k₀ K₂
  let incl₂ : K₂ →+* (K₁ ⊔ K₂ : IntermediateField Qbar L) :=
    (IntermediateField.inclusion (le_sup_right : K₂ ≤ K₁ ⊔ K₂)).toRingHom
  let t : Set (K₁ ⊔ K₂ : IntermediateField Qbar L) := incl₂ '' s
  have hsub_img : ∀ a ∈ Algebra.adjoin k₀ s, incl₂ a ∈ Algebra.adjoin K₁ t := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    · intro c
      have heq : incl₂ (algebraMap k₀ K₂ c) =
          algebraMap K₁ (K₁ ⊔ K₂ : IntermediateField Qbar L) ⟨c.1, hk1 c.2⟩ := rfl
      rw [heq]
      exact algebraMap_mem _ _
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact mul_mem hx hy
  let φ : Algebra.adjoin k₀ s →+* Algebra.adjoin K₁ t :=
    { toFun := fun a => ⟨incl₂ a.1, hsub_img a.1 a.2⟩
      map_one' := Subtype.ext (map_one incl₂)
      map_mul' := fun a b => Subtype.ext (map_mul incl₂ a.1 b.1)
      map_zero' := Subtype.ext (map_zero incl₂)
      map_add' := fun a b => Subtype.ext (map_add incl₂ a.1 b.1) }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    have h1 : (incl₂ a.1 : (K₁ ⊔ K₂ : IntermediateField Qbar L)) = incl₂ b.1 :=
      congrArg Subtype.val hab
    exact (IntermediateField.inclusion_injective (le_sup_right : K₂ ≤ K₁ ⊔ K₂)) h1
  have hcompat : ∀ a : Algebra.adjoin k₀ s,
      (algebraMap (Algebra.adjoin K₁ t) (K₁ ⊔ K₂ : IntermediateField Qbar L)) (φ a) =
        incl₂ ((algebraMap (Algebra.adjoin k₀ s) K₂) a) := fun _ => rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K₁ t) (K₁ ⊔ K₂ : IntermediateField Qbar L) := by
    let F_alg : IntermediateField Qbar L :=
      { carrier := { x | ∃ hx : x ∈ (K₁ ⊔ K₂ : IntermediateField Qbar L),
          IsAlgebraic (Algebra.adjoin K₁ t) (⟨x, hx⟩ : (K₁ ⊔ K₂ : IntermediateField Qbar L)) }
        mul_mem' := by
          rintro a b ⟨ha, ha_alg⟩ ⟨hb, hb_alg⟩
          exact ⟨mul_mem ha hb, ha_alg.mul hb_alg⟩
        add_mem' := by
          rintro a b ⟨ha, ha_alg⟩ ⟨hb, hb_alg⟩
          exact ⟨add_mem ha hb, ha_alg.add hb_alg⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap_mem _ c, by
            have hmem : (⟨algebraMap Qbar L c, algebraMap_mem _ c⟩ :
                (K₁ ⊔ K₂ : IntermediateField Qbar L)) ∈ Algebra.adjoin K₁ t :=
              algebraMap_mem _ (⟨algebraMap Qbar L c, algebraMap_mem _ c⟩ : K₁)
            exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K₁ t)⟩
        inv_mem' := by
          rintro a ⟨ha, ha_alg⟩
          exact ⟨inv_mem ha, ha_alg.inv⟩ }
    have hK1_le : K₁ ≤ F_alg := by
      intro x hx
      refine ⟨(le_sup_left : K₁ ≤ K₁ ⊔ K₂) hx, ?_⟩
      have hmem : (⟨x, (le_sup_left : K₁ ≤ K₁ ⊔ K₂) hx⟩ : (K₁ ⊔ K₂ : IntermediateField Qbar L)) ∈
          Algebra.adjoin K₁ t :=
        algebraMap_mem _ (⟨x, hx⟩ : K₁)
      exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K₁ t)
    have hK2_le : K₂ ≤ F_alg := by
      intro x hx
      refine ⟨(le_sup_right : K₂ ≤ K₁ ⊔ K₂) hx, ?_⟩
      have hreq : Set.range (Subtype.val : s → K₂) = s := Subtype.range_coe
      have hs_alg : Algebra.IsAlgebraic (Algebra.adjoin k₀ s) K₂ := by
        have h0 := hs.isAlgebraic
        rwa [hreq] at h0
      rcases hs_alg.isAlgebraic ⟨x, hx⟩ with ⟨p, hp0, hpeval⟩
      refine ⟨p.map φ, fun h0 => hp0 (Polynomial.map_injective φ hφ_inj (by rw [h0, Polynomial.map_zero])), ?_⟩
      have hev : ∀ q : Polynomial (Algebra.adjoin k₀ s),
          Polynomial.eval₂ (algebraMap (Algebra.adjoin K₁ t) (K₁ ⊔ K₂ : IntermediateField Qbar L))
            (incl₂ ⟨x, hx⟩) (q.map φ) =
            incl₂ (Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ s) K₂) (⟨x, hx⟩ : K₂) q) := by
        intro q
        rw [Polynomial.eval₂_map]
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, map_add, hp₁, hp₂]
        | monomial n a =>
          simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, map_mul, map_pow, hcompat]
      change Polynomial.eval₂ (algebraMap (Algebra.adjoin K₁ t) (K₁ ⊔ K₂ : IntermediateField Qbar L))
        (incl₂ ⟨x, hx⟩) (p.map φ) = 0
      rw [hev p]
      have hp' : Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ s) K₂) (⟨x, hx⟩ : K₂) p = 0 := hpeval
      rw [hp', map_zero]
    have hsup : (K₁ ⊔ K₂ : IntermediateField Qbar L) ≤ F_alg := sup_le hK1_le hK2_le
    constructor
    intro z
    rcases hsup z.2 with ⟨_, hz⟩
    exact hz
  have hle1 : Algebra.trdeg K₁ (K₁ ⊔ K₂ : IntermediateField Qbar L) ≤ #t :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk K₁ t
  have hle2 : #t ≤ #s := Cardinal.mk_image_le
  have hs_card : #s = Algebra.trdeg k₀ K₂ := hs.cardinalMk_eq_trdeg
  exact le_trans hle1 (le_trans hle2 (le_of_eq hs_card))

/-- Convert a finite cardinal (`≤ n`) to a natural number. -/
lemma exists_nat_of_le_natCast {c : Cardinal} {n : ℕ} (h : c ≤ (n : Cardinal)) :
    ∃ m : ℕ, c = (m : Cardinal) ∧ m ≤ n := by
  have hlt : c < ℵ₀ := lt_of_le_of_lt h (Cardinal.natCast_lt_aleph0)
  rcases Cardinal.lt_aleph0.mp hlt with ⟨m, rfl⟩
  exact ⟨m, rfl, Nat.cast_le.mp h⟩

theorem thm_1_1_step3_orbit_squeeze_proved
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
    relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) = (dimU : Cardinal) := by
  have ht1 : Algebra.trdeg Qbar k₀ + relTrdeg hk1 = Algebra.trdeg Qbar K₁ :=
    trdeg_add_relTrdeg hk1
  have ht2 : Algebra.trdeg Qbar k₀ + relTrdeg hk2 = Algebra.trdeg Qbar K₂ :=
    trdeg_add_relTrdeg hk2
  have ht12 : Algebra.trdeg Qbar k₀ + relTrdeg (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) =
      Algebra.trdeg Qbar (K₁ ⊔ K₂ : IntermediateField Qbar L) :=
    trdeg_add_relTrdeg (le_trans hk1 le_sup_left)
  have htsup : relTrdeg hk1 + relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) =
      relTrdeg (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂)) :=
    relTrdeg_add_relTrdeg hk1 le_sup_left
  have hsub : relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) ≤ relTrdeg hk2 :=
    relTrdeg_sup_le hk1 hk2
  rcases exists_nat_of_le_natCast hupper1 with ⟨a1, ha1, ha1_le⟩
  rcases exists_nat_of_le_natCast hupper2 with ⟨a2, ha2, ha2_le⟩
  have hr1_le : relTrdeg hk1 ≤ (dimM : Cardinal) := by
    calc relTrdeg hk1 ≤ Algebra.trdeg Qbar k₀ + relTrdeg hk1 := le_add_self
      _ = Algebra.trdeg Qbar K₁ := ht1
      _ ≤ dimM := hupper1
  have hr2_le : relTrdeg hk2 ≤ ((1 + dimU : ℕ) : Cardinal) := by
    calc relTrdeg hk2 ≤ Algebra.trdeg Qbar k₀ + relTrdeg hk2 := le_add_self
      _ = Algebra.trdeg Qbar K₂ := ht2
      _ ≤ (1 + dimU : ℕ) := hupper2
  rcases exists_nat_of_le_natCast hr1_le with ⟨r1, hr1, _⟩
  rcases exists_nat_of_le_natCast hr2_le with ⟨r2, hr2, _⟩
  rcases exists_nat_of_le_natCast (le_trans hsub hr2_le) with ⟨r12, hr12, _⟩
  have ha1_eq : 1 + r1 = a1 := by
    have h := ht1; rw [hk0, hr1, ha1] at h
    exact_mod_cast h
  have ha2_eq : 1 + r2 = a2 := by
    have h := ht2; rw [hk0, hr2, ha2] at h
    exact_mod_cast h
  have hr12_le_r2 : r12 ≤ r2 := by
    rw [hr12, hr2] at hsub
    exact Nat.cast_le.mp hsub
  have hsup_val : Algebra.trdeg Qbar (K₁ ⊔ K₂ : IntermediateField Qbar L) =
      ((1 + r1 + r12 : ℕ) : Cardinal) := by
    rw [← ht12, ← htsup, hk0, hr1, hr12]
    push_cast; ring
  have hlow_nat : dimM + dimU ≤ 1 + r1 + r12 := by
    rw [hsup_val] at hlower
    exact Nat.cast_le.mp hlower
  have h_a1 : a1 = dimM := by omega
  have h_a2 : a2 = 1 + dimU := by omega
  have h_r1 : r1 = dimM - 1 := by omega
  have h_r2 : r2 = dimU := by omega
  have h_r12 : r12 = dimU := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha1, h_a1]
  · rw [ha2, h_a2]
  · rw [hsup_val]; congr 1; omega
  · rw [← htsup, hr1, hr12, h_r1, h_r12]; norm_cast
  · rw [← htsup, hr1, hr2, hr12, h_r2, h_r12]
  · rw [hr12, h_r12]

theorem thm_1_1_step4_pure_transc_linear_disjoint_proved
    {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    (K₁ K₂ : IntermediateField k₀ L) {ρ : ℕ} (y : Fin ρ → L)
    (hK2 : IntermediateField.adjoin k₀ (Set.range y) = K₂)
    (htrdeg : relTrdeg (le_sup_left : K₁ ≤ K₁ ⊔ K₂) = (ρ : Cardinal)) :
    AlgebraicIndependent K₁ y ∧ K₁.LinearDisjoint K₂ := by
  classical
  let _ : Algebra K₁ (K₁ ⊔ K₂ : IntermediateField k₀ L) :=
    (IntermediateField.inclusion (le_sup_left : K₁ ≤ K₁ ⊔ K₂)).toAlgebra
  have hy_mem_K2 : ∀ i, y i ∈ K₂ := fun i => by
    rw [← hK2]
    exact IntermediateField.subset_adjoin k₀ (Set.range y) ⟨i, rfl⟩
  let y_sup : Fin ρ → (K₁ ⊔ K₂ : IntermediateField k₀ L) :=
    fun i => ⟨y i, (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (hy_mem_K2 i)⟩
  have hsup_alg : Algebra.IsAlgebraic (Algebra.adjoin K₁ (Set.range y_sup))
      (K₁ ⊔ K₂ : IntermediateField k₀ L) := by
    let F_alg : IntermediateField k₀ L :=
      { carrier := { x | ∃ hx : x ∈ (K₁ ⊔ K₂ : IntermediateField k₀ L),
          IsAlgebraic (Algebra.adjoin K₁ (Set.range y_sup))
            (⟨x, hx⟩ : (K₁ ⊔ K₂ : IntermediateField k₀ L)) }
        mul_mem' := by
          rintro a b ⟨ha, ha_alg⟩ ⟨hb, hb_alg⟩
          exact ⟨mul_mem ha hb, ha_alg.mul hb_alg⟩
        add_mem' := by
          rintro a b ⟨ha, ha_alg⟩ ⟨hb, hb_alg⟩
          exact ⟨add_mem ha hb, ha_alg.add hb_alg⟩
        algebraMap_mem' := fun c =>
          ⟨algebraMap_mem _ c, by
            have hmem : (⟨algebraMap k₀ L c, algebraMap_mem _ c⟩ :
                (K₁ ⊔ K₂ : IntermediateField k₀ L)) ∈ Algebra.adjoin K₁ (Set.range y_sup) :=
              algebraMap_mem _ (⟨algebraMap k₀ L c, algebraMap_mem _ c⟩ : K₁)
            exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K₁ (Set.range y_sup))⟩
        inv_mem' := by
          rintro a ⟨ha, ha_alg⟩
          exact ⟨inv_mem ha, ha_alg.inv⟩ }
    have hK1_le : K₁ ≤ F_alg := by
      intro x hx
      refine ⟨(le_sup_left : K₁ ≤ K₁ ⊔ K₂) hx, ?_⟩
      have hmem : (⟨x, (le_sup_left : K₁ ≤ K₁ ⊔ K₂) hx⟩ : (K₁ ⊔ K₂ : IntermediateField k₀ L)) ∈
          Algebra.adjoin K₁ (Set.range y_sup) :=
        algebraMap_mem _ (⟨x, hx⟩ : K₁)
      exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K₁ (Set.range y_sup))
    have hK2_le : K₂ ≤ F_alg := by
      rw [← hK2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨(le_sup_right : K₂ ≤ K₁ ⊔ K₂) (hy_mem_K2 i), ?_⟩
      have hmem : y_sup i ∈ Algebra.adjoin K₁ (Set.range y_sup) :=
        Algebra.subset_adjoin ⟨i, rfl⟩
      exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin K₁ (Set.range y_sup))
    have hle : (K₁ ⊔ K₂ : IntermediateField k₀ L) ≤ F_alg := sup_le hK1_le hK2_le
    constructor
    intro z
    rcases hle z.2 with ⟨_, hz⟩
    exact hz
  have htrdeg' : Algebra.trdeg K₁ (K₁ ⊔ K₂ : IntermediateField k₀ L) = (ρ : Cardinal) := htrdeg
  have htb : IsTranscendenceBasis K₁ y_sup :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K₁ y_sup (by
      rw [Cardinal.mk_fin, htrdeg', Cardinal.lift_natCast, Cardinal.lift_natCast])
  have hind_K1 : AlgebraicIndependent K₁ y := by
    have hval : ∀ p : MvPolynomial (Fin ρ) K₁,
        ((MvPolynomial.aeval y_sup p : (K₁ ⊔ K₂ : IntermediateField k₀ L)) : L) =
          MvPolynomial.aeval y p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        rfl
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ i h₁ => simp [map_mul, MvPolynomial.aeval_X, h₁, y_sup]
    rw [algebraicIndependent_iff]
    intro p hp
    have hp' : MvPolynomial.aeval y_sup p = 0 := Subtype.ext (by rw [hval p, hp]; rfl)
    exact (algebraicIndependent_iff.mp htb.1) p hp'
  refine ⟨hind_K1, ?_⟩
  let b := Module.Basis.ofVectorSpace k₀ K₁
  apply IntermediateField.LinearDisjoint.of_basis_left b
  rw [linearIndependent_iff']
  intro s c hsum i hi
  have hc_div : ∀ j ∈ s, ∃ p q : MvPolynomial (Fin ρ) k₀,
      MvPolynomial.aeval y q ≠ 0 ∧ (c j : L) = MvPolynomial.aeval y p / MvPolynomial.aeval y q := by
    intro j _
    have hcj : (c j : L) ∈ IntermediateField.adjoin k₀ (Set.range y) := by
      rw [hK2]; exact (c j).2
    rcases mem_adjoin_eq_div (Set.range y) hcj with ⟨a, d, ha, hd, hd0, heq⟩
    have ha_img : a ∈ (MvPolynomial.aeval y : MvPolynomial (Fin ρ) k₀ →ₐ[k₀] L).range := by
      rwa [MvPolynomial.aeval_range]
    have hd_img : d ∈ (MvPolynomial.aeval y : MvPolynomial (Fin ρ) k₀ →ₐ[k₀] L).range := by
      rwa [MvPolynomial.aeval_range]
    rcases ha_img with ⟨p, hp⟩
    rcases hd_img with ⟨q, hq⟩
    change MvPolynomial.aeval y p = a at hp
    change MvPolynomial.aeval y q = d at hq
    refine ⟨p, q, ?_, ?_⟩
    · intro h0; exact hd0 (hq.symm.trans h0)
    · rw [heq, hp, hq]
  choose p q hq0 hceq using hc_div
  let P : ∀ j, j ∈ s → MvPolynomial (Fin ρ) k₀ := fun j hj =>
    p j hj * ∏ k ∈ s.attach.filter (fun k => k.1 ≠ j), q k.1 k.2
  have hQ_ne : (∏ k ∈ s.attach, MvPolynomial.aeval y (q k.1 k.2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hq0 k.1 k.2)
  have hprod_split : ∀ (j : _) (hj : j ∈ s),
      (∏ k ∈ s.attach, MvPolynomial.aeval y (q k.1 k.2)) * (c j : L) =
        MvPolynomial.aeval y (P j hj) := by
    intro j hj
    have hmem : (⟨j, hj⟩ : {x // x ∈ s}) ∈ s.attach := Finset.mem_attach s ⟨j, hj⟩
    rw [← Finset.mul_prod_erase s.attach _ hmem, hceq j hj]
    have herase : s.attach.erase ⟨j, hj⟩ = s.attach.filter (fun k => k.1 ≠ j) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, and_true, true_and, ne_eq,
        Subtype.ext_iff]
    rw [herase]
    have hmul : MvPolynomial.aeval y (q j hj) *
        ((∏ x ∈ s.attach.filter (fun k => k.1 ≠ j), MvPolynomial.aeval y (q x.1 x.2)) *
          (MvPolynomial.aeval y (p j hj) / MvPolynomial.aeval y (q j hj))) =
        MvPolynomial.aeval y (p j hj) *
          ∏ x ∈ s.attach.filter (fun k => k.1 ≠ j), MvPolynomial.aeval y (q x.1 x.2) := by
      rw [mul_left_comm, mul_div_cancel₀ _ (hq0 j hj), mul_comm]
    rw [mul_assoc, hmul]
    simp only [P, map_mul, map_prod]
  let bigPoly : MvPolynomial (Fin ρ) K₁ :=
    ∑ j ∈ s.attach, MvPolynomial.C (b j.1) * MvPolynomial.map (algebraMap k₀ K₁) (P j.1 j.2)
  have hbig_eval : MvPolynomial.aeval y bigPoly = 0 := by
    simp only [bigPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap]
    change ∑ j ∈ s.attach, (b j.1 : L) * MvPolynomial.aeval y (P j.1 j.2) = 0
    have h1 : ∑ j ∈ s.attach, (b j.1 : L) * MvPolynomial.aeval y (P j.1 j.2) =
        (∏ k ∈ s.attach, MvPolynomial.aeval y (q k.1 k.2)) *
          ∑ j ∈ s, (c j : L) * (b j : L) := by
      rw [Finset.mul_sum,
        ← Finset.sum_attach s (fun j => (∏ k ∈ s.attach, MvPolynomial.aeval y (q k.1 k.2)) * ((c j : L) * (b j : L)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, hprod_split j.1 j.2, mul_comm]
    rw [h1]
    have hsum' : ∑ j ∈ s, (c j : L) * (b j : L) = 0 := by
      simpa [Algebra.smul_def, Function.comp_apply] using hsum
    rw [hsum', mul_zero]
  have hbig_zero : bigPoly = 0 := (algebraicIndependent_iff.mp hind_K1) bigPoly hbig_eval
  have hP_zero : P i hi = 0 := by
    ext d
    have hcoeff : bigPoly.coeff d = 0 := by rw [hbig_zero]; rfl
    simp only [bigPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_map] at hcoeff
    let coef : _ → k₀ := fun j => if hj : j ∈ s then (P j hj).coeff d else 0
    have hsum_K1 : ∑ j ∈ s, coef j • b j = 0 := by
      rw [← Finset.sum_attach s (fun j => coef j • b j)]
      rw [← hcoeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [coef, j.2, ↓reduceDIte, Algebra.smul_def, mul_comm]
    have hci := (linearIndependent_iff'.mp b.linearIndependent) s coef hsum_K1 i hi
    simpa [coef, hi] using hci
  have hval0 : MvPolynomial.aeval y (P i hi) = 0 := by rw [hP_zero, map_zero]
  rw [← hprod_split i hi] at hval0
  have hci0 : (c i : L) = 0 := (mul_eq_zero.mp hval0).resolve_left hQ_ne
  exact Subtype.ext hci0

theorem thm_1_1_directed_union_linear_disjoint_proved
    {k₀ L ι : Type*} [Field k₀] [Field L] [Algebra k₀ L] [Nonempty ι]
    (K₁ : IntermediateField k₀ L) (K₂ : ι → IntermediateField k₀ L)
    (hdir : Directed (· ≤ ·) K₂)
    (hdisj : ∀ i, K₁.LinearDisjoint (K₂ i)) :
    K₁.LinearDisjoint (⨆ i, K₂ i : IntermediateField k₀ L) := by
  classical
  have hmem_iSup : ∀ x : L, x ∈ (⨆ i, K₂ i : IntermediateField k₀ L) → ∃ i, x ∈ K₂ i := by
    let U : IntermediateField k₀ L :=
      { carrier := ⋃ i, (K₂ i : Set L)
        mul_mem' := by
          rintro a b ⟨_, ⟨i, rfl⟩, ha⟩ ⟨_, ⟨j, rfl⟩, hb⟩
          rcases hdir i j with ⟨k, hik, hjk⟩
          exact Set.mem_iUnion.mpr ⟨k, mul_mem (hik ha) (hjk hb)⟩
        add_mem' := by
          rintro a b ⟨_, ⟨i, rfl⟩, ha⟩ ⟨_, ⟨j, rfl⟩, hb⟩
          rcases hdir i j with ⟨k, hik, hjk⟩
          exact Set.mem_iUnion.mpr ⟨k, add_mem (hik ha) (hjk hb)⟩
        algebraMap_mem' := fun c =>
          let i₀ := Classical.arbitrary ι
          Set.mem_iUnion.mpr ⟨i₀, algebraMap_mem (K₂ i₀) c⟩
        inv_mem' := by
          rintro a ⟨_, ⟨i, rfl⟩, ha⟩
          exact Set.mem_iUnion.mpr ⟨i, inv_mem ha⟩ }
    have hle : (⨆ i, K₂ i : IntermediateField k₀ L) ≤ U :=
      iSup_le fun i x hx => Set.mem_iUnion.mpr ⟨i, hx⟩
    intro x hx
    exact Set.mem_iUnion.mp (hle hx)
  let b := Module.Basis.ofVectorSpace k₀ K₁
  apply IntermediateField.LinearDisjoint.of_basis_left b
  rw [linearIndependent_iff']
  intro s c hsum
  have hex_stage : ∀ t : Finset _, (∀ x ∈ t, x ∈ s) → ∃ i₀ : ι, ∀ x ∈ t, (c x : L) ∈ K₂ i₀ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert a t ha ih =>
      intro hts
      rcases ih (fun x hx => hts x (Finset.mem_insert_of_mem hx)) with ⟨i₁, hi₁⟩
      rcases hmem_iSup (c a).1 (c a).2 with ⟨i₂, hi₂⟩
      rcases hdir i₁ i₂ with ⟨k, hk1, hk2⟩
      refine ⟨k, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · exact hk2 hi₂
      · exact hk1 (hi₁ x hxt)
  rcases hex_stage s (fun _ h => h) with ⟨i₀, hi₀⟩
  let c₀ : _ → K₂ i₀ := fun x => if hx : x ∈ s then ⟨(c x : L), hi₀ x hx⟩ else 0
  have hsum₀ : ∑ x ∈ s, c₀ x • (K₁.val ∘ b) x = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [c₀, hx, Algebra.smul_def]
  have hli := (hdisj i₀).linearIndependent_left b.linearIndependent
  intro x hx
  have h0 := (linearIndependent_iff'.mp hli) s c₀ hsum₀ x hx
  apply Subtype.ext
  have : (c₀ x : L) = 0 := congrArg Subtype.val h0
  simpa [c₀, hx] using this

/-- Helper: joint algebraic independence of two families in linearly disjoint intermediate fields. -/
lemma linearDisjoint_joint_algIndep
    {k₀ L ι₁ ι₂ : Type*} [Field k₀] [Field L] [Algebra k₀ L]
    (K₁ K₂ : IntermediateField k₀ L) (hdisj : K₁.LinearDisjoint K₂)
    (x : ι₁ → L) (y : ι₂ → L)
    (hx_mem : ∀ i, x i ∈ K₁) (hy_mem : ∀ j, y j ∈ K₂)
    (hx : AlgebraicIndependent k₀ x) (hy : AlgebraicIndependent k₀ y) :
    AlgebraicIndependent k₀ (Sum.elim x y) := by
  classical
  have hmon_mem : ∀ d : ι₂ →₀ ℕ, MvPolynomial.aeval y (MvPolynomial.monomial d (1 : k₀)) ∈ K₂ := by
    intro d
    rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
    exact prod_mem (fun j _ => pow_mem (hy_mem j) _)
  let monK2 : (ι₂ →₀ ℕ) → K₂ := fun d =>
    ⟨MvPolynomial.aeval y (MvPolynomial.monomial d (1 : k₀)), hmon_mem d⟩
  have hmon_indep_k₀ : LinearIndependent k₀ monK2 := by
    rw [linearIndependent_iff']
    intro s c hsum d hd
    let P : MvPolynomial ι₂ k₀ := ∑ e ∈ s, MvPolynomial.monomial e (c e)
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
    have hP0 : P = 0 := (algebraicIndependent_iff.mp hy) P hP
    have hcoeff : P.coeff d = 0 := by rw [hP0]; rfl
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_ite_eq', hd, ↓reduceIte] at hcoeff
    exact hcoeff
  have hmon_indep_K1 : LinearIndependent K₁ (K₂.val ∘ monK2) :=
    hdisj.linearIndependent_right hmon_indep_k₀
  rw [algebraicIndependent_iff]
  intro P hP
  let projR : (ι₁ ⊕ ι₂ →₀ ℕ) → (ι₂ →₀ ℕ) :=
    fun d => Finsupp.comapDomain Sum.inr d Sum.inr_injective.injOn
  let projL : (ι₁ ⊕ ι₂ →₀ ℕ) → (ι₁ →₀ ℕ) :=
    fun d => Finsupp.comapDomain Sum.inl d Sum.inl_injective.injOn
  have hsplit_eval : ∀ d : ι₁ ⊕ ι₂ →₀ ℕ,
      (d.prod fun i k => (Sum.elim x y i) ^ k) =
        ((projL d).prod fun i k => x i ^ k) * ((projR d).prod fun j k => y j ^ k) := by
    intro d
    induction d using Finsupp.induction with
    | zero =>
      have hL0 : projL 0 = 0 := by ext i; rfl
      have hR0 : projR 0 = 0 := by ext j; rfl
      rw [hL0, hR0, Finsupp.prod_zero_index, Finsupp.prod_zero_index, Finsupp.prod_zero_index, mul_one]
    | single_add a n f ha hn ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (by simp), ih]
      cases a with
      | inl i =>
        have hL : projL (Finsupp.single (Sum.inl i) n + f) = Finsupp.single i n + projL f := by
          ext k; simp [projL, Finsupp.comapDomain_apply, Finsupp.single_apply]
        have hR : projR (Finsupp.single (Sum.inl i) n + f) = projR f := by
          ext k; simp [projR, Finsupp.comapDomain_apply]
        rw [hL, hR, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (by simp), Sum.elim_inl]
        ring
      | inr j =>
        have hL : projL (Finsupp.single (Sum.inr j) n + f) = projL f := by
          ext k; simp [projL, Finsupp.comapDomain_apply]
        have hR : projR (Finsupp.single (Sum.inr j) n + f) = Finsupp.single j n + projR f := by
          ext k; simp [projR, Finsupp.comapDomain_apply, Finsupp.single_apply]
        rw [hL, hR, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (by simp), Sum.elim_inr]
        ring
  have hproj_inj : ∀ d₁ d₂ : ι₁ ⊕ ι₂ →₀ ℕ, projL d₁ = projL d₂ → projR d₁ = projR d₂ → d₁ = d₂ := by
    intro d₁ d₂ hL hR
    ext a
    cases a with
    | inl i =>
      have := congrArg (fun g => g i) hL
      simpa [projL, Finsupp.comapDomain_apply] using this
    | inr j =>
      have := congrArg (fun g => g j) hR
      simpa [projR, Finsupp.comapDomain_apply] using this
  let S₂ : Finset (ι₂ →₀ ℕ) := P.support.image projR
  let coeffPoly : (ι₂ →₀ ℕ) → MvPolynomial ι₁ k₀ := fun d₂ =>
    ∑ d ∈ P.support.filter (fun d => projR d = d₂),
      MvPolynomial.monomial (projL d) (P.coeff d)
  have hcoeff_mem : ∀ d₂, MvPolynomial.aeval x (coeffPoly d₂) ∈ K₁ := by
    intro d₂
    induction coeffPoly d₂ using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C]; exact algebraMap_mem K₁ a
    | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | mul_X p₁ k h₁ => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem h₁ (hx_mem k)
  have hsum_eq : ∑ d₂ ∈ S₂, (⟨MvPolynomial.aeval x (coeffPoly d₂), hcoeff_mem d₂⟩ : K₁) •
      (K₂.val ∘ monK2) d₂ = 0 := by
    rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
      ← Finset.sum_fiberwise_of_maps_to (fun d hd => Finset.mem_image_of_mem projR hd)]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    change MvPolynomial.aeval x (coeffPoly d₂) *
      MvPolynomial.aeval y (MvPolynomial.monomial d₂ (1 : k₀)) = _
    simp only [coeffPoly, map_sum, MvPolynomial.aeval_monomial, map_one, one_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd2 : projR d = d₂ := (Finset.mem_filter.mp hd).2
    change (algebraMap k₀ L (P.coeff d) * (projL d).prod fun i k => x i ^ k) *
        (d₂.prod fun j k => y j ^ k) =
      algebraMap k₀ L (P.coeff d) * (d.prod fun i k => Sum.elim x y i ^ k)
    rw [hsplit_eval d, hd2, mul_assoc]
  ext d
  change P.coeff d = 0
  by_contra hd0
  have hd_supp : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hd0
  have hd2_mem : projR d ∈ S₂ := Finset.mem_image_of_mem projR hd_supp
  have hval0 : MvPolynomial.aeval x (coeffPoly (projR d)) = 0 :=
    congrArg Subtype.val ((linearIndependent_iff'.mp hmon_indep_K1) S₂ _ hsum_eq (projR d) hd2_mem)
  have hpoly0 : coeffPoly (projR d) = 0 := (algebraicIndependent_iff.mp hx) _ hval0
  have hcd : (coeffPoly (projR d)).coeff (projL d) = 0 := by rw [hpoly0]; rfl
  simp only [coeffPoly, MvPolynomial.coeff_sum] at hcd
  have hmem_filt : d ∈ P.support.filter (fun d' => projR d' = projR d) :=
    Finset.mem_filter.mpr ⟨hd_supp, rfl⟩
  rw [Finset.sum_eq_single d] at hcd
  · simp [MvPolynomial.coeff_monomial] at hcd
    exact hd0 hcd
  · intro d' hd' hne
    have hd'R : projR d' = projR d := (Finset.mem_filter.mp hd').2
    have hneL : projL d' ≠ projL d := fun hL => hne (hproj_inj d' d hL hd'R)
    simp [MvPolynomial.coeff_monomial, hneL]
  · intro hnot
    exact (hnot hmem_filt).elim

theorem thm_1_1_linear_disjoint_consequences_proved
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
      vanishingIdeal K₁ y = extendIdeal (vanishingIdeal k₀ y)) := by
  classical
  refine ⟨fun x y hx hy hxi hyi => linearDisjoint_joint_algIndep K₁ K₂ hdisj x y hx hy hxi hyi, ?_, ?_⟩
  · -- Part (2): Exact rank addition
    intro s m x y hx_mem hy_mem hx_indep
    let Ky : IntermediateField k₀ L := IntermediateField.adjoin k₀ (Set.range y)
    let Kxy : IntermediateField k₀ L := IntermediateField.adjoin k₀ (Set.range x ∪ Set.range y)
    have hKy_le_K2 : Ky ≤ K₂ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩; exact hy_mem j
    have hKy_le_Kxy : Ky ≤ Kxy :=
      IntermediateField.adjoin.mono k₀ _ _ Set.subset_union_right
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k₀ Ky
    let xt : Fin s ⊕ t → Kxy :=
      Sum.elim (fun i => ⟨x i, IntermediateField.subset_adjoin k₀ _ (Or.inl ⟨i, rfl⟩)⟩)
               (fun a => ⟨a.1.1, hKy_le_Kxy a.1.2⟩)
    have hxt_indep_L : AlgebraicIndependent k₀ (fun z : Fin s ⊕ t => (xt z : L)) := by
      have ht_val : ∀ p : MvPolynomial t k₀,
          ((MvPolynomial.aeval (fun a : t => a.1) p : Ky) : L) =
            MvPolynomial.aeval (fun a : t => (a.1.1 : L)) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add, map_add, IntermediateField.coe_add, h₁, h₂]
        | mul_X p₁ k h₁ =>
          rw [map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X, h₁]
      have ht_indep_L : AlgebraicIndependent k₀ (fun a : t => (a.1.1 : L)) := by
        rw [algebraicIndependent_iff]
        intro p hp
        apply (algebraicIndependent_iff.mp ht.1) p
        exact Subtype.ext (by rw [ht_val p, hp]; rfl)
      have hfun : (fun z : Fin s ⊕ t => (xt z : L)) = Sum.elim x (fun a : t => (a.1.1 : L)) := by
        ext (i | a) <;> rfl
      rw [hfun]
      exact linearDisjoint_joint_algIndep K₁ K₂ hdisj x (fun a : t => (a.1.1 : L))
        hx_mem (fun a => hKy_le_K2 a.1.2) hx_indep ht_indep_L
    have hxt_indep : AlgebraicIndependent k₀ xt := by
      have hxt_val : ∀ p : MvPolynomial (Fin s ⊕ t) k₀,
          ((MvPolynomial.aeval xt p : Kxy) : L) =
            MvPolynomial.aeval (fun z : Fin s ⊕ t => (xt z : L)) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add, map_add, IntermediateField.coe_add, h₁, h₂]
        | mul_X p₁ k h₁ =>
          rw [map_mul, map_mul, IntermediateField.coe_mul, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X, h₁]
      rw [algebraicIndependent_iff]
      intro p hp
      apply (algebraicIndependent_iff.mp hxt_indep_L) p
      rw [← hxt_val p, hp]; rfl
    have hKxy_alg : Algebra.IsAlgebraic (Algebra.adjoin k₀ (Set.range xt)) Kxy := by
      let F_alg : IntermediateField k₀ L :=
        { carrier := { z | ∃ hz : z ∈ Kxy,
            IsAlgebraic (Algebra.adjoin k₀ (Set.range xt)) (⟨z, hz⟩ : Kxy) }
          mul_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨mul_mem ha hb, h1.mul h2⟩
          add_mem' := by rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩; exact ⟨add_mem ha hb, h1.add h2⟩
          algebraMap_mem' := fun c =>
            ⟨algebraMap_mem _ c, isAlgebraic_algebraMap (algebraMap k₀ _ c)⟩
          inv_mem' := by rintro a ⟨ha, h1⟩; exact ⟨inv_mem ha, h1.inv⟩ }
      have hsub : Set.range x ∪ Set.range y ⊆ F_alg := by
        rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · refine ⟨IntermediateField.subset_adjoin k₀ _ (Or.inl ⟨i, rfl⟩), ?_⟩
          have hmem : xt (Sum.inl i) ∈ Algebra.adjoin k₀ (Set.range xt) :=
            Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
          exact isAlgebraic_algebraMap (⟨xt (Sum.inl i), hmem⟩ : Algebra.adjoin k₀ (Set.range xt))
        · have hyj : y j ∈ Ky := IntermediateField.subset_adjoin k₀ (Set.range y) ⟨j, rfl⟩
          refine ⟨hKy_le_Kxy hyj, ?_⟩
          have hreq : Set.range (Subtype.val : t → Ky) = t := Subtype.range_coe
          have ht_alg : Algebra.IsAlgebraic (Algebra.adjoin k₀ t) Ky := by
            have h0 := ht.isAlgebraic
            rwa [hreq] at h0
          rcases ht_alg.isAlgebraic ⟨y j, hyj⟩ with ⟨p, hp0, hpeval⟩
          let incl : Ky →+* Kxy := (IntermediateField.inclusion hKy_le_Kxy).toRingHom
          have hsub_img : ∀ a ∈ Algebra.adjoin k₀ t, incl a ∈ Algebra.adjoin k₀ (Set.range xt) := by
            intro a ha
            refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
            · intro u hu
              exact Algebra.subset_adjoin ⟨Sum.inr ⟨u, hu⟩, rfl⟩
            · intro c; exact algebraMap_mem _ c
            · intro u v _ _ hu hv; rw [map_add]; exact add_mem hu hv
            · intro u v _ _ hu hv; rw [map_mul]; exact mul_mem hu hv
          let φ : Algebra.adjoin k₀ t →+* Algebra.adjoin k₀ (Set.range xt) :=
            { toFun := fun a => ⟨incl a.1, hsub_img a.1 a.2⟩
              map_one' := Subtype.ext (map_one incl)
              map_mul' := fun a b => Subtype.ext (map_mul incl a.1 b.1)
              map_zero' := Subtype.ext (map_zero incl)
              map_add' := fun a b => Subtype.ext (map_add incl a.1 b.1) }
          have hφ_inj : Function.Injective φ := fun a b hab =>
            Subtype.ext ((IntermediateField.inclusion_injective hKy_le_Kxy) (congrArg Subtype.val hab))
          refine ⟨p.map φ, fun h0 => hp0 (Polynomial.map_injective φ hφ_inj (by rw [h0, Polynomial.map_zero])), ?_⟩
          have hev : ∀ q : Polynomial (Algebra.adjoin k₀ t),
              Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ (Set.range xt)) Kxy)
                (incl ⟨y j, hyj⟩) (q.map φ) =
                incl (Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ t) Ky) (⟨y j, hyj⟩ : Ky) q) := by
            intro q
            rw [Polynomial.eval₂_map]
            induction q using Polynomial.induction_on' with
            | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.eval₂_add, map_add, hp₁, hp₂]
            | monomial n a => simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, map_mul, map_pow]; rfl
          change Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ (Set.range xt)) Kxy)
            (incl ⟨y j, hyj⟩) (p.map φ) = 0
          have hp' : Polynomial.eval₂ (algebraMap (Algebra.adjoin k₀ t) Ky) (⟨y j, hyj⟩ : Ky) p = 0 := hpeval
          rw [hev p, hp', map_zero]
      have hKxy_le : Kxy ≤ F_alg := IntermediateField.adjoin_le_iff.mpr hsub
      constructor
      intro z
      exact (hKxy_le z.2).2
    have htb : IsTranscendenceBasis k₀ xt :=
      hxt_indep.isTranscendenceBasis_iff_isAlgebraic.mpr hKxy_alg
    have hcard : #(Fin s ⊕ t) = Algebra.trdeg k₀ Kxy := htb.cardinalMk_eq_trdeg
    rw [← hcard, Cardinal.mk_sum, Cardinal.mk_fin, ht.cardinalMk_eq_trdeg,
      Cardinal.lift_natCast, Cardinal.lift_id']
  · -- Part (3): Ideal scalar extension
    intro ι₂ y hy_mem
    apply le_antisymm
    · intro P hP
      let b := Module.Basis.ofVectorSpace k₀ K₁
      let J : Finset _ := P.support.biUnion (fun d => (b.repr (P.coeff d)).support)
      let P_j : _ → MvPolynomial ι₂ k₀ := fun j =>
        ∑ d ∈ P.support, MvPolynomial.monomial d (b.repr (P.coeff d) j)
      have hP_decomp : P = ∑ j ∈ J,
          MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k₀ K₁) (P_j j) := by
        apply MvPolynomial.ext
        intro d
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, P_j,
          MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        by_cases hd : d ∈ P.support
        · simp only [hd, ↓reduceIte]
          have hrepr : P.coeff d =
              ∑ j ∈ (b.repr (P.coeff d)).support, (b.repr (P.coeff d) j) • b j := by
            have h0 := (b.linearCombination_repr (P.coeff d)).symm
            rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h0
          conv_lhs => rw [hrepr]
          refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_biUnion.mpr ⟨d, hd, hj⟩
          · intro j hj
            rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hj).2, map_zero, mul_zero]
          · intro j _
            rw [Algebra.smul_def, mul_comm]
        · simp only [hd, ↓reduceIte, map_zero, mul_zero, Finset.sum_const_zero]
          exact MvPolynomial.notMem_support_iff.mp hd
      have hPj_mem_K2 : ∀ j, MvPolynomial.aeval y (P_j j) ∈ K₂ := by
        intro j
        induction P_j j using MvPolynomial.induction_on with
        | C a => rw [MvPolynomial.aeval_C]; exact algebraMap_mem K₂ a
        | add p₁ p₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | mul_X p₁ k h₁ => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem h₁ (hy_mem k)
      have heval0 : ∑ j ∈ J,
          (⟨MvPolynomial.aeval y (P_j j), hPj_mem_K2 j⟩ : K₂) • (K₁.val ∘ b) j = 0 := by
        have h1 : MvPolynomial.aeval y P = 0 := hP
        rw [hP_decomp, map_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Algebra.smul_def, Function.comp_apply, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_map_algebraMap, mul_comm]
        rfl
      have hli := hdisj.linearIndependent_left b.linearIndependent
      have hPj_mem : ∀ j ∈ J, P_j j ∈ vanishingIdeal k₀ y := by
        intro j hj
        have h0 := (linearIndependent_iff'.mp hli) J _ heval0 j hj
        exact congrArg Subtype.val h0
      rw [hP_decomp]
      refine Ideal.sum_mem _ fun j hj => ?_
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hPj_mem j hj))
    · rw [extendIdeal, Ideal.map_le_iff_le_comap]
      intro P hP
      show MvPolynomial.aeval y (MvPolynomial.map (algebraMap k₀ K₁) P) = 0
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hP

theorem thm_1_1_abelian_mtm_linear_disjointness_proved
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
      AlgebraicIndependent k₀ (Sum.elim x y)) := by
  have hstage : ∀ i, (asIntermediateFieldOver hk1).LinearDisjoint (asIntermediateFieldOver (hk2 i)) := by
    intro i
    let Di := D i
    have hG := lem_2_1_reductive_unipotent_goursat_proved
      Di.μ Di.ν Di.G Di.hG_le Di.hp1_surj Di.hp2_surj Di.hGoursatTriv
      Di.dimM Di.dimU Di.dimU 0 Di.dimG (fun h => by simpa using Di.hdim_fiber h) rfl
    have hdimG : Di.dimG = Di.dimM + Di.dimU := hG.2.2
    have hlow : ((Di.dimM + Di.dimU : ℕ) : Cardinal) ≤
        Algebra.trdeg Qbar (K₁ ⊔ K₂ i : IntermediateField Qbar L) := by
      rw [← hdimG]; exact Di.horbit_lower
    have hsq := thm_1_1_step3_orbit_squeeze_proved
      k₀ K₁ (K₂ i) hk1 (hk2 i) Di.dimM Di.dimU Di.htrdeg_k0 hlow Di.hdeligne_upper Di.htorsor_upper
    have hsup_eq : (asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i) :
        IntermediateField k₀ L) = asIntermediateFieldOver (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂ i)) := by
      apply le_antisymm
      · exact sup_le
          (fun x hx => (le_sup_left : K₁ ≤ K₁ ⊔ K₂ i) hx)
          (fun x hx => (le_sup_right : K₂ i ≤ K₁ ⊔ K₂ i) hx)
      · intro x hx
        let U : IntermediateField Qbar L :=
          { carrier := ((asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i) :
              IntermediateField k₀ L) : Set L)
            mul_mem' := (asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)).mul_mem'
            add_mem' := (asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)).add_mem'
            inv_mem' := (asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)).inv_mem'
            algebraMap_mem' := fun c =>
              algebraMap_mem (asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i))
                ⟨algebraMap Qbar L c, algebraMap_mem k₀ c⟩ }
        have hleU : (K₁ ⊔ K₂ i : IntermediateField Qbar L) ≤ U :=
          sup_le
            (fun z hz => (le_sup_left : asIntermediateFieldOver hk1 ≤
              asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)) hz)
            (fun z hz => (le_sup_right : asIntermediateFieldOver (hk2 i) ≤
              asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)) hz)
        exact hleU hx
    have htrdeg_rel : relTrdeg (le_sup_left : asIntermediateFieldOver hk1 ≤
        asIntermediateFieldOver hk1 ⊔ asIntermediateFieldOver (hk2 i)) = (Di.dimU : Cardinal) := by
      have hle_as : asIntermediateFieldOver hk1 ≤
          asIntermediateFieldOver (le_trans hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂ i)) :=
        fun x hx => (le_sup_left : K₁ ≤ K₁ ⊔ K₂ i) hx
      rw [relTrdeg_eq_of_eq _ hle_as hsup_eq,
        relTrdeg_asIntermediateFieldOver_eq hk1 (le_sup_left : K₁ ≤ K₁ ⊔ K₂ i)]
      exact hsq.2.2.2.2.2
    exact (thm_1_1_step4_pure_transc_linear_disjoint_proved
      (asIntermediateFieldOver hk1) (asIntermediateFieldOver (hk2 i)) Di.y Di.hK2_adjoin htrdeg_rel).2
  have hdir' : Directed (· ≤ ·) (fun i => asIntermediateFieldOver (hk2 i)) := by
    intro i j
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact ⟨k, hik, hjk⟩
  have hdisj := thm_1_1_directed_union_linear_disjoint_proved
    (asIntermediateFieldOver hk1) (fun i => asIntermediateFieldOver (hk2 i)) hdir' hstage
  exact ⟨hdisj, fun x y hx hy hxi hyi => linearDisjoint_joint_algIndep _ _ hdisj x y hx hy hxi hyi⟩

theorem rem_3_1_pure_abelian_obstruction_proved
    {k₀ L : Type*} [Field k₀] [Field L] [Algebra k₀ L] :
    (∀ (K₂ : IntermediateField k₀ L) (ρ : ℕ),
      IsPurelyTranscendentalOver k₀ K₂ ρ →
      ∀ α : L, α ∈ K₂ → IsAlgebraic k₀ α → α ∈ (⊥ : IntermediateField k₀ L)) ∧
    (∀ (K₁ K₂ : IntermediateField k₀ L),
      (∃ α : L, α ∈ K₁ ∧ α ∈ K₂ ∧ α ∉ (⊥ : IntermediateField k₀ L)) →
      ¬ K₁.LinearDisjoint K₂) := by
  classical
  constructor
  · suffices hstep : ∀ (ρ : ℕ) (F : IntermediateField k₀ L)
        (y : Fin ρ → L), AlgebraicIndependent F y →
        ∀ α : L, α ∈ IntermediateField.adjoin F (Set.range y) → IsAlgebraic F α →
          α ∈ F by
      rintro K₂ ρ ⟨y, hy, rfl⟩ α hα halg
      let F₀ : IntermediateField k₀ L := ⊥
      have hy0 : AlgebraicIndependent F₀ y := by
        rw [algebraicIndependent_iff]
        intro p hp
        let e : F₀ ≃ₐ[k₀] k₀ := IntermediateField.botEquiv k₀ L
        have hval_e : ∀ q : MvPolynomial (Fin ρ) F₀,
            MvPolynomial.aeval y (MvPolynomial.map e.toRingHom q) = MvPolynomial.aeval y q := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C a =>
            rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
            rcases a.2 with ⟨c, hc⟩
            have ha : a = algebraMap k₀ F₀ c := Subtype.ext hc.symm
            rw [ha]
            change algebraMap k₀ L (e (algebraMap k₀ F₀ c)) = (algebraMap k₀ F₀ c : L)
            rw [e.commutes]
            rfl
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add, map_add, map_add, h₁, h₂]
          | mul_X p₁ k h₁ =>
            rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_X, h₁]
        have hp' : MvPolynomial.aeval y (MvPolynomial.map e.toRingHom p) = 0 := by
          rw [hval_e p, hp]
        have hmap0 : MvPolynomial.map e.toRingHom p = 0 := (algebraicIndependent_iff.mp hy) _ hp'
        exact MvPolynomial.map_injective e.toRingHom e.injective (by rw [hmap0, map_zero])
      have hα0 : α ∈ IntermediateField.adjoin F₀ (Set.range y) := by
        have hle : IntermediateField.adjoin k₀ (Set.range y) ≤
            (IntermediateField.adjoin F₀ (Set.range y)).restrictScalars k₀ := by
          rw [IntermediateField.adjoin_le_iff]
          exact IntermediateField.subset_adjoin F₀ (Set.range y)
        exact hle hα
      have halg0 : IsAlgebraic F₀ α := halg.tower_top F₀
      exact hstep ρ F₀ y hy0 α hα0 halg0
    intro ρ
    induction ρ with
    | zero =>
      intro F y _ α hα _
      have hr : Set.range y = ∅ := Set.range_eq_empty y
      rw [hr, IntermediateField.adjoin_empty] at hα
      rcases hα with ⟨c, rfl⟩
      exact c.2
    | succ ρ ih =>
      intro F y hy α hα halg
      let y' : Fin ρ → L := fun i => y i.castSucc
      let t : L := y (Fin.last ρ)
      let F' : IntermediateField k₀ L := (IntermediateField.adjoin F (Set.range y')).restrictScalars k₀
      have hF_le_F' : F ≤ F' := fun x hx => algebraMap_mem (IntermediateField.adjoin F (Set.range y')) ⟨x, hx⟩
      have hy' : AlgebraicIndependent F y' := hy.comp Fin.castSucc (Fin.castSucc_injective ρ)
      have ht_transc : Transcendental F' t := by
        rintro ⟨p, hp0, hpeval⟩
        have hcoeff_div : ∀ k ∈ p.support, ∃ a b : MvPolynomial (Fin ρ) F,
            MvPolynomial.aeval y' b ≠ 0 ∧
              (p.coeff k : L) = MvPolynomial.aeval y' a / MvPolynomial.aeval y' b := by
          intro k _
          rcases mem_adjoin_eq_div (Set.range y') (p.coeff k).2 with ⟨u, v, hu, hv, hv0, heq⟩
          have hu_img : u ∈ (MvPolynomial.aeval y' : MvPolynomial (Fin ρ) F →ₐ[F] L).range := by
            rwa [MvPolynomial.aeval_range]
          have hv_img : v ∈ (MvPolynomial.aeval y' : MvPolynomial (Fin ρ) F →ₐ[F] L).range := by
            rwa [MvPolynomial.aeval_range]
          rcases hu_img with ⟨a, ha⟩
          rcases hv_img with ⟨b, hb⟩
          change MvPolynomial.aeval y' a = u at ha
          change MvPolynomial.aeval y' b = v at hb
          exact ⟨a, b, fun h0 => hv0 (hb.symm.trans h0), by rw [heq, ha, hb]⟩
        choose a b hb0 hceq using hcoeff_div
        let P : ∀ k, k ∈ p.support → MvPolynomial (Fin ρ) F := fun k hk =>
          a k hk * ∏ j ∈ p.support.attach.filter (fun j => j.1 ≠ k), b j.1 j.2
        have hprod_split : ∀ (k : ℕ) (hk : k ∈ p.support),
            (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) * (p.coeff k : L) =
              MvPolynomial.aeval y' (P k hk) := by
          intro k hk
          have hmem : (⟨k, hk⟩ : {x // x ∈ p.support}) ∈ p.support.attach :=
            Finset.mem_attach p.support ⟨k, hk⟩
          rw [← Finset.mul_prod_erase p.support.attach _ hmem, hceq k hk]
          have herase : p.support.attach.erase ⟨k, hk⟩ =
              p.support.attach.filter (fun j => j.1 ≠ k) := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_attach, and_true, true_and,
              ne_eq, Subtype.ext_iff]
          rw [herase]
          have hmul : MvPolynomial.aeval y' (b k hk) *
              ((∏ x ∈ p.support.attach.filter (fun j => j.1 ≠ k), MvPolynomial.aeval y' (b x.1 x.2)) *
                (MvPolynomial.aeval y' (a k hk) / MvPolynomial.aeval y' (b k hk))) =
              MvPolynomial.aeval y' (a k hk) *
                ∏ x ∈ p.support.attach.filter (fun j => j.1 ≠ k), MvPolynomial.aeval y' (b x.1 x.2) := by
            rw [mul_left_comm, mul_div_cancel₀ _ (hb0 k hk), mul_comm]
          rw [mul_assoc, hmul]
          simp only [P, map_mul, map_prod]
        let Q : MvPolynomial (Fin (ρ + 1)) F :=
          ∑ k ∈ p.support.attach,
            MvPolynomial.rename Fin.castSucc (P k.1 k.2) * (MvPolynomial.X (Fin.last ρ)) ^ k.1
        have hQ_eval : MvPolynomial.aeval y Q = 0 := by
          simp only [Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
          have h1 : ∑ k ∈ p.support.attach,
              MvPolynomial.aeval (y ∘ Fin.castSucc) (P k.1 k.2) * (y (Fin.last ρ)) ^ k.1 =
              (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) *
                Polynomial.aeval t p := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
            have hsum_supp : ∑ k ∈ Finset.range (p.natDegree + 1),
                (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) *
                  ((algebraMap F' L) (p.coeff k) * t ^ k) =
                ∑ k ∈ p.support,
                  (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) *
                    ((algebraMap F' L) (p.coeff k) * t ^ k) := by
              symm
              refine Finset.sum_subset ?_ ?_
              · intro k hk
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
              · intro k _ hk
                rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul, mul_zero]
            rw [hsum_supp, ← Finset.sum_attach p.support]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_assoc]
            change MvPolynomial.aeval y' (P k.1 k.2) * t ^ k.1 =
              (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) * (p.coeff k.1 : L) * t ^ k.1
            rw [hprod_split k.1 k.2]
          rw [h1, hpeval, mul_zero]
        have hQ0 : Q = 0 := (algebraicIndependent_iff.mp hy) Q hQ_eval
        have hdeg_mem : p.natDegree ∈ p.support :=
          Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
        have hPdeg_ne : P p.natDegree hdeg_mem ≠ 0 := by
          intro h0
          have hv : MvPolynomial.aeval y' (P p.natDegree hdeg_mem) = 0 := by rw [h0, map_zero]
          rw [← hprod_split p.natDegree hdeg_mem] at hv
          have hQne : (∏ j ∈ p.support.attach, MvPolynomial.aeval y' (b j.1 j.2)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr (fun j _ => hb0 j.1 j.2)
          have hlc0 : (p.coeff p.natDegree : L) = 0 := (mul_eq_zero.mp hv).resolve_left hQne
          exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (Subtype.ext hlc0)
        have hex : ∃ d₀, (P p.natDegree hdeg_mem).coeff d₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hPdeg_ne (MvPolynomial.ext _ _ (fun d => by rw [hall d]; rfl))
        rcases hex with ⟨d₀, hd₀⟩
        let d : Fin (ρ + 1) →₀ ℕ :=
          d₀.mapDomain Fin.castSucc + Finsupp.single (Fin.last ρ) p.natDegree
        have hcoeff_d : Q.coeff d = 0 := by rw [hQ0]; rfl
        simp only [Q, MvPolynomial.coeff_sum] at hcoeff_d
        have hterm : ∀ k ∈ p.support.attach,
            (MvPolynomial.rename Fin.castSucc (P k.1 k.2) * (MvPolynomial.X (Fin.last ρ)) ^ k.1).coeff d =
              if k.1 = p.natDegree then (P k.1 k.2).coeff d₀ else 0 := by
          intro k _
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
          have hd_last : d (Fin.last ρ) = p.natDegree := by
            simp only [d, Finsupp.add_apply, Finsupp.single_eq_same]
            have hnotr : Fin.last ρ ∉ Set.range (Fin.castSucc : Fin ρ → Fin (ρ + 1)) := by
              rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
            have : d₀.mapDomain Fin.castSucc (Fin.last ρ) = 0 :=
              Finsupp.mapDomain_of_notMem_range d₀ (Fin.last ρ) hnotr
            rw [this, zero_add]
          by_cases hk : k.1 = p.natDegree
          · simp only [hk, ↓reduceIte, mul_one]
            have hle : Finsupp.single (Fin.last ρ) p.natDegree ≤ d := by
              intro i
              by_cases hi : i = Fin.last ρ
              · subst hi; simp [hd_last]
              · simp [hi]
            have hsub : d - Finsupp.single (Fin.last ρ) p.natDegree = d₀.mapDomain Fin.castSucc := by
              ext i; simp [d]
            simp only [hle, ↓reduceIte, hsub,
              MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective ρ)]
          · simp only [hk, ↓reduceIte, mul_one]
            split_ifs with hle
            · have hne0 : (d - Finsupp.single (Fin.last ρ) k.1) (Fin.last ρ) ≠ 0 := by
                have hk_le : k.1 ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k.1 k.2
                simp only [Finsupp.tsub_apply, hd_last, Finsupp.single_eq_same]
                omega
              have hzero_rename : ∀ (f : MvPolynomial (Fin ρ) F) (e : Fin (ρ + 1) →₀ ℕ),
                  e (Fin.last ρ) ≠ 0 → (MvPolynomial.rename Fin.castSucc f).coeff e = 0 := by
                intro f
                induction f using MvPolynomial.induction_on' with
                | monomial m c =>
                  intro e he
                  rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
                  have hne_m : m.mapDomain Fin.castSucc ≠ e := by
                    intro hm
                    have hnotr : Fin.last ρ ∉ Set.range (Fin.castSucc : Fin ρ → Fin (ρ + 1)) := by
                      rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
                    have h0 : e (Fin.last ρ) = 0 := by
                      rw [← hm]
                      exact Finsupp.mapDomain_of_notMem_range m (Fin.last ρ) hnotr
                    exact he h0
                  simp [hne_m]
                | add f₁ f₂ h₁ h₂ =>
                  intro e he
                  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁ e he, h₂ e he, add_zero]
              exact hzero_rename (P k.1 k.2) (d - Finsupp.single (Fin.last ρ) k.1) hne0
            · rfl
        rw [Finset.sum_congr rfl hterm] at hcoeff_d
        rw [Finset.sum_eq_single ⟨p.natDegree, hdeg_mem⟩] at hcoeff_d
        · simp only [↓reduceIte] at hcoeff_d
          exact hd₀ hcoeff_d
        · intro k _ hne
          have : k.1 ≠ p.natDegree := fun h => hne (Subtype.ext h)
          simp [this]
        · intro hnot
          exact absurd (Finset.mem_attach p.support ⟨p.natDegree, hdeg_mem⟩) hnot
      have hα_in_F't : α ∈ IntermediateField.adjoin F' ({t} : Set L) := by
        let U : IntermediateField F L :=
          { carrier := (IntermediateField.adjoin F' ({t} : Set L) : Set L)
            mul_mem' := (IntermediateField.adjoin F' ({t} : Set L)).mul_mem'
            add_mem' := (IntermediateField.adjoin F' ({t} : Set L)).add_mem'
            inv_mem' := (IntermediateField.adjoin F' ({t} : Set L)).inv_mem'
            algebraMap_mem' := fun c =>
              algebraMap_mem (IntermediateField.adjoin F' ({t} : Set L)) ⟨c.1, hF_le_F' c.2⟩ }
        have hle : IntermediateField.adjoin F (Set.range y) ≤ U := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          refine Fin.lastCases ?_ ?_ i
          · exact IntermediateField.subset_adjoin F' {t} (Set.mem_singleton t)
          · intro j
            exact algebraMap_mem (IntermediateField.adjoin F' {t})
              ⟨y' j, IntermediateField.subset_adjoin F (Set.range y') ⟨j, rfl⟩⟩
        exact hle hα
      have halg_F' : IsAlgebraic F' α := by
        let _ : Algebra F F' := (IntermediateField.inclusion hF_le_F').toAlgebra
        have _ : IsScalarTower F F' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
        exact halg.tower_top F'
      rcases mem_adjoin_eq_div ({t} : Set L) hα_in_F't with ⟨a, b, ha, hb, hb0, hα_eq⟩
      have ha_poly : ∃ p : Polynomial F', Polynomial.aeval t p = a := by
        rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
        exact ha
      have hb_poly : ∃ q : Polynomial F', Polynomial.aeval t q = b := by
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
        exact hb
      rcases ha_poly with ⟨p, hp⟩
      rcases hb_poly with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by
        intro h0; subst h0; simp at hq; exact hb0 hq.symm
      let Kα : IntermediateField F' L := IntermediateField.adjoin F' {α}
      have hKα_alg : Algebra.IsAlgebraic F' Kα :=
        IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact isAlgebraic_iff_isIntegral.mp halg_F')
      have ht_transc_Kα : Transcendental Kα t :=
        (Algebra.IsAlgebraic.transcendental_iff (R := F') (S := Kα) (a := t)).mp ht_transc
      let R : Polynomial Kα :=
        p.map (algebraMap F' Kα) -
          Polynomial.C ⟨α, IntermediateField.subset_adjoin F' {α} (Set.mem_singleton α)⟩ *
            q.map (algebraMap F' Kα)
      have hR_eval : Polynomial.aeval t R = 0 := by
        simp only [R, map_sub, map_mul, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C]
        change Polynomial.aeval t p - α * Polynomial.aeval t q = 0
        rw [hp, hq, hα_eq, div_mul_cancel₀ _ hb0, sub_self]
      have hR_zero : R = 0 := by
        by_contra hR0
        exact ht_transc_Kα ⟨R, hR0, hR_eval⟩
      have hd := congrArg (fun f => f.coeff q.natDegree) hR_zero
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_zero] at hd
      have hqd_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      have hα_in_F' : α ∈ IntermediateField.adjoin F (Set.range y') := by
        have h1 : (p.coeff q.natDegree : L) - α * (q.coeff q.natDegree : L) = 0 :=
          congrArg Subtype.val hd
        have h2 : α = ((p.coeff q.natDegree / q.coeff q.natDegree : F') : L) := by
          have hne : (q.coeff q.natDegree : L) ≠ 0 := by
            intro h0; exact hqd_ne (Subtype.ext h0)
          rw [IntermediateField.coe_div]
          exact eq_div_of_mul_eq hne (sub_eq_zero.mp h1).symm
        rw [h2]
        exact (p.coeff q.natDegree / q.coeff q.natDegree).2
      exact ih F y' hy' α hα_in_F' halg
  · rintro K₁ K₂ ⟨α, h1, h2, hnot⟩ hdisj
    have hinf : K₁ ⊓ K₂ = ⊥ := hdisj.inf_eq_bot
    have hmem : α ∈ (⊥ : IntermediateField k₀ L) := hinf ▸ ⟨h1, h2⟩
    exact hnot hmem

end RohrlichLang.Proofs
