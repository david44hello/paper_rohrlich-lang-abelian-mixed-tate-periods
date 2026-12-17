/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import RohrlichLang.Defs.Core

noncomputable section

namespace RohrlichLang.Proofs

open RohrlichLang

theorem lem_2_1_kernel_slice_surj_proved
    {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H))
    (hG : G ≤ fiberProduct μ ν)
    (hp1 : Function.Surjective (fstRestrict G))
    (hp2 : Function.Surjective (sndRestrict G)) :
    (∀ m : μ.ker, ∃ u : ν.ker, (m.1, u.1) ∈ kernelSlice μ ν G) ∧
    (∀ u : ν.ker, ∃ m : μ.ker, (m.1, u.1) ∈ kernelSlice μ ν G) := by
  constructor
  · intro m
    rcases hp1 m.1 with ⟨⟨⟨m', h⟩, hg⟩, hm'⟩
    change m' = m.1 at hm'
    subst hm'
    have hfib : μ m.1 = ν h := hG hg
    have hu : h ∈ ν.ker := by
      show ν h = 1
      rw [← hfib]
      exact m.2
    exact ⟨⟨h, hu⟩, hg, m.2, hu⟩
  · intro u
    rcases hp2 u.1 with ⟨⟨⟨m, h'⟩, hg⟩, hh'⟩
    change h' = u.1 at hh'
    subst hh'
    have hfib : μ m = ν u.1 := hG hg
    have hm : m ∈ μ.ker := by
      show μ m = 1
      rw [hfib]
      exact u.2
    exact ⟨⟨m, hm⟩, hg, hm, u.2⟩

theorem lem_2_1_goursat_iso_proved
    {M H Q : Type*} [Group M] [Group H] [Group Q]
    (μ : M →* Q) (ν : H →* Q) (G : Subgroup (M × H))
    (hG : G ≤ fiberProduct μ ν)
    (hp1 : Function.Surjective (fstRestrict G))
    (hp2 : Function.Surjective (sndRestrict G)) :
    ∃ (hN₁ : (goursatLeftNormal μ G).Normal) (hN₂ : (goursatRightNormal ν G).Normal),
      letI := hN₁; letI := hN₂
      ∃ φ : (μ.ker ⧸ goursatLeftNormal μ G) ≃* (ν.ker ⧸ goursatRightNormal ν G),
        ∀ (m : μ.ker) (u : ν.ker), (m.1, u.1) ∈ kernelSlice μ ν G →
          φ (QuotientGroup.mk m) = QuotientGroup.mk u := by
  have ⟨hsurj1, hsurj2⟩ := lem_2_1_kernel_slice_surj_proved μ ν G hG hp1 hp2
  have hN₁ : (goursatLeftNormal μ G).Normal := by
    constructor
    intro n hn m
    rcases hsurj1 m with ⟨u, hu⟩
    have hconj : (m.1, u.1) * (n.1, (1 : H)) * (m.1, u.1)⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem hu.1 hn) (G.inv_mem hu.1)
    simpa [goursatLeftNormal, Prod.mk_mul_mk, Prod.inv_mk] using hconj
  have hN₂ : (goursatRightNormal ν G).Normal := by
    constructor
    intro n hn u
    rcases hsurj2 u with ⟨m, hm⟩
    have hconj : (m.1, u.1) * ((1 : M), n.1) * (m.1, u.1)⁻¹ ∈ G :=
      G.mul_mem (G.mul_mem hm.1 hn) (G.inv_mem hm.1)
    simpa [goursatRightNormal, Prod.mk_mul_mk, Prod.inv_mk] using hconj
  refine ⟨hN₁, hN₂, ?_⟩
  let _ := hN₁
  let _ := hN₂
  have hwelldef : ∀ (m : μ.ker) (u₁ u₂ : ν.ker),
      (m.1, u₁.1) ∈ kernelSlice μ ν G → (m.1, u₂.1) ∈ kernelSlice μ ν G →
      (QuotientGroup.mk u₁ : ν.ker ⧸ goursatRightNormal ν G) = QuotientGroup.mk u₂ := by
    intro m u₁ u₂ h1 h2
    rw [QuotientGroup.eq]
    have hmem : (m.1, u₁.1)⁻¹ * (m.1, u₂.1) ∈ G := G.mul_mem (G.inv_mem h1.1) h2.1
    simpa [goursatRightNormal, Prod.inv_mk, Prod.mk_mul_mk] using hmem
  let f : μ.ker →* (ν.ker ⧸ goursatRightNormal ν G) :=
    { toFun := fun m => QuotientGroup.mk (Classical.choose (hsurj1 m))
      map_one' := by
        have h1 : ((1 : μ.ker).1, (1 : ν.ker).1) ∈ kernelSlice μ ν G :=
          ⟨G.one_mem, (1 : μ.ker).2, (1 : ν.ker).2⟩
        exact hwelldef 1 _ 1 (Classical.choose_spec (hsurj1 1)) h1
      map_mul' := fun m₁ m₂ => by
        let u₁ := Classical.choose (hsurj1 m₁)
        let u₂ := Classical.choose (hsurj1 m₂)
        have hu₁ : (m₁.1, u₁.1) ∈ kernelSlice μ ν G := Classical.choose_spec (hsurj1 m₁)
        have hu₂ : (m₂.1, u₂.1) ∈ kernelSlice μ ν G := Classical.choose_spec (hsurj1 m₂)
        have hmul : ((m₁ * m₂).1, (u₁ * u₂).1) ∈ kernelSlice μ ν G := by
          exact ⟨G.mul_mem hu₁.1 hu₂.1, (m₁ * m₂).2, (u₁ * u₂).2⟩
        rw [← QuotientGroup.mk_mul]
        exact hwelldef (m₁ * m₂) _ (u₁ * u₂) (Classical.choose_spec (hsurj1 (m₁ * m₂))) hmul }
  have hf_eq : ∀ (m : μ.ker) (u : ν.ker), (m.1, u.1) ∈ kernelSlice μ ν G →
      f m = QuotientGroup.mk u := by
    intro m u hmu
    exact hwelldef m _ u (Classical.choose_spec (hsurj1 m)) hmu
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u =>
      rcases hsurj2 u with ⟨m, hm⟩
      exact ⟨m, hf_eq m u hm⟩
  have hf_ker : f.ker = goursatLeftNormal μ G := by
    ext m
    constructor
    · intro hm
      let u := Classical.choose (hsurj1 m)
      have hu : (m.1, u.1) ∈ kernelSlice μ ν G := Classical.choose_spec (hsurj1 m)
      have huN₂ : u ∈ goursatRightNormal ν G :=
        (QuotientGroup.eq_one_iff u).mp hm
      have hmem : (m.1, u.1) * ((1 : M), u.1)⁻¹ ∈ G :=
        G.mul_mem hu.1 (G.inv_mem huN₂)
      simpa [goursatLeftNormal, Prod.inv_mk, Prod.mk_mul_mk] using hmem
    · intro hm
      have h1 : (m.1, (1 : ν.ker).1) ∈ kernelSlice μ ν G := ⟨hm, m.2, (1 : ν.ker).2⟩
      show f m = 1
      rw [hf_eq m 1 h1]
      rfl
  let φ : (μ.ker ⧸ goursatLeftNormal μ G) ≃* (ν.ker ⧸ goursatRightNormal ν G) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  refine ⟨φ, ?_⟩
  intro m u hmu
  change f m = QuotientGroup.mk u
  exact hf_eq m u hmu

theorem lem_2_1_identity_component_reduction_proved
    {M₁ U : Type*} [Group M₁] [Group U]
    (M₁_id : Subgroup M₁)
    (N₁ : Subgroup M₁) [N₁.Normal]
    (N₂ : Subgroup U) [N₂.Normal]
    (hsurj : Function.Surjective ((QuotientGroup.mk' N₁).comp M₁_id.subtype))
    (hiso : M₁ ⧸ N₁ ≃* U ⧸ N₂) :
    Nonempty ((M₁_id ⧸ N₁.subgroupOf M₁_id) ≃* (U ⧸ N₂)) := by
  let f : M₁_id →* M₁ ⧸ N₁ := (QuotientGroup.mk' N₁).comp M₁_id.subtype
  have hker : f.ker = N₁.subgroupOf M₁_id := by
    ext x
    simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective f hsurj).trans hiso)⟩

theorem lem_2_1_reductive_unipotent_goursat_proved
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
    dimG = dimM + dimU := by
  rcases lem_2_1_goursat_iso_proved μ ν G hG hp1 hp2 with ⟨hN₁, hN₂, φ, _⟩
  let _ := hN₁
  let _ := hN₂
  have hsub : Subsingleton (ν.ker ⧸ goursatRightNormal ν G) := hTriv hN₁ hN₂ ⟨φ⟩
  have hright_all : ∀ u : ν.ker, ((1 : M), u.1) ∈ G := by
    intro u
    have h1 : (QuotientGroup.mk u : ν.ker ⧸ goursatRightNormal ν G) = 1 :=
      Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff u).mp h1
  have hG_eq : G = fiberProduct μ ν := by
    apply le_antisymm hG
    rintro ⟨m, h⟩ hmh
    rcases hp1 m with ⟨⟨⟨m', h'⟩, hg⟩, hm'⟩
    change m' = m at hm'
    rw [hm'] at hg
    have hfib' : μ m = ν h' := hG hg
    have hu : h'⁻¹ * h ∈ ν.ker := by
      show ν (h'⁻¹ * h) = 1
      rw [map_mul, map_inv, ← hfib', show μ m = ν h from hmh, inv_mul_cancel]
    have h1u : ((1 : M), h'⁻¹ * h) ∈ G := hright_all ⟨h'⁻¹ * h, hu⟩
    have hprod : (m, h') * ((1 : M), h'⁻¹ * h) ∈ G := G.mul_mem hg h1u
    simpa [Prod.mk_mul_mk] using hprod
  have hslice : kernelSlice μ ν G = μ.ker.prod ν.ker := by
    rw [kernelSlice, hG_eq, inf_eq_right]
    rintro ⟨m, h⟩ ⟨hm, hh⟩
    show μ m = ν h
    rw [hm, hh]
  have hdim_eq : dimG = dimM + dimU := by
    have hf := hdim_fiber hG_eq
    omega
  exact ⟨hslice, hG_eq, hdim_eq⟩

end RohrlichLang.Proofs
