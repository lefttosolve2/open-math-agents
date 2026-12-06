import OMAStatements.S_mo_343787
import Mathlib

open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  classical
  intro A _ F _ C _ φ
  constructor
  · intro h
    let L0 : (⨁ a : A, OMA.S_mo_343787.Fiber F a) →+ C := DirectSum.toAddMonoid φ
    have hker : OMA.S_mo_343787.relationSubgroup F ≤ L0.ker := by
      unfold OMA.S_mo_343787.relationSubgroup
      rw [AddSubgroup.closure_le]
      rintro g ⟨a, b, t, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, L0,
        DirectSum.toAddMonoid_of]
      rw [h a b t]
      exact sub_self _
    refine ⟨QuotientAddGroup.lift (OMA.S_mo_343787.relationSubgroup F) L0 hker, ?_, ?_⟩
    · intro a t
      simp only [OMA.S_mo_343787.inclusion, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.lift_mk, L0, DirectSum.toAddMonoid_of]
    · intro L' hL'
      apply QuotientAddGroup.addMonoidHom_ext
      apply DirectSum.addHom_ext
      intro a t
      have h1 := hL' a t
      simp only [OMA.S_mo_343787.inclusion, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply] at h1
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, h1,
        QuotientAddGroup.lift_mk, L0, DirectSum.toAddMonoid_of]
  · rintro ⟨L, hL, -⟩ a b t
    rw [← hL, ← hL, ← hL, ← map_add]
    have hmem : DirectSum.of (OMA.S_mo_343787.Fiber F) (a + b) t -
        (DirectSum.of (OMA.S_mo_343787.Fiber F) a (OMA.S_mo_343787.split F a b t).1 +
          DirectSum.of (OMA.S_mo_343787.Fiber F) b (OMA.S_mo_343787.split F a b t).2) ∈
          OMA.S_mo_343787.relationSubgroup F := by
      unfold OMA.S_mo_343787.relationSubgroup
      exact AddSubgroup.subset_closure ⟨a, b, t, rfl⟩
    have : OMA.S_mo_343787.inclusion F (a + b) t =
        OMA.S_mo_343787.inclusion F a (OMA.S_mo_343787.split F a b t).1 +
          OMA.S_mo_343787.inclusion F b (OMA.S_mo_343787.split F a b t).2 := by
      simp only [OMA.S_mo_343787.inclusion, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        ← QuotientAddGroup.mk_add]
      exact (QuotientAddGroup.eq_iff_sub_mem).mpr hmem
    rw [this]
