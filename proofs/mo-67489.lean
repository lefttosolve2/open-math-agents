import OMAStatements.S_mo_67489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y h1 h2
  have hS : ∀ y : Y, OMA.S_mo_67489.shrinkMap H Y (Quotient.mk'' y : Quotient (MulAction.orbitRel H Y)) =
      (Quotient.mk'' (y : X) : Quotient (MulAction.orbitRel G X)) :=
    fun y => rfl
  have hcont : Continuous (OMA.S_mo_67489.shrinkMap H Y) := by
    unfold OMA.S_mo_67489.shrinkMap
    exact continuous_subtype_val.quotient_map' _
  have hbij : Function.Bijective (OMA.S_mo_67489.shrinkMap H Y) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn' with
      | h y =>
      induction b using Quotient.inductionOn' with
      | h z =>
      intro h
      rw [hS, hS] at h
      have h' := Quotient.exact' h
      apply Quotient.sound'
      have : (y : X) ∈ MulAction.orbit G (z : X) := h'
      exact h2 y z this
    · intro q
      induction q using Quotient.inductionOn' with
      | h x =>
      obtain ⟨y, hy⟩ := h1 x
      refine ⟨(Quotient.mk'' y : Quotient (MulAction.orbitRel H Y)), ?_⟩
      rw [hS]
      apply Quotient.sound'
      exact MulAction.mem_orbit_symm.1 hy
  refine ⟨hcont, hbij, ?_⟩
  rintro (hopen | ⟨hcomp, hT2⟩)
  · have hom : IsOpenMap (OMA.S_mo_67489.shrinkMap H Y) := by
      intro U hU
      let U' : Set Y := (Quotient.mk'' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' U
      have hU' : IsOpen U' := hU
      have hU'' : IsOpen (Subtype.val '' U' : Set X) := hopen.isOpenMap_subtype_val U' hU'
      have heq : OMA.S_mo_67489.shrinkMap H Y '' U =
          (Quotient.mk'' : X → Quotient (MulAction.orbitRel G X)) '' (Subtype.val '' U') := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          induction p using Quotient.inductionOn' with
          | h y => exact ⟨(y : X), ⟨y, hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨(Quotient.mk'' y : Quotient (MulAction.orbitRel H Y)), hy, rfl⟩
      rw [heq]
      exact isOpenMap_quotient_mk'_mul _ hU''
    exact ⟨Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ hbij) hcont hom, rfl⟩
  · haveI : CompactSpace Y := isCompact_iff_compactSpace.1 hcomp
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont, rfl⟩
