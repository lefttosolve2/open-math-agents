import OMAStatements.S_mo_67489
import Mathlib

open OMA.S_mo_67489
open Set

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y hsurj hinj
  have hcont : Continuous (shrinkMap H Y) := Continuous.quotient_map' continuous_subtype_val _
  have hmk : ∀ y : Y, shrinkMap H Y (Quotient.mk'' y) = Quotient.mk'' (y : X) := fun y => rfl
  have hbij : Function.Bijective (shrinkMap H Y) := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn' with
      | h y =>
        induction b using Quotient.inductionOn' with
        | h z =>
          rw [hmk, hmk, Quotient.eq'', MulAction.orbitRel_apply] at hab
          apply Quotient.sound'
          rw [MulAction.orbitRel_apply]
          exact hinj y z hab
    · intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        obtain ⟨y, hy⟩ := hsurj x
        refine ⟨Quotient.mk'' y, ?_⟩
        rw [hmk]
        apply Quotient.sound'
        rw [MulAction.orbitRel_apply]
        exact MulAction.mem_orbit_symm.mp hy
  refine ⟨hcont, hbij, fun hY => ?_⟩
  let e := Equiv.ofBijective _ hbij
  rcases hY with hopen | ⟨hcpt, hT2⟩
  · have hom : IsOpenMap (shrinkMap H Y) := by
      letI : Setoid Y := MulAction.orbitRel H Y
      intro U hU
      have hpre : IsOpen ((Quotient.mk' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' U) :=
        continuous_quotient_mk'.isOpen_preimage U hU
      have hX : IsOpen (Subtype.val '' ((Quotient.mk' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' U)) :=
        hopen.isOpenMap_subtype_val _ hpre
      have hO := isOpenMap_quotient_mk'_mul (Γ := G) (T := X) _ hX
      convert hO using 1
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        induction p using Quotient.inductionOn' with
        | h y => exact ⟨(y : X), ⟨y, hp, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨_, hy, rfl⟩
    exact ⟨Equiv.toHomeomorphOfContinuousOpen e hcont hom, rfl⟩
  · haveI : CompactSpace Y := isCompact_iff_compactSpace.mp hcpt
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hcont, rfl⟩
