import OMAStatements.S_mo_67489
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y h1 h2
  have hcont : Continuous (OMA.S_mo_67489.shrinkMap H Y) := by
    unfold OMA.S_mo_67489.shrinkMap
    exact Continuous.quotient_map' continuous_subtype_val _
  have hinj : Function.Injective (OMA.S_mo_67489.shrinkMap H Y) := by
    intro a b
    induction a using Quotient.inductionOn' with
    | h y =>
    induction b using Quotient.inductionOn' with
    | h z =>
    intro hab
    have hyz : (MulAction.orbitRel G X) (y : X) (z : X) := Quotient.eq''.1 hab
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply] at hyz
    change (MulAction.orbitRel H Y) y z
    rw [MulAction.orbitRel_apply]
    exact h2 y z hyz
  have hsurj : Function.Surjective (OMA.S_mo_67489.shrinkMap H Y) := by
    intro b
    induction b using Quotient.inductionOn' with
    | h x =>
    obtain ⟨y, hy⟩ := h1 x
    refine ⟨Quotient.mk'' y, ?_⟩
    symm
    apply Quotient.sound'
    change (MulAction.orbitRel G X) x (y : X)
    rw [MulAction.orbitRel_apply]
    exact hy
  refine ⟨hcont, ⟨hinj, hsurj⟩, ?_⟩
  rintro (hopen | ⟨hcomp, hT2⟩)
  · have hopenmap : IsOpenMap (OMA.S_mo_67489.shrinkMap H Y) := by
      intro W hW
      have hV : IsOpen ((Quotient.mk'' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' W) :=
        hW.preimage continuous_quotient_mk'
      have h3 : IsOpen ((Subtype.val : Y → X) ''
          ((Quotient.mk'' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' W)) :=
        hopen.isOpenMap_subtype_val _ hV
      have h4 := isOpenMap_quotient_mk'_mul (Γ := G) (T := X) _ h3
      convert h4 using 1
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        induction w using Quotient.inductionOn' with
        | h y => exact ⟨y, ⟨y, hw, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨Quotient.mk'' y, hy, rfl⟩
    exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopenmap, rfl⟩
  · haveI : CompactSpace Y := isCompact_iff_compactSpace.1 hcomp
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont, rfl⟩
