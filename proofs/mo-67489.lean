import OMAStatements.S_mo_67489
import Mathlib

/-!
The induced map is a lift of the continuous map Y → X → X / G, hence continuous; it is
surjective because every orbit meets Y and injective because two points of Y in the same
G-orbit are in the same H-orbit. If Y is open, the image of an open set U is the image in X / G
of the open set of Y lying over U, open because the orbit map of a group action is open; if Y is
compact and X / G is Hausdorff, a continuous bijection from a compact space is a homeomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y h1 h2
  have hcont : Continuous (OMA.S_mo_67489.shrinkMap H Y) :=
    Continuous.quotient_map' continuous_subtype_val _
  have hinj : Function.Injective (OMA.S_mo_67489.shrinkMap H Y) := by
    rintro ⟨a⟩ ⟨b⟩ h
    have h' : (Quotient.mk _ (a : X) : Quotient (MulAction.orbitRel G X))
        = Quotient.mk _ (b : X) := h
    have hab : (a : X) ∈ MulAction.orbit G (b : X) :=
      MulAction.orbitRel_apply.1 (Quotient.exact h')
    exact Quotient.sound (MulAction.orbitRel_apply.2 (h2 a b hab))
  have hsurj : Function.Surjective (OMA.S_mo_67489.shrinkMap H Y) := by
    rintro ⟨x⟩
    obtain ⟨y, hy⟩ := h1 x
    exact ⟨Quotient.mk _ y,
      Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_symm.1 hy))⟩
  refine ⟨hcont, ⟨hinj, hsurj⟩, ?_⟩
  rintro (hY | ⟨hY, hT2⟩)
  · have hopen : IsOpenMap (OMA.S_mo_67489.shrinkMap H Y) := by
      intro U hU
      have hV : IsOpen ((Quotient.mk (MulAction.orbitRel H Y)) ⁻¹' U) := hU
      have hEq : OMA.S_mo_67489.shrinkMap H Y '' U
          = (Quotient.mk (MulAction.orbitRel G X)) ''
              (Subtype.val '' ((Quotient.mk (MulAction.orbitRel H Y)) ⁻¹' U)) := by
        ext z
        constructor
        · rintro ⟨⟨y⟩, hw, rfl⟩
          exact ⟨y.val, ⟨y, hw, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨_, hy, rfl⟩
      rw [hEq]
      exact isOpenMap_quotient_mk'_mul (Γ := G) _ (hY.isOpenMap_subtype_val _ hV)
    exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
      rfl⟩
  · have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
    have := hT2
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont,
      rfl⟩
