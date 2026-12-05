import OMAStatements.S_mo_67489

open OMA.S_mo_67489 Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  classical
  intro G X _ _ _ _ H Y hmeet hsep
  let qH : Y → Quotient (MulAction.orbitRel H Y) := Quotient.mk (MulAction.orbitRel H Y)
  let qG : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  have hqH : IsQuotientMap qH := isQuotientMap_quotient_mk'
  have hqG : IsOpenQuotientMap qG := MulAction.isOpenQuotientMap_quotientMk
  have hc : Continuous (shrinkMap H Y) :=
    hqH.continuous_iff.mpr (hqG.continuous.comp continuous_subtype_val)
  have hi : Function.Injective (shrinkMap H Y) := by
    intro u v
    refine Quotient.inductionOn₂ u v fun y z he => ?_
    apply Quotient.sound
    change MulAction.orbitRel H Y y z
    rw [MulAction.orbitRel_apply]
    apply hsep
    have h : qG (y : X) = qG (z : X) := he
    have h' : MulAction.orbitRel G X (y : X) (z : X) := Quotient.exact h
    rwa [MulAction.orbitRel_apply] at h'
  have hs : Function.Surjective (shrinkMap H Y) := by
    intro u
    refine Quotient.inductionOn u fun x => ?_
    obtain ⟨y, hy⟩ := hmeet x
    refine ⟨qH y, ?_⟩
    change qG (y : X) = qG x
    symm
    apply Quotient.sound
    change MulAction.orbitRel G X x (y : X)
    rwa [MulAction.orbitRel_apply]
  refine ⟨hc, ⟨hi, hs⟩, ?_⟩
  let e := Equiv.ofBijective (shrinkMap H Y) ⟨hi, hs⟩
  rintro (ho | ⟨hk, ht⟩)
  · have hopen : IsOpenMap (shrinkMap H Y) := by
      intro U hU
      have hcont : Continuous qH := hqH.continuous
      have hEq : shrinkMap H Y '' U = (qG ∘ Subtype.val) '' (qH ⁻¹' U) := by
        ext w
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨y, rfl⟩ := hqH.surjective v
          exact ⟨y, hv, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨qH y, hy, rfl⟩
      rw [hEq]
      exact (hqG.isOpenMap.comp ho.isOpenMap_subtype_val) _ (hU.preimage hcont)
    exact ⟨e.toHomeomorphOfContinuousOpen hc hopen, rfl⟩
  · letI : CompactSpace Y := isCompact_iff_compactSpace.mp hk
    letI := ht
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hc, rfl⟩
