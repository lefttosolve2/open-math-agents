import OMAStatements.S_mo_441060

open Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_441060.main := by
  intro X _ R
  have hq : IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  have hpre : ∀ U : Set X, Quotient.mk R ⁻¹' (Quotient.mk R '' U) = OMA.S_mo_441060.hit R U := by
    intro U
    ext x
    simp only [mem_preimage, mem_image, OMA.S_mo_441060.hit, mem_setOf_eq, Quotient.eq]
    constructor
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, Setoid.symm' R h⟩
    · rintro ⟨u, hu, h⟩; exact ⟨u, hu, Setoid.symm' R h⟩
  refine ⟨⟨fun h U hU => ?_, fun h U hU => ?_⟩, ⟨fun h C hC => ?_, fun h C hC => ?_⟩, ?_⟩
  · rw [← hq.isOpen_preimage, hpre]; exact h U hU
  · rw [← hpre, hq.isOpen_preimage]; exact h U hU
  · rw [← hq.isClosed_preimage, hpre]; exact h C hC
  · rw [← hpre, hq.isClosed_preimage]; exact h C hC
  · intro _ h
    refine ⟨fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h x =>
      rw [← hq.isClosed_preimage, ← Set.image_singleton, hpre]
      exact h {x} isClosed_singleton
