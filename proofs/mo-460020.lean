import OMAStatements.S_mo_460020

open Set OMA.S_mo_460020

theorem OMA.solution : type_of% @OMA.S_mo_460020.main := by
  intro X Y _ _ D f _
  classical
  have preimage (V : Set Y) :
      totalize D f ⁻¹' (Option.some '' V) = Subtype.val '' (f ⁻¹' V) := by
    ext x
    by_cases hx : x ∈ D
    · simp [totalize, hx, Subtype.exists, eq_comm]
    · simp [totalize, hx, Subtype.exists, eq_comm]
  have hOpen (V : Set Y) (hV : IsOpen V) :
      @IsOpen (Option Y) (partialTarget Y) (Option.some '' V) := by
    change IsOpen (Option.some ⁻¹' (Option.some '' V)) ∧
      (none ∈ Option.some '' V → Option.some '' V = univ)
    rw [Set.preimage_image_eq V (fun _ _ h => Option.some.inj h)]
    exact ⟨hV, by simp⟩
  constructor
  · rw [continuous_def]
    constructor
    · intro h
      have hd : IsOpen D := by
        have H := h _ (hOpen univ isOpen_univ)
        rw [preimage] at H
        simpa [Subtype.range_coe] using H
      refine ⟨hd, continuous_def.2 fun V hV => ?_⟩
      have H := h _ (hOpen V hV)
      rw [preimage] at H
      have H' := H.preimage (continuous_subtype_val : Continuous (Subtype.val : D → X))
      rw [Set.preimage_image_eq (f ⁻¹' V) Subtype.val_injective] at H'
      exact H'
    · rintro ⟨hD, hf⟩ U hU
      change IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ) at hU
      by_cases hn : none ∈ U
      · simp [hU.2 hn]
      · have heq : U = Option.some '' (Option.some ⁻¹' U) := by
          ext a
          cases a <;> simp [hn]
        rw [heq, preimage]
        exact hD.isOpenMap_subtype_val _ ((continuous_def.1 hf) _ hU.1)
  · intro K _ U hU
    change IsOpen (Option.some ⁻¹' U) ∧ (none ∈ U → U = univ) at hU
    constructor
    · intro h
      by_cases hn : none ∈ U
      · exact Or.inl (hU.2 hn)
      · right
        intro x hx
        have hh := h (mem_image_of_mem _ hx)
        by_cases hd : x ∈ D
        · exact ⟨hd, by simpa [totalize, hd] using hh⟩
        · exact False.elim (hn (by simpa [totalize, hd] using hh))
    · rintro (rfl | h)
      · exact subset_univ _
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hd, hh⟩ := h x hx
        simpa [totalize, hd] using hh
