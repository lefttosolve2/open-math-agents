import OMAStatements.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hclosed
  constructor
  · intro hinv
    let insertLeft : (Fin n → ℝ) →+ (Fin n → ℝ) × (Fin n → ℝ) :=
      { toFun := fun v => (v, 0), map_zero' := rfl, map_add' := by simp }
    let K := H.comap insertLeft
    have first {v w : Fin n → ℝ} (h : (v, w) ∈ H) : (0, v) ∈ H := by
      have h' : (v, w + v) ∈ H := by
        simpa [sub_neg_eq_add] using hinv 1 (-1) 0 1 (by decide) v w h
      simpa using H.sub_mem h' h
    have second {v w : Fin n → ℝ} (h : (v, w) ∈ H) : (w, 0) ∈ H := by
      have h' : (v + w, w) ∈ H := by
        simpa [sub_neg_eq_add] using hinv 1 0 (-1) 1 (by decide) v w h
      simpa using H.sub_mem h' h
    refine ⟨K, hclosed.preimage (continuous_id.prodMk continuous_const), ?_⟩
    ext ⟨v, w⟩
    change (v, w) ∈ H ↔ (v, 0) ∈ H ∧ (w, 0) ∈ H
    constructor
    · exact fun h => ⟨second (first h), second h⟩
    · rintro ⟨hv, hw⟩
      simpa using H.add_mem hv (first hw)
  · rintro ⟨K, _, rfl⟩ a b c d _ v w ⟨hv, hw⟩
    exact ⟨K.sub_mem (K.zsmul_mem hv d) (K.zsmul_mem hw c),
      K.sub_mem (K.zsmul_mem hw a) (K.zsmul_mem hv b)⟩
