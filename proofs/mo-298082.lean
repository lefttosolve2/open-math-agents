import OMAStatements.S_mo_298082

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c exponent
  have h0 : ∀ y : X, (c + c - 2 * c) / dist x y ^ exponent = 0 := fun y => by
    rw [show c + c - 2 * c = 0 by ring, zero_div]
  simp only [h0, MeasureTheory.integral_zero]
