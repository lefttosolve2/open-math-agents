import OMAStatements.S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  constructor
  · rintro ⟨x, hx, he⟩
    have h : a₀ = -(a₁ * x) := by linarith
    rw [h, abs_neg, abs_mul, mul_comm |a₁|]
    exact mul_lt_mul_of_pos_right hx (abs_pos.mpr ha)
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ (abs_pos.mpr ha)]
      exact h
    · field_simp [ha] <;> ring
