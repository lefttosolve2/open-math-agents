import OMAStatements.S_mo_261343

-- Problem: Probability of bounded roots
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_261343.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h
  have hpos : 0 < |a₁| := abs_pos.mpr h
  constructor
  · rintro ⟨x, hx, he⟩
    have h0 : a₀ = -(a₁ * x) := by linarith
    rw [h0, abs_neg, abs_mul]
    have h1 := mul_lt_mul_of_pos_right hx hpos
    linarith [mul_comm |a₁| |x|]
  · intro hlt
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact hlt
    · have h2 : a₁ * (-a₀ / a₁) = -a₀ := by
        field_simp
      linarith
