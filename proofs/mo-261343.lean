import OMAStatements.S_mo_261343

-- Problem: mo-261343
-- Upstream: formal-conjectures statements/mo-261343.lean (declaration OMA.S_mo_261343.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = -a0/a1 is the only root; |x| < r iff |a0| < r |a1|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hpos : 0 < |a₁| := abs_pos.mpr ha
  constructor
  · rintro ⟨x, hx, hxe⟩
    have e : a₀ = -(a₁ * x) := by linarith
    rw [e, abs_neg, abs_mul]
    have := mul_lt_mul_of_pos_left hx hpos
    linarith
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact h
    · first | (field_simp; ring) | field_simp
