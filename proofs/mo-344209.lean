import OMAStatements.S_mo_344209

-- Problem: mo-344209
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, fun u h => ?_⟩
  · rw [show (u^2-1)^3+(u^2-1)^2 = ((u^2-1)*u)^2 by ring]
    exact ⟨eq_or_eq_neg_of_sq_eq_sq _ _, by rintro (h | h) <;> rw [h] <;> ring⟩
  · constructor
    · intro h
      have h2 : u * ((u - 1) * (u + 1)) = 0 := by linear_combination (1/2 : ℂ) * h
      rcases mul_eq_zero.1 h2 with h0 | h3
      · left; exact h0
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · right; left; linear_combination h4
        · right; right; linear_combination h4
    · rintro (h | h | h) <;> rw [h] <;> ring
  · rcases h with h | h | h <;> rw [h] <;> norm_num
