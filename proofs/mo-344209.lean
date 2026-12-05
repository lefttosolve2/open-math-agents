import OMAStatements.S_mo_344209

-- Problem: mo-344209
-- Upstream: formal-conjectures statements/mo-344209.lean (declaration OMA.S_mo_344209.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (u^2-1)^3 + (u^2-1)^2 = ((u^2-1)u)^2, so y = +/-(u^2-1)u; A = -A iff A = 0 iff u in {0, 1, -1}; 3u^2 - 1 /= 0 there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, ?_⟩
  · rw [show (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · constructor
    · intro h
      have h2 : (u ^ 2 - 1) * u = 0 := by
        have h' : (2 : ℂ) * ((u ^ 2 - 1) * u) = 0 := by linear_combination h
        rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact h''
      have h3 : (u - 1) * (u + 1) * u = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · right; left; linear_combination h5
        · right; right; linear_combination h5
      · left; exact h4
    · rintro (rfl | rfl | rfl) <;> ring
  · rintro u (rfl | rfl | rfl) <;> norm_num
