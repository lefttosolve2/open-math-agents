import OMAStatements.S_mo_344209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    rw [show (u^2-1)^3+(u^2-1)^2 = ((u^2-1)*u)^2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · intro u
    constructor
    · intro h
      have h2 : (u - 1) * (u + 1) * u = 0 := by
        linear_combination (1/2 : ℂ) * h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · right; left
          exact sub_eq_zero.mp h4
        · right; right
          exact add_eq_zero_iff_eq_neg.mp h4
      · left; exact h3
    · rintro (rfl | rfl | rfl) <;> norm_num
  · rintro u (rfl | rfl | rfl) <;> norm_num
