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
      have hz : (u-1)*(u+1)*u = 0 := by linear_combination h / 2
      rcases mul_eq_zero.mp hz with h1 | h0
      · rcases mul_eq_zero.mp h1 with hp | hm
        · right; left; linear_combination hp
        · right; right; linear_combination hm
      · exact Or.inl h0
    · rintro (rfl | rfl | rfl) <;> norm_num
  · intro u
    rintro (rfl | rfl | rfl) <;> norm_num
