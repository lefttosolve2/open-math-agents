import OMAStatements.S_mse_556571
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_556571.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have e : 2 * x ^ 3 + 10 * x ^ 2 + 5 * x - 12 = 2 * (x + 4) * (x - (-1 + Real.sqrt 7) / 2) * (x - (-1 - Real.sqrt 7) / 2) := by
    linear_combination (x + 4) / 2 * h7
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · left
          linarith
      · right
        left
        linarith
    · right
      right
      linarith
  · rintro (rfl | rfl | rfl) <;> ring
