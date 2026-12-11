import OMAStatements.S_mse_173099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_173099.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have e : (x - 2) * (4 * x - 1) * (3 * x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp e with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left
        linarith
      · right
        left
        linarith
    · right
      right
      linarith
  · rintro (rfl | rfl | rfl) <;> norm_num
