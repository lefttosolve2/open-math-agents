import OMAStatements.S_mse_391029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_391029.main := by
  intro R _ _
  refine ⟨?_, zero_ne_one⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with hu | hu
    · right
      have : x * x = x * 1 := by rw [← pow_two, hx, mul_one]
      exact hu.mul_left_cancel this
    · left
      have : (1 - x) * x = (1 - x) * 0 := by
        rw [mul_zero, sub_mul, one_mul, ← pow_two, hx, sub_self]
      exact hu.mul_left_cancel this
  · rintro (rfl | rfl) <;> simp
