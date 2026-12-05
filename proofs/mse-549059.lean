import OMAStatements.S_mse_549059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_549059.main := by
  intro m n
  simp only [Int.even_iff]
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, hm, hn]
