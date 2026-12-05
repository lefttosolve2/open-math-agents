import OMAStatements.S_mo_432995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  constructor
  · intro x y h hp
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]; omega
      · rw [abs_of_neg (lt_of_not_ge hy)]; omega
    · rw [abs_of_neg (lt_of_not_ge hx)]
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]; omega
      · rw [abs_of_neg (lt_of_not_ge hy)]; omega
  · norm_num
