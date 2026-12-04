import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.aux50804 (p q : ℝ) (hq : q = 1 + 2 * p) (hq0 : q ≠ 0) :
    ((p * (2 + p) ^ 3 / q ^ 3) ^ 2 + (p ^ 3 * (2 + p) / q) ^ 2
      + 6 * (p * (2 + p) ^ 3 / q ^ 3) * (p ^ 3 * (2 + p) / q)) ^ 2
    - 16 * (p * (2 + p) ^ 3 / q ^ 3) * (p ^ 3 * (2 + p) / q)
      * (4 * (1 + (p * (2 + p) ^ 3 / q ^ 3) * (p ^ 3 * (2 + p) / q))
        - 3 * ((p * (2 + p) ^ 3 / q ^ 3) + (p ^ 3 * (2 + p) / q))) ^ 2 = 0 := by
  rw [sub_eq_zero]
  field_simp
  subst hq
  ring

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp
  exact OMA.aux50804 p (1 + 2 * p) rfl hp
