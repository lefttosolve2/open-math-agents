import OMAStatements.S_mo_397280
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n]
    have hs0 := sq_nonneg (Real.sin (Real.pi * (θ n + x n / 2)))
    have hs1 : Real.sin (Real.pi * (θ n + x n / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]
