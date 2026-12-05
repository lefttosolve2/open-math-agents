import OMAStatements.S_mo_397280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, pow_succ]
    let a := Real.pi * (θ n + x n / 2)
    have h₀ : 0 ≤ Real.sin a ^ 2 := sq_nonneg _
    have h₁ : Real.sin a ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
    change _ ≤ x n / 4 + Real.sin a ^ 2 + 1 / 100 ∧
      x n / 4 + Real.sin a ^ 2 + 1 / 100 ≤ _
    constructor <;> linarith [ih.1, ih.2]
