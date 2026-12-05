import OMAStatements.S_mo_314655
import Mathlib

/-!
Induction on the number `n` of times the functional equation is applied. For `n = 0` both the
sum and the product are empty. For the step, apply the equation at the point `x - n * α` to the
last factor `U (x - n * α)` and split off the last term of the sum and of the product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ hU n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    have e : x - (n : ℝ) * α - α = x - ((n + 1 : ℕ) : ℝ) * α := by
      push_cast
      ring
    rw [ih x, Finset.sum_range_succ, Finset.prod_range_succ, hU (x - (n : ℝ) * α), e]
    ring
