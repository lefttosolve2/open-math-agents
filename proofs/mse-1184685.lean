import OMAStatements.S_mse_1184685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1184685.main := by
  intro k x _
  have h : (fun y : ℝ => y⁻¹) = fun y : ℝ => y ^ (-1 : ℤ) := by
    funext y
    exact (zpow_neg_one y).symm
  have hp : ∀ n : ℕ, (∏ i ∈ Finset.range n, (((-1 : ℤ) : ℝ) - (i : ℝ))) = (-1) ^ n * (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [h, iter_deriv_zpow, hp, show ((-1 : ℤ) - (k : ℤ)) = -((k : ℤ) + 1) by ring]
