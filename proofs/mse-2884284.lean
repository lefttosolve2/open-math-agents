import OMAStatements.S_mse_2884284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2884284.main := by
  intro x y z hx hy hz h
  have schur : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b → b ≤ c →
      0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by
    intro a b c ha _ _ hab hbc
    nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.2 hab)) (sub_nonneg.2 (hab.trans hbc)),
      mul_nonneg (sq_nonneg (c - b)) (by linarith : (0 : ℝ) ≤ c + b - a)]
  have hS : 0 ≤ x * (x - y) * (x - z) + y * (y - x) * (y - z) + z * (z - x) * (z - y) := by
    rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;> rcases le_total x z with h3 | h3 <;>
    first
    | nlinarith [schur x y z hx.le hy.le hz.le h1 h2]
    | nlinarith [schur x z y hx.le hz.le hy.le h3 h2]
    | nlinarith [schur y x z hy.le hx.le hz.le h1 h3]
    | nlinarith [schur y z x hy.le hz.le hx.le h2 h3]
    | nlinarith [schur z x y hz.le hx.le hy.le h3 h1]
    | nlinarith [schur z y x hz.le hy.le hx.le h2 h1]
  obtain rfl : z = 1 - x - y := by linarith
  nlinarith [hS, sq_nonneg (x - y), sq_nonneg (x + 2 * y - 1), sq_nonneg (2 * x + y - 1)]
