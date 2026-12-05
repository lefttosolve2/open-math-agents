import OMAStatements.S_mse_501106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_501106.main := by
  intro a b c h
  have hp : 0 ≤ a ^ 2 := sq_nonneg a
  have hq : 0 ≤ b ^ 2 := sq_nonneg b
  have hr : 0 ≤ c ^ 2 := sq_nonneg c
  have hprod : a ^ 2 * b ^ 2 * c ^ 2 = 1 := by
    have : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
    rw [this, h]; norm_num
  have hsum := add_nonneg (add_nonneg hp hq) hr
  have hcube : 27 ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by
    nlinarith [mul_nonneg hsum (sq_nonneg (a ^ 2 - b ^ 2)), mul_nonneg hsum (sq_nonneg (b ^ 2 - c ^ 2)),
      mul_nonneg hsum (sq_nonneg (c ^ 2 - a ^ 2)), mul_nonneg hp (sq_nonneg (b ^ 2 - c ^ 2)),
      mul_nonneg hq (sq_nonneg (c ^ 2 - a ^ 2)), mul_nonneg hr (sq_nonneg (a ^ 2 - b ^ 2))]
  have root : ∀ t : ℝ, 0 ≤ t → 27 ≤ t ^ 3 → 3 ≤ t := by
    intro t h0 h1
    nlinarith [sq_nonneg t]
  have hs : 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := root _ hsum hcube
  have hq3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have fin : ∀ u s : ℝ, u ^ 2 ≤ 3 * s → 3 ≤ s → u ≤ s := by
    intro u s h1 h2
    nlinarith [sq_nonneg (u - s), sq_nonneg (s - 3)]
  exact fin _ _ hq3 hs
