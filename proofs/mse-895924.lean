import OMAStatements.S_mse_895924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_895924.main := by
  intro a b c d ha hb hc hd h
  have h1 : c * d ≤ (1 - a) * (1 - b) := by nlinarith [sq_nonneg (1 - a - b), sq_nonneg (c - d)]
  have h2 : a * b ≤ (1 - c) * (1 - d) := by nlinarith [sq_nonneg (1 - c - d), sq_nonneg (a - b)]
  have h3 : 0 ≤ c * d := mul_nonneg hc hd
  have h4 : 0 ≤ a * b := mul_nonneg ha hb
  calc a * b * c * d = (a * b) * (c * d) := by ring
    _ ≤ ((1 - c) * (1 - d)) * ((1 - a) * (1 - b)) := mul_le_mul h2 h1 h3 (le_trans h4 h2)
    _ = (1 - a) * (1 - b) * (1 - c) * (1 - d) := by ring
