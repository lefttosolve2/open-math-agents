import OMAStatements.S_mse_428315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_428315.main := by
  intro a b c ha hb hc
  have h1 : b + c ≠ 0 := by positivity
  have h2 : a + c ≠ 0 := by positivity
  have h3 : a + b ≠ 0 := by positivity
  have hh : ∀ x s : ℝ, 0 < s → 2 * (x / s) ≤ (x ^ 2 + 1) / s := by
    intro x s hs
    have hs' : s ≠ 0 := hs.ne'
    have e : (x ^ 2 + 1) / s - 2 * (x / s) = (x - 1) ^ 2 / s := by
      first | (field_simp; ring) | field_simp
    have h : 0 ≤ (x - 1) ^ 2 / s := by positivity
    linarith
  have e : a / (b + c) + b / (a + c) + c / (a + b) - 3 / 2 = ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) / (2 * ((a + b) * (b + c) * (c + a))) := by
    field_simp
    ring
  have h : 0 ≤ ((a - b) ^ 2 * (a + b) + (b - c) ^ 2 * (b + c) + (c - a) ^ 2 * (c + a)) / (2 * ((a + b) * (b + c) * (c + a))) := by positivity
  have k1 := hh a (b + c) (by positivity)
  have k2 := hh b (a + c) (by positivity)
  have k3 := hh c (a + b) (by positivity)
  linarith
