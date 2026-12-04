import OMAStatements.S_mse_517323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_517323.main := by
  intro x y z hx hy hz h
  have key : ∀ p q r : ℝ, 0 < p → 0 < q → 0 < r → 1 / (2 * p + q + r) ≤ (2 / p + 1 / q + 1 / r) / 16 := by
    intro p q r hp hq hr
    have hp' := hp.ne'
    have hq' := hq.ne'
    have hr' := hr.ne'
    have hs : 2 * p + q + r ≠ 0 := by positivity
    have e : (2 / p + 1 / q + 1 / r) / 16 - 1 / (2 * p + q + r) = (2 * p ^ 2 * r + 2 * p ^ 2 * q + 2 * q ^ 2 * r + p * q ^ 2 + 2 * q * r ^ 2 + p * r ^ 2 - 10 * p * q * r) / (16 * p * q * r * (2 * p + q + r)) := by
      field_simp
      ring
    have hnum : 0 ≤ 2 * p ^ 2 * r + 2 * p ^ 2 * q + 2 * q ^ 2 * r + p * q ^ 2 + 2 * q * r ^ 2 + p * r ^ 2 - 10 * p * q * r := by
      nlinarith [mul_nonneg hr.le (sq_nonneg (p - q)), mul_nonneg hq.le (sq_nonneg (p - r)), mul_nonneg hp.le (sq_nonneg (q - r))]
    have hden : 0 < 16 * p * q * r * (2 * p + q + r) := by positivity
    have h0 := div_nonneg hnum hden.le
    linarith
  have k1 := key x y z hx hy hz
  have k2 : 1 / (x + 2 * y + z) ≤ (2 / y + 1 / x + 1 / z) / 16 := by
    have h0 := key y x z hy hx hz
    have e : x + 2 * y + z = 2 * y + x + z := by ring
    rw [e]
    exact h0
  have k3 : 1 / (x + y + 2 * z) ≤ (2 / z + 1 / x + 1 / y) / 16 := by
    have h0 := key z x y hz hx hy
    have e : x + y + 2 * z = 2 * z + x + y := by ring
    rw [e]
    exact h0
  have hsum : (2 / x + 1 / y + 1 / z) / 16 + (2 / y + 1 / x + 1 / z) / 16 + (2 / z + 1 / x + 1 / y) / 16 = (1 / x + 1 / y + 1 / z) / 4 := by ring
  rw [h] at hsum
  linarith
