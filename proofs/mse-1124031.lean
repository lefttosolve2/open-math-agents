import OMAStatements.S_mse_1124031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1124031.main := by
  intro n hn x hx0 hx1
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx0.le
  have hpos : 0 < 1 + (n : ℝ) * x := by linarith
  rw [lt_div_iff₀ hpos]
  have hb : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 : (1 - x ^ 2) ^ n < 1 := by
    first | exact pow_lt_one₀ (by nlinarith) (by nlinarith) (by omega) | exact pow_lt_one (by nlinarith) (by nlinarith) (by omega)
  have e : (1 - x) ^ n * (1 + x) ^ n = (1 - x ^ 2) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have h0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
  calc (1 - x) ^ n * (1 + n * x) ≤ (1 - x) ^ n * (1 + x) ^ n := mul_le_mul_of_nonneg_left hb h0
    _ = (1 - x ^ 2) ^ n := e
    _ < 1 := h1
