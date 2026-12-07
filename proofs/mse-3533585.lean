import OMAStatements.S_mse_3533585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3533585.main := by
  intro a b p q n _ _ hn h0 h1 m hm1 hm2 x
  have hmn : (m : ℝ) < n := by
    have : m < n := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have e0 := h0 x
  have e1 := h1 x
  have key : (n : ℝ) * (x ^ 2 + (a + m * p) * x + (b + m * q)) = (n - m) * (x ^ 2 + a * x + b) + m * (x ^ 2 + (a + n * p) * x + (b + n * q)) := by ring
  have hpos : 0 < (n : ℝ) * (x ^ 2 + (a + m * p) * x + (b + m * q)) := by
    rw [key]
    exact add_pos (mul_pos (by linarith) e0) (mul_pos hm0 e1)
  by_contra hc
  push_neg at hc
  nlinarith
