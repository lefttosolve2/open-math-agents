import OMAStatements.S_mse_1466477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1466477.main := by
  rintro n hn ⟨m, hm⟩
  have h0 : (0 : ℝ) ≤ m := by
    rw [hm]
    exact Real.sqrt_nonneg _
  have h1 : (m : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := by
    rw [hm, Real.sq_sqrt (by positivity)]
  have h1' : m ^ 2 = (n : ℤ) * ((n : ℤ) + 1) := by exact_mod_cast h1
  have h0' : 0 ≤ m := by exact_mod_cast h0
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt m n with h | h
  · nlinarith [mul_le_mul h h h0' (by positivity : (0 : ℤ) ≤ n)]
  · have h2 : (n : ℤ) + 1 ≤ m := h
    nlinarith [mul_le_mul h2 h2 (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1) h0']
