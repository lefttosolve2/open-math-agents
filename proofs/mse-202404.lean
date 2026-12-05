import OMAStatements.S_mse_202404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_202404.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs2 : Real.sqrt ((n : ℝ) ^ 2 + 2) ^ 2 = (n : ℝ) ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 + 2) := Real.sqrt_nonneg _
  have hsn : (n : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 2) := by
    nlinarith [hs2, hs0, hn']
  have hns : (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 2) < (n : ℝ) ^ 2 + 1 := by
    have h_sq : ((n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 2)) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 2) := by
      rw [mul_pow, hs2]
    have ht : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
    nlinarith [h_sq, ht, mul_nonneg hn'.le hs0]
  rw [abs_lt]
  constructor
  · have h1 : 1 / 2 < Real.sqrt ((n : ℝ) ^ 2 + 2) / (2 * n) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
    linarith
  · have key : Real.sqrt ((n : ℝ) ^ 2 + 2) / (2 * n) - 1 / 2 - 1 / (2 * (n : ℝ) ^ 2)
        = ((n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 2) - (n : ℝ) ^ 2 - 1) / (2 * (n : ℝ) ^ 2) := by
      first
      | (field_simp; ring)
      | field_simp
    have hneg : ((n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 + 2) - (n : ℝ) ^ 2 - 1) / (2 * (n : ℝ) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
