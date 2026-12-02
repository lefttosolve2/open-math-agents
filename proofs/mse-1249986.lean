import OMAStatements.S_mse_1249986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1249986.main := by
  intro n hn x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [ge_iff_le, div_pow, div_le_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_left h hn'.le]
