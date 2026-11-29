import OMAStatements.S_mo_200925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ i j, (a i j / Real.sqrt n) ^ 2 = 1 / n := by
    intro i j
    rw [div_pow, ha, Real.sq_sqrt hn'.le]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hn'.ne', mul_one]
