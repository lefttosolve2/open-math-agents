import OMAStatements.S_mo_483445
import Mathlib

open Complex OMA.S_mo_483445

theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  have := h 2 ![3, 2] ![2, 1] ![1, 0] 1 (by intro j; fin_cases j <;> norm_num) (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  simp [Fin.prod_univ_two, Fin.sum_univ_two, localC, localD, primePower] at this
  rw [Complex.exp_eq_exp_iff_exists_int] at this
  obtain ⟨n, hn⟩ := this
  have h2 : (2 * Real.pi * I) * ((1:ℂ)/3 - n) = 0 := by linear_combination hn
  rcases mul_eq_zero.mp h2 with h3 | h3
  · simp [Real.pi_ne_zero, Complex.I_ne_zero] at h3
  · have : ((1:ℂ)/3) = (n:ℂ) := by linear_combination h3
    have h4 : ((1:ℚ)/3) = (n:ℚ) := by
      have h5 : (((1:ℚ)/3 : ℚ) : ℂ) = ((n:ℚ):ℂ) := by push_cast; exact this
      exact_mod_cast h5
    have : (3:ℚ) * n = 1 := by rw [← h4]; ring
    have : (3:ℤ) * n = 1 := by exact_mod_cast this
    omega
