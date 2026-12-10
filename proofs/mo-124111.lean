import OMAStatements.S_mo_124111

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hmonic hdeg
  have hlead : p.coeff n = 1 := by
    rw [← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
  have heval : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    intro x
    apply Polynomial.eval_eq_sum_range'
    omega
  fin_cases hn
  · by_contra! h
    have h1 := h 1 (by norm_num)
    have h2 := h (-1) (by norm_num)
    have e1 := heval 1
    have e2 := heval (-1)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e1 e2
    rw [hlead] at e1 e2
    norm_num at e1 e2 h1 h2
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  · by_contra! h
    have h1 := h 1 (by norm_num)
    have h2 := h 0 (by norm_num)
    have h3 := h (-1) (by norm_num)
    have e1 := heval 1
    have e2 := heval 0
    have e3 := heval (-1)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e1 e2 e3
    rw [hlead] at e1 e2 e3
    norm_num at e1 e2 e3 h1 h2 h3
    linarith [abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3]
  · by_contra! h
    have h1 := h 1 (by norm_num)
    have h2 := h (1 / 2) (by norm_num)
    have h3 := h (-1 / 2) (by norm_num)
    have h4 := h (-1) (by norm_num)
    have e1 := heval 1
    have e2 := heval (1 / 2)
    have e3 := heval (-1 / 2)
    have e4 := heval (-1)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at e1 e2 e3 e4
    rw [hlead] at e1 e2 e3 e4
    norm_num at e1 e2 e3 e4 h1 h2 h3 h4
    linarith [abs_lt.mp h1, abs_lt.mp h2, abs_lt.mp h3, abs_lt.mp h4]
