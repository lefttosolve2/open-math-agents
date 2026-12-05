import OMAStatements.S_mo_186445
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have hn0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro e
    have q := congrFun e 0
    norm_num at q
  have hn1 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro e
    have q := congrFun e 1
    norm_num at q
  have hn2 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
    intro e
    have q := congrFun e 2
    norm_num at q
    norm_num at *
  have h0 := h (![1, 0, 0] : Fin 3 → ℝ) hn0
  have h1 := h (![0, 1, 0] : Fin 3 → ℝ) hn1
  have h2 := h (![0, 0, 1] : Fin 3 → ℝ) hn2
  simp [Fin.sum_univ_three] at h0 h1 h2
  rw [Fin.sum_univ_three]
  linarith
