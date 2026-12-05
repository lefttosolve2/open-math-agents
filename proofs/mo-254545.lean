import OMAStatements.S_mo_254545
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  constructor
  · intro h
    have hτ : 0 ≤ τ ^ 2 := sq_nonneg τ
    have hξ : 0 ≤ ξ ^ 2 := sq_nonneg ξ
    have hprod : a * ξ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) hξ
    have hzτ : τ ^ 2 = 0 := by nlinarith
    have hzξ : ξ ^ 2 = 0 := by nlinarith
    constructor
    · nlinarith
    · nlinarith
  · ring
