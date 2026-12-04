import OMAStatements.S_mo_239833
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have : ((a : ℝ)/(q : ℝ))*(x+q)+b = (((a : ℝ)/(q : ℝ))*x+b) + (a : ℤ) := by
    field_simp
    ring
  rw [this, Int.fract_add_intCast]
