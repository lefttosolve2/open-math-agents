import OMAStatements.S_mo_253544
import Mathlib

open Complex MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have h := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (I * (a : ℂ)) 0
  simp_rw [← Complex.exp_add]
  convert h using 1
  · ring_nf
  · simp [mul_pow, Complex.I_sq] <;> ring_nf
