import OMAStatements.S_mo_277827
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have hfun : (fun x : ℝ => Real.exp (-t * (x^2+c))) =
      (fun x : ℝ => Real.exp (-t*c) * Real.exp (-t*x^2)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_const_mul, integral_gaussian]
