import OMAStatements.S_mo_212259
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  constructor
  · intro x y h
    field_simp [h]
    ring
  · have hfun : (fun t : ℝ => t + (1 - t)) = (fun _ : ℝ => (1 : ℝ)) := by
      funext t
      ring
    rw [hfun]
    simp
