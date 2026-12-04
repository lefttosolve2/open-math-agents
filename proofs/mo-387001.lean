import OMAStatements.S_mo_387001
import Mathlib

open OMA.S_mo_387001

lemma det_swap (a b c : V) : (columns a b c).det = - (columns b a c).det := by
  simp [columns, Matrix.det_fin_three]
  ring

lemma det_repeat (a c : V) : (columns a a c).det = 0 := by
  simp [columns, Matrix.det_fin_three]

 theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  constructor
  · simp only [F]
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with p
    exact det_swap (X p) (Y p) (Z p)
  · simp only [F]
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [] with p
    exact det_repeat (X p) (Z p)
