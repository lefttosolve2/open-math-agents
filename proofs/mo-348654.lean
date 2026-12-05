import OMAStatements.S_mo_348654
import Mathlib

open OMA.S_mo_348654
open scoped Matrix

private lemma rotCont (a : ℝ) : Continuous (fun t : ℝ => axisRotation (t * a)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop

private lemma rotDet (a : ℝ) : (axisRotation a).det = 1 := by
  simp [axisRotation, Matrix.det_fin_three]
  nlinarith [Real.sin_sq_add_cos_sq a]

private lemma rotComm (a b : ℝ) : axisRotation a * axisRotation b = axisRotation b * axisRotation a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma rotOrth (a : ℝ) : (axisRotation a)ᵀ * axisRotation a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      Matrix.transpose_apply] <;>
    ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq a]

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro a b
  refine ⟨rotCont a, rotCont b, ?_, fun t => ⟨rotOrth _, rotDet _, rotOrth _, rotDet _, rotComm _ _⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axisRotation, Matrix.one_apply]
