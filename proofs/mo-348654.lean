import OMAStatements.S_mo_348654
import Mathlib

theorem OMA.aux_cont (c : ℝ) :
    Continuous (fun t : ℝ => OMA.S_mo_348654.axisRotation (t * c)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation] <;> fun_prop

theorem OMA.aux_zero : OMA.S_mo_348654.axisRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation]

theorem OMA.aux_orth (θ : ℝ) :
    (OMA.S_mo_348654.axisRotation θ).transpose * OMA.S_mo_348654.axisRotation θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.transpose_apply] <;>
    first | linarith | nlinarith | ring1

theorem OMA.aux_det (θ : ℝ) : (OMA.S_mo_348654.axisRotation θ).det = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  simp [OMA.S_mo_348654.axisRotation, Matrix.det_fin_three]
  nlinarith

theorem OMA.aux_comm (θ φ : ℝ) :
    OMA.S_mo_348654.axisRotation θ * OMA.S_mo_348654.axisRotation φ =
      OMA.S_mo_348654.axisRotation φ * OMA.S_mo_348654.axisRotation θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  exact ⟨OMA.aux_cont α, OMA.aux_cont β, OMA.aux_zero, fun t =>
    ⟨OMA.aux_orth _, OMA.aux_det _, OMA.aux_orth _, OMA.aux_det _, OMA.aux_comm _ _⟩⟩
