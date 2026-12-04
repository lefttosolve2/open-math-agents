import OMAStatements.S_mo_348654
import Mathlib

open scoped Matrix
open OMA.S_mo_348654 in
theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  have cont : ∀ a : ℝ, Continuous (fun t : ℝ => axisRotation (t * a)) := by
    intro a
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop
  have orth : ∀ θ : ℝ, (axisRotation θ)ᵀ * axisRotation θ = 1 := by
    intro θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq θ]
  have det1 : ∀ θ : ℝ, (axisRotation θ).det = 1 := by
    intro θ
    simp [axisRotation, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have comm : ∀ a b : ℝ, axisRotation a * axisRotation b = axisRotation b * axisRotation a := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  intro α β
  refine ⟨cont α, cont β, ?_, fun t => ⟨orth _, det1 _, orth _, det1 _, comm _ _⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisRotation]
