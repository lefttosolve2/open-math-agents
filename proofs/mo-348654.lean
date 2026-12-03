import OMAStatements.S_mo_348654
import Mathlib

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  have hc : ∀ γ : ℝ, Continuous (fun t : ℝ => OMA.S_mo_348654.axisRotation (t * γ)) := by
    intro γ
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_348654.axisRotation] <;> fun_prop
  have ho : ∀ θ : ℝ, (OMA.S_mo_348654.axisRotation θ)ᵀ * OMA.S_mo_348654.axisRotation θ = 1 := by
    intro θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  have hd : ∀ θ : ℝ, (OMA.S_mo_348654.axisRotation θ).det = 1 := by
    intro θ
    simp [OMA.S_mo_348654.axisRotation, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hm : ∀ θ φ : ℝ, OMA.S_mo_348654.axisRotation θ * OMA.S_mo_348654.axisRotation φ =
      OMA.S_mo_348654.axisRotation φ * OMA.S_mo_348654.axisRotation θ := by
    intro θ φ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  intro α β
  refine ⟨hc α, hc β, ?_, fun t => ⟨ho _, hd _, ho _, hd _, hm _ _⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation]
