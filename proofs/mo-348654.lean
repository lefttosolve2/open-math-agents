import OMAStatements.S_mo_348654

-- Problem: mo-348654
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  have hcont : ∀ γ : ℝ, Continuous (fun t : ℝ => OMA.S_mo_348654.axisRotation (t * γ)) := by
    intro γ
    first
      | refine continuous_matrix fun i j => ?_
      | refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation] <;> fun_prop
  have hT : ∀ θ : ℝ, Matrix.transpose (OMA.S_mo_348654.axisRotation θ) * OMA.S_mo_348654.axisRotation θ = 1 := by
    intro θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | ring1
        | linear_combination Real.sin_sq_add_cos_sq θ
        | nlinarith [Real.sin_sq_add_cos_sq θ]
  have hdet : ∀ θ : ℝ, (OMA.S_mo_348654.axisRotation θ).det = 1 := by
    intro θ
    simp [OMA.S_mo_348654.axisRotation, Matrix.det_fin_three]
    first
      | done
      | linear_combination Real.sin_sq_add_cos_sq θ
      | nlinarith [Real.sin_sq_add_cos_sq θ]
  have hcomm : ∀ a b : ℝ, OMA.S_mo_348654.axisRotation a * OMA.S_mo_348654.axisRotation b = OMA.S_mo_348654.axisRotation b * OMA.S_mo_348654.axisRotation a := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring1
  refine ⟨hcont α, hcont β, ?_, fun t => ⟨hT _, hdet _, hT _, hdet _, hcomm _ _⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_348654.axisRotation]
