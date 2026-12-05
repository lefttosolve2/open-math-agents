import OMAStatements.S_mo_348654

namespace OMA.P_mo_348654

open OMA.S_mo_348654
open scoped Matrix

theorem solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  have hcont : ∀ c : ℝ, Continuous (fun t : ℝ => axisRotation (t * c)) := fun c =>
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> simp only [axisRotation, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_fin_one] <;> fun_prop
  have horth : ∀ θ : ℝ, (axisRotation θ)ᵀ * axisRotation θ = 1 := fun θ => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      try ring
    · linear_combination Real.sin_sq_add_cos_sq θ
    · linear_combination Real.sin_sq_add_cos_sq θ
  have hdet : ∀ θ : ℝ, (axisRotation θ).det = 1 := fun θ => by
    simp [axisRotation, Matrix.det_fin_three]
    linear_combination Real.sin_sq_add_cos_sq θ
  refine ⟨hcont α, hcont β, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation]
  · intro t
    refine ⟨horth (t * α), hdet (t * α), horth (t * β), hdet (t * β), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

end OMA.P_mo_348654

theorem OMA.solution : type_of% @OMA.S_mo_348654.main :=
  OMA.P_mo_348654.solution
