import OMAStatements.S_arxiv_2402_02638
import Mathlib

noncomputable def OMA.conjE {m : ℕ} (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
    Matrix (Fin m) (Fin m) ℂ ≃L[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)
  invFun X := (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X * (M : Matrix (Fin m) (Fin m) ℂ)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp
  left_inv X := by
    simp only [← mul_assoc]
    simp [mul_assoc]
  right_inv X := by
    simp only [← mul_assoc]
    simp [mul_assoc]
  continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν _ _ _ M J Z hZ
  subst hZ
  have hp : ∀ n : ℕ, ((M : Matrix (Fin m) (Fin m) ℂ) * J * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)) ^ n
      = (M : Matrix (Fin m) (Fin m) ℂ) * J ^ n * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) := by
    intro n
    exact Units.conj_pow M J n
  unfold OMA.S_arxiv_2402_02638.mittagLeffler
  change _ = OMA.conjE M _
  rw [ContinuousLinearEquiv.map_tsum]
  congr 1
  funext n
  rw [hp n, map_smul]
  rfl
