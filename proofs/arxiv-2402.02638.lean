import OMAStatements.S_arxiv_2402_02638
import Mathlib

namespace OMA.PMittag

/-- Conjugation by a unit as a continuous linear equivalence. -/
noncomputable def conjCLE {m : ℕ} (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
    Matrix (Fin m) (Fin m) ℂ ≃L[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ)
  invFun X := (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) * X * (M : Matrix (Fin m) (Fin m) ℂ)
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv X := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_assoc, Units.inv_mul, mul_one]
  right_inv X := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]
    rw [mul_assoc, Units.mul_inv, mul_one]
  continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem conjCLE_apply {m : ℕ} (M : (Matrix (Fin m) (Fin m) ℂ)ˣ) (X : Matrix (Fin m) (Fin m) ℂ) :
    conjCLE M X = (M : Matrix (Fin m) (Fin m) ℂ) * X * (↑(M⁻¹) : Matrix (Fin m) (Fin m) ℂ) :=
  rfl

end OMA.PMittag

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν _ _ _ M J Z hZ
  subst hZ
  unfold OMA.S_arxiv_2402_02638.mittagLeffler
  conv_rhs => rw [← OMA.PMittag.conjCLE_apply]
  rw [ContinuousLinearEquiv.map_tsum]
  refine tsum_congr fun n => ?_
  rw [map_smul, OMA.PMittag.conjCLE_apply, Units.conj_pow]
