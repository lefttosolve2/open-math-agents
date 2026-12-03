import OMAStatements.S_mo_140820

namespace OMA.P_mo_140820

theorem solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hS
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1 + U.transpose * A⁻¹ * U
  let B : Matrix (Fin n) (Fin n) ℝ := A⁻¹ - A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp hA)
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (Matrix.isUnit_iff_isUnit_det S |>.mp hS)
  have hmul : (A + U * U.transpose) * B = 1 := by
    dsimp only [B]
    rw [add_mul, mul_sub, mul_sub]
    have h1 : A * (A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹) = U * S⁻¹ * U.transpose * A⁻¹ := by
      simp only [← Matrix.mul_assoc, hAA, Matrix.one_mul]
    have h2 : U * U.transpose * (A⁻¹ * U * S⁻¹ * U.transpose * A⁻¹) =
        U * ((U.transpose * A⁻¹ * U) * S⁻¹) * U.transpose * A⁻¹ := by
      simp only [Matrix.mul_assoc]
    have h3 : U * S⁻¹ * U.transpose * A⁻¹ +
        U * ((U.transpose * A⁻¹ * U) * S⁻¹) * U.transpose * A⁻¹ =
        U * (S * S⁻¹) * U.transpose * A⁻¹ := by
      dsimp only [S]
      rw [add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    rw [hAA, h1, h2]
    have h4 : U * U.transpose * A⁻¹ = U * (S * S⁻¹) * U.transpose * A⁻¹ := by
      rw [hSS, Matrix.mul_one, Matrix.mul_assoc]
    calc 1 - U * S⁻¹ * U.transpose * A⁻¹ +
          (U * U.transpose * A⁻¹ - U * (U.transpose * A⁻¹ * U * S⁻¹) * U.transpose * A⁻¹)
        = 1 + U * U.transpose * A⁻¹ -
          (U * S⁻¹ * U.transpose * A⁻¹ + U * (U.transpose * A⁻¹ * U * S⁻¹) * U.transpose * A⁻¹) := by abel
      _ = 1 + U * (S * S⁻¹) * U.transpose * A⁻¹ - U * (S * S⁻¹) * U.transpose * A⁻¹ := by
          rw [h3, ← h4]
      _ = 1 := by abel
  exact Matrix.inv_eq_right_inv hmul

end OMA.P_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main :=
  OMA.P_mo_140820.solution
