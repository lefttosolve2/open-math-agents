import OMAStatements.S_mse_2930173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2930173.main := by
  rintro ⟨P, d, hP, hA⟩
  have hiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hAP : !![2, 0; -1, 2] * P = P * Matrix.diagonal d := by
    rw [hA, mul_assoc (P * Matrix.diagonal d) P⁻¹ P, hiP, mul_one]
  have e00 : 2 * P 0 0 = P 0 0 * d 0 := by
    have h := congrFun (congrFun hAP 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e10 : -P 0 0 + 2 * P 1 0 = P 1 0 * d 0 := by
    have h := congrFun (congrFun hAP 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e01 : 2 * P 0 1 = P 0 1 * d 1 := by
    have h := congrFun (congrFun hAP 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have e11 : -P 0 1 + 2 * P 1 1 = P 1 1 * d 1 := by
    have h := congrFun (congrFun hAP 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have h00 : P 0 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linear_combination P 1 0 * e00 - P 0 0 * e10)
  have h01 : P 0 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by linear_combination P 1 1 * e01 - P 0 1 * e11)
  rw [Matrix.det_fin_two, h00, h01] at hP
  simp at hP
