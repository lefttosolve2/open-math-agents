import OMAStatements.S_mo_357497
import Mathlib

/-!
With `x = v (k-1)`, `y = v k`, `z = v (k+1)` and `d = (-1)^k`, the two determinant conditions
and `d * d = 1` give `z = x + m * y` with `m = d * (x 0 * z 1 - x 1 * z 0)`, so
`colMat y z = colMat x y * !![0, 1; 1, m]`; cancel the invertible `colMat x y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v h k hk1 hkn
  have h1 := h k hk1 (by omega)
  have h2 := h (k + 1) (by omega) hkn
  rw [Nat.add_sub_cancel] at h2
  set x := v (k - 1)
  set y := v k
  set z := v (k + 1)
  have hd : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hunit : IsUnit (OMA.S_mo_357497.colMat x y).det := by
    rw [h1]; exact IsUnit.of_mul_eq_one _ hd
  simp only [OMA.S_mo_357497.colMat, Matrix.det_fin_two_of] at h1 h2
  rw [pow_succ] at h2
  generalize (-1 : ℤ) ^ k = d at h1 h2 hd
  refine ⟨d * (x 0 * z 1 - x 1 * z 0), ?_⟩
  have e0 : x 0 + y 0 * (d * (x 0 * z 1 - x 1 * z 0)) = z 0 := by
    linear_combination (z 0 - x 0) * hd + d * z 0 * h1 + d * x 0 * h2
  have e1 : x 1 + y 1 * (d * (x 0 * z 1 - x 1 * z 0)) = z 1 := by
    linear_combination (z 1 - x 1) * hd + d * z 1 * h1 + d * x 1 * h2
  have key : OMA.S_mo_357497.colMat y z = OMA.S_mo_357497.colMat x y *
      !![0, 1; 1, d * (x 0 * z 1 - x 1 * z 0)] := by
    simp only [OMA.S_mo_357497.colMat, Matrix.mul_fin_two, e0, e1, mul_zero, zero_add, mul_one]
  rw [key, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]
