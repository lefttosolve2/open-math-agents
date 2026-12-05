import OMAStatements.S_mse_2636016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2636016.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  rcases le_or_gt x 0 with h | h
  · have h9 : x ^ 9 ≤ 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_two_nonneg (x ^ 4)) h]
    nlinarith [pow_two_nonneg (x ^ 6), pow_two_nonneg (x ^ 2)]
  · rcases lt_or_ge x 1 with h1 | h1
    · have h5 : x ^ 5 ≤ 1 := by
        first | exact pow_le_one₀ h.le h1.le | exact pow_le_one _ h.le h1.le
      nlinarith [mul_nonneg (pow_nonneg h.le 4) (sub_nonneg.mpr h5), pow_nonneg h.le 12]
    · have h3 : 1 ≤ x ^ 3 := by
        first | exact one_le_pow₀ h1 | exact one_le_pow_of_one_le' h1 3 | exact one_le_pow_of_one_le h1 3
      nlinarith [mul_nonneg (pow_nonneg h.le 9) (sub_nonneg.mpr h3), mul_nonneg h.le (sub_nonneg.mpr h3), pow_nonneg h.le 4]
