import OMAStatements.S_mse_2510068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2510068.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    have hx' : x - 3 ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_iff hx'] at h
    linarith
  · intro y hy h
    have hy' : y - 2 ≠ 0 := sub_ne_zero.mpr hy
    rw [div_eq_iff hy'] at h
    linarith
  · intro x hx
    have hx' : x - 3 ≠ 0 := sub_ne_zero.mpr hx
    have ht : (2 * x - 3) / (x - 3) * (x - 3) = 2 * x - 3 := div_mul_cancel₀ _ hx'
    have ht2 : (2 * x - 3) / (x - 3) - 2 ≠ 0 := by
      intro h0
      have h1 : (2 * x - 3) / (x - 3) = 2 := by linarith
      rw [div_eq_iff hx'] at h1
      linarith
    rw [div_eq_iff ht2]
    linear_combination (-1 : ℝ) * ht
  · intro y hy
    have hy' : y - 2 ≠ 0 := sub_ne_zero.mpr hy
    have ht : (3 * y - 3) / (y - 2) * (y - 2) = 3 * y - 3 := div_mul_cancel₀ _ hy'
    have ht2 : (3 * y - 3) / (y - 2) - 3 ≠ 0 := by
      intro h0
      have h1 : (3 * y - 3) / (y - 2) = 3 := by linarith
      rw [div_eq_iff hy'] at h1
      linarith
    rw [div_eq_iff ht2]
    linear_combination (-1 : ℝ) * ht
