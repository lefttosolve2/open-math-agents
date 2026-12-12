import OMAStatements.S_mse_1261787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1261787.main := by
  intro y
  constructor
  · intro hy
    have hy1 : y + 1 ≠ 0 := by
      intro h
      have h' : y = -1 := by linear_combination h
      rw [h'] at hy
      norm_num at hy
    obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = (y - 1) / (y + 1) := ⟨_, rfl⟩
    have hz : z * (y + 1) = y - 1 := by
      rw [hzdef]
      exact div_mul_cancel₀ _ hy1
    refine ⟨z, ?_, ?_⟩
    · have h3 : (z ^ 3 - z - 1) * (y + 1) ^ 3 = 0 := by
        linear_combination ((z * (y + 1)) ^ 2 + (z * (y + 1)) * (y - 1) + (y - 1) ^ 2 - (y + 1) ^ 2) * hz
          + (-1 : ℂ) * hy
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h (pow_ne_zero 3 hy1)
    · have h1z : 1 - z ≠ 0 := by
        intro h
        have h2 : (1 - z) * (y + 1) = 2 := by linear_combination (-1 : ℂ) * hz
        rw [h, zero_mul] at h2
        norm_num at h2
      rw [eq_div_iff h1z]
      apply mul_right_cancel₀ hy1
      linear_combination (-(y + 1)) * hz
  · rintro ⟨x, hx, hyx⟩
    have hx1 : 1 - x ≠ 0 := by
      intro h
      have h' : x = 1 := by linear_combination -h
      rw [h'] at hx
      norm_num at hx
    have hy' : y * (1 - x) = 1 + x := by
      rw [hyx]
      exact div_mul_cancel₀ _ hx1
    have h3 : (y ^ 3 + 7 * y ^ 2 - y + 1) * (1 - x) ^ 3 = 0 := by
      linear_combination ((y * (1 - x)) ^ 2 + (y * (1 - x)) * (1 + x) + (1 + x) ^ 2
        + 7 * (1 - x) * (y * (1 - x) + (1 + x)) - (1 - x) ^ 2) * hy' + (-8 : ℂ) * hx
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (pow_ne_zero 3 hx1)
