import OMAStatements.S_mse_1929829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1929829.main := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 < t ∧ x = t ^ 2 := ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt hx.le).symm⟩
  rw [Real.sqrt_sq ht.le]
  have ht0 : t ≠ 0 := ht.ne'
  have key : 1 / t ^ 2 - (3 - 2 * t) = (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 := by
    first | (field_simp; ring) | field_simp
  have hpos : 0 ≤ (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : (t - 1) ^ 2 * (2 * t + 1) / t ^ 2 = 0 := by linarith
    have h1 : (t - 1) ^ 2 * (2 * t + 1) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h (by positivity)
    have h2 : t - 1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact (pow_eq_zero_iff two_ne_zero).mp h
      · linarith
    have : t = 1 := by linarith
    rw [this]
    norm_num
  · intro h
    have ht1 : t = 1 := by nlinarith [sq_nonneg (t - 1)]
    rw [ht1]
    norm_num
