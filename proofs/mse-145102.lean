import OMAStatements.S_mse_145102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_145102.main := by
  intro z
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    have h1 : z ^ 4 + z * starRingEnd ℂ z = 0 := by linear_combination z * h
    rw [Complex.mul_conj'] at h1
    have h2 : z ^ 4 = -((‖z‖ : ℂ) ^ 2) := by linear_combination h1
    have h3 : ‖z‖ ^ 4 = ‖z‖ ^ 2 := by
      have := congrArg norm h2
      rwa [norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg z)] at this
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h4 : ‖z‖ ^ 2 = 1 := by
      have hm : ‖z‖ ^ 2 * (‖z‖ ^ 2 - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd h (by positivity)
      · linarith
    have h5 : (‖z‖ : ℂ) ^ 2 = 1 := by exact_mod_cast h4
    rw [h2, h5]
  · rintro (rfl | h)
    · simp
    have h5 : ‖z‖ ^ 4 = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
    have hn : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp h5
    have hzc : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj', hn]
      simp
    have hz : z ≠ 0 := by
      rintro rfl
      norm_num at h
    apply mul_left_cancel₀ hz
    linear_combination h + hzc
