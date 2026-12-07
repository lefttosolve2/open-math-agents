import OMAStatements.S_mse_4449934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4449934.main := by
  have hb : ∀ p : ℝ × ℝ, ‖p.1 ^ 2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)‖ ≤ ‖p‖ := by
    intro p
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |p.1| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2])
    have h2 : |p.1| ≤ ‖p‖ := by
      have := norm_fst_le p
      rwa [Real.norm_eq_abs] at this
    rcases eq_or_lt_of_le (abs_nonneg p.1) with h | h
    · have h0 : p.1 = 0 := abs_eq_zero.mp h.symm
      rw [h0]
      simp
    · have hs : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := lt_of_lt_of_le h h1
      rw [div_le_iff₀ hs]
      calc p.1 ^ 2 = |p.1| * |p.1| := by rw [← sq, sq_abs]
        _ ≤ ‖p‖ * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := mul_le_mul h2 h1 (abs_nonneg _) (norm_nonneg _)
  have ht : Filter.Tendsto (fun p : ℝ × ℝ => ‖p‖) (nhds 0) (nhds 0) := by
    have := (continuous_norm (E := ℝ × ℝ)).tendsto 0
    simpa using this
  exact squeeze_zero_norm hb ht
