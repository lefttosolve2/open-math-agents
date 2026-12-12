import OMAStatements.S_mse_307845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_307845.main := by
  have hb : ∀ p : ℝ × ℝ, |p.1 * p.2 / (|p.1| + |p.2|)| ≤ |p.1| := by
    intro p
    rcases eq_or_lt_of_le (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2)) with h | h
    · rw [← h, div_zero, abs_zero]
      exact abs_nonneg _
    · rw [abs_div, abs_mul, abs_of_pos h, div_le_iff₀ h]
      nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  have h1 : Filter.Tendsto (fun p : ℝ × ℝ => |p.1|) (nhds ((0 : ℝ), (0 : ℝ))) (nhds 0) := by
    first
    | exact (continuous_abs.comp continuous_fst).tendsto' ((0 : ℝ), (0 : ℝ)) 0 (by simp)
    | simpa using (continuous_abs.comp continuous_fst).tendsto ((0 : ℝ), (0 : ℝ))
  exact squeeze_zero_norm (fun p => by rw [Real.norm_eq_abs]; exact hb p) h1
