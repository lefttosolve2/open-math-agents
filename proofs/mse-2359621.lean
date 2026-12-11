import OMAStatements.S_mse_2359621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2359621.main := by
  refine squeeze_zero_norm (a := fun p : ℝ × ℝ => |p.1|) (fun p => ?_) ?_
  · rw [Real.norm_eq_abs]
    rcases eq_or_ne (p.1 ^ 2 + p.2 ^ 2) 0 with h | h
    · rw [h, div_zero, abs_zero]
      exact abs_nonneg _
    · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_pow]
      have e : |p.1| ^ 3 = |p.1| * p.1 ^ 2 := by
        rw [← sq_abs p.1]
        ring
      rw [e]
      nlinarith [mul_nonneg (abs_nonneg p.1) (sq_nonneg p.2)]
  · have hc : Continuous (fun p : ℝ × ℝ => |p.1|) := continuous_abs.comp continuous_fst
    simpa using hc.tendsto 0
