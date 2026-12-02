import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2

-- Step Erdos854.erdos_854.parts.ii.R2.H1: bridge, divide the integer bound by m.

open Filter

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2.H1 := by
  rintro ⟨m, hm, h⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [h] with k hk
  have hk' : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (m : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm']
  linarith
