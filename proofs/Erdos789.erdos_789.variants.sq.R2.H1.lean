import OMAReductions.R_Erdos789_erdos_789_variants_sq_R2
import Mathlib

-- READY step Erdos789.erdos_789.variants.sq.R2.H1 | PR 115783 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R2.H1 := by
  rintro ⟨C, N, hC, h⟩
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by linarith
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ((Erdos789.subsetSumThreshold n : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * n := by
      exact_mod_cast (h n hn).1
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : (C : ℝ) * √n = √((C : ℝ) ^ 2 * n) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC0.le]
    rw [this]
    exact Real.le_sqrt_of_sq_le h1
  · refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (n : ℝ) ≤ (C : ℝ) ^ 2 * ((Erdos789.subsetSumThreshold n : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (h n hn).2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    have : (C : ℝ) * (Erdos789.subsetSumThreshold n : ℝ) = √((C : ℝ) ^ 2 * ((Erdos789.subsetSumThreshold n : ℕ) : ℝ) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC0.le, Real.sqrt_sq (by positivity)]
    rw [this]
    exact Real.sqrt_le_sqrt h1
