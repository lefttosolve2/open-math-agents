import OMAStatements.S_mo_267503
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_267503.main := ⟨by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr (fun n => ?_)
    push_cast
    rw [div_pow, one_pow], fun h => by
    have ht := h.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (1/4) (by norm_num)
    have h1 := hN (max N 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h1
    have hn : (1:ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 1
    have h2 : (1/2 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) / (((max N 1 : ℕ) : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : (1/4 : ℝ) ≤ (((max N 1 : ℕ) : ℝ) / (((max N 1 : ℕ) : ℝ) + 1)) ^ 2 := by
      nlinarith
    rw [abs_of_nonneg (by positivity)] at h1
    linarith⟩
