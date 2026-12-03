import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2
import Mathlib

-- READY step Erdos813.erdos_813.variants.erdos_hajnal.R2.H1 | PR 117525 | by LB3 (claude-code, claude-opus-5-5)

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N₀, hC, h⟩
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
    have hy0 : (0:ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have e1 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have h1 := (h n hn).1
    have h1r : (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ 3 := by exact_mod_cast h1
    have hh : (0:ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
    have h3 : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ ((C : ℝ) * (Erdos813.h n : ℝ)) ^ 3 := by
      rw [e1, mul_pow]
      calc (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ 3 := h1r
        _ ≤ (C : ℝ) ^ 3 * (Erdos813.h n : ℝ) ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (C : ℝ) ^ 3 := pow_le_pow_right₀ hCr (by norm_num)
    have h5 := (pow_le_pow_iff_left₀ hy0 (by positivity) (by norm_num)).1 h3
    rw [Real.norm_of_nonneg hy0, Real.norm_of_nonneg hh]
    exact h5
  · refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩)
    have hz0 : (0:ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have e2 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have h2 := (h n hn).2
    have h2r : (Erdos813.h n : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast h2
    have hh : (0:ℝ) ≤ (Erdos813.h n : ℝ) := Nat.cast_nonneg _
    have h3 : (Erdos813.h n : ℝ) ^ 2 ≤ ((C : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, e2]
      calc (Erdos813.h n : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := h2r
        _ ≤ (C : ℝ) ^ 2 * (n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          calc (C : ℝ) = (C : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (C : ℝ) ^ 2 := pow_le_pow_right₀ hCr (by norm_num)
    have h5 := (pow_le_pow_iff_left₀ hh (by positivity) (by norm_num)).1 h3
    rw [Real.norm_of_nonneg hz0, Real.norm_of_nonneg hh]
    exact h5
