import OMAStatements.S_mo_148548
import Mathlib

open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a hd hs ha0 hrad
  have hr : 1 ≤ (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius := by
    refine ENNReal.le_of_forall_nnreal_lt ?_
    intro r hr1
    have hr1' : r < 1 := by exact_mod_cast hr1
    have hs1 : NNReal.sqrt r < 1 := by
      rw [← NNReal.sqrt_one]
      exact NNReal.sqrt_lt_sqrt.mpr hr1'
    have hslt : ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) <
        (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      lt_of_lt_of_le (by exact_mod_cast hs1) hrad
    obtain ⟨C, hCpos, hC⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius hslt
    simp only [FormalMultilinearSeries.ofScalars_norm] at hC
    refine FormalMultilinearSeries.le_radius_of_bound _ (scale ^ d * C * C) ?_
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hrs : (r : ℝ) = (NNReal.sqrt r : ℝ) ^ 2 := by
      exact_mod_cast (NNReal.sq_sqrt r).symm
    have hs0 : 0 ≤ (NNReal.sqrt r : ℝ) := NNReal.coe_nonneg _
    have hs1' : (NNReal.sqrt r : ℝ) ≤ 1 := by exact_mod_cast hs1.le
    have hsd : 0 < scale ^ d := pow_pos hs d
    have hpos : 0 ≤ scale ^ d * C * C := mul_nonneg (mul_nonneg hsd.le hCpos.le) hCpos.le
    have hpow : (r : ℝ) ^ n = (NNReal.sqrt r : ℝ) ^ n * (NNReal.sqrt r : ℝ) ^ n := by
      rw [hrs]
      ring
    unfold OMA.S_mo_148548.lagged
    split_ifs with hdn
    · have h1 := hC n
      have h2 := hC (n - d)
      have h3 : (NNReal.sqrt r : ℝ) ^ n ≤ (NNReal.sqrt r : ℝ) ^ (n - d) :=
        pow_le_pow_of_le_one hs0 hs1' (Nat.sub_le n d)
      have h4 : ‖a (n - d)‖ * (NNReal.sqrt r : ℝ) ^ n ≤ C :=
        le_trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) h2
      have hn : ‖(scale : ℂ) ^ d * a n * star (a (n - d))‖ =
          scale ^ d * ‖a n‖ * ‖a (n - d)‖ := by
        rw [norm_mul, norm_mul, norm_pow, norm_star, Complex.norm_real,
          Real.norm_of_nonneg hs.le]
      rw [hn, hpow]
      calc scale ^ d * ‖a n‖ * ‖a (n - d)‖ * ((NNReal.sqrt r : ℝ) ^ n * (NNReal.sqrt r : ℝ) ^ n)
          = scale ^ d * (‖a n‖ * (NNReal.sqrt r : ℝ) ^ n) *
              (‖a (n - d)‖ * (NNReal.sqrt r : ℝ) ^ n) := by ring
        _ ≤ scale ^ d * C * C :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hsd.le) h4
              (mul_nonneg (norm_nonneg _) (pow_nonneg hs0 _)) (mul_nonneg hsd.le hCpos.le)
    · simpa using hpos
  refine ⟨hr, ?_⟩
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).radius :=
    lt_of_lt_of_le zero_lt_one hr
  have h := ((FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)).hasFPowerSeriesOnBall
    hpos).mono zero_lt_one hr
  exact h.analyticOnNhd
