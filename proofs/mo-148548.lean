import OMAStatements.S_mo_148548
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-148548`: for any `r < 1`, setting `s = √r < 1` gives a uniform bound
`‖a n‖ * s ^ n ≤ C` from `1 ≤ radius (ofScalars ℂ a)`; splitting `r ^ k = s ^ d * s ^ k * s ^ (k - d)`
bounds `‖lagged d scale a k‖ * r ^ k ≤ scale ^ d * C ^ 2`, showing the lagged series has radius at
least `1` and is hence analytic on the open unit disk `eball 0 1`. -/

open OMA.S_mo_148548
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ hscale _ hrad
  let pa := FormalMultilinearSeries.ofScalars ℂ a
  let pl := FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)
  have hpl_rad : 1 ≤ pl.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr1 => ?_
    have hr1_nn : r < 1 := ENNReal.coe_lt_one_iff.mp hr1
    have hr1_r : (r : ℝ) < 1 := by exact_mod_cast hr1_nn
    let s : ℝ≥0 := ⟨Real.sqrt (r : ℝ), Real.sqrt_nonneg _⟩
    have hs_sq : (s : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt r.coe_nonneg
    have hs1_r : (s : ℝ) < 1 := by
      have h := Real.sqrt_lt_sqrt r.coe_nonneg hr1_r
      rwa [Real.sqrt_one] at h
    have hs1_nn : s < 1 := by exact_mod_cast hs1_r
    have hs_lt : (s : ℝ≥0∞) < pa.radius := (ENNReal.coe_lt_one_iff.mpr hs1_nn).trans_le hrad
    obtain ⟨C, hC, hbound⟩ := pa.norm_mul_pow_le_of_lt_radius hs_lt
    have ha_bound : ∀ n, ‖a n‖ * (s : ℝ) ^ n ≤ C := fun n => by
      simpa only [pa, FormalMultilinearSeries.ofScalars_norm] using hbound n
    refine pl.le_radius_of_bound (scale ^ d * C ^ 2) fun k => ?_
    dsimp only [pl]
    rw [FormalMultilinearSeries.ofScalars_norm ℂ (lagged d scale a) k]
    unfold lagged
    split_ifs with hk
    · have hnorm : ‖(scale : ℂ) ^ d * a k * star (a (k - d))‖ =
          scale ^ d * ‖a k‖ * ‖a (k - d)‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hscale.le, norm_star]
      have hpow : (r : ℝ) ^ k = (s : ℝ) ^ d * (s : ℝ) ^ k * (s : ℝ) ^ (k - d) := by
        rw [← hs_sq, sq, mul_pow]
        conv_lhs => rhs; rw [← Nat.add_sub_of_le hk.le, pow_add]
        ring
      have hsd : (s : ℝ) ^ d ≤ 1 := pow_le_one₀ s.coe_nonneg hs1_r.le
      have h2 : scale ^ d * (s : ℝ) ^ d ≤ scale ^ d := by
        calc scale ^ d * (s : ℝ) ^ d ≤ scale ^ d * 1 :=
              mul_le_mul_of_nonneg_left hsd (by positivity)
          _ = scale ^ d := mul_one _
      have h3 : 0 ≤ ‖a k‖ * (s : ℝ) ^ k := by positivity
      have h4 : 0 ≤ ‖a (k - d)‖ * (s : ℝ) ^ (k - d) := by positivity
      rw [hnorm, hpow]
      calc scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((s : ℝ) ^ d * (s : ℝ) ^ k * (s : ℝ) ^ (k - d))
          = (scale ^ d * (s : ℝ) ^ d) * (‖a k‖ * (s : ℝ) ^ k) *
              (‖a (k - d)‖ * (s : ℝ) ^ (k - d)) := by ring
        _ ≤ scale ^ d * C * C := by
            refine mul_le_mul (mul_le_mul h2 (ha_bound k) h3 (by positivity))
              (ha_bound (k - d)) h4 (by positivity)
        _ = scale ^ d * C ^ 2 := by ring
    · rw [norm_zero, zero_mul]
      positivity
  refine ⟨hpl_rad, ?_⟩
  exact pl.analyticOnNhd.mono (Metric.eball_subset_eball hpl_rad)
