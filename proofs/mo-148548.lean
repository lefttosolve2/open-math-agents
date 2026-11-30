import OMAStatements.S_mo_148548

open OMA.S_mo_148548

open scoped NNReal ENNReal
open FormalMultilinearSeries

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ _ _ ha
  have hb : 1 ≤ (ofScalars ℂ (lagged d scale a)).radius := by
    apply le_of_not_gt
    intro hlt
    obtain ⟨r, hr, hr₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    let s := NNReal.sqrt r
    have hr₁' : r < 1 := by exact_mod_cast hr₁
    have hs₁ : s < 1 := by simpa [s] using NNReal.sqrt_lt_sqrt.mpr hr₁'
    have hsa : (s : ℝ≥0∞) < (ofScalars ℂ a).radius :=
      (show (s : ℝ≥0∞) < 1 by exact_mod_cast hs₁).trans_le ha
    have hu : Summable (fun k => ‖a k‖ * (s : ℝ)^k) := by
      simpa only [ofScalars_norm] using (ofScalars ℂ a).summable_norm_mul_pow hsa
    let C := ∑' k, ‖a k‖ * (s : ℝ)^k
    have hC (k : ℕ) : ‖a k‖ * (s : ℝ)^k ≤ C := hu.le_tsum k (fun _ _ => by positivity)
    have hC₀ : 0 ≤ C := (by positivity : 0 ≤ ‖a 0‖ * (s : ℝ)^0).trans (hC 0)
    have hrs : (r : ℝ) = (s : ℝ)^2 := by
      exact_mod_cast (NNReal.sq_sqrt r).symm
    apply (not_le_of_gt hr)
    apply (ofScalars ℂ (lagged d scale a)).le_radius_of_bound (‖(scale : ℂ)‖^d * (C*C))
    intro k
    rw [ofScalars_norm, lagged]
    split_ifs with hk
    · have he : k = (k - d) + d := by omega
      have hsPow : (s : ℝ)^d ≤ 1 := pow_le_one₀ s.coe_nonneg (by exact_mod_cast hs₁.le)
      have hcanon :
          (r : ℝ)^k = (s : ℝ)^k * (s : ℝ)^(k - d) * (s : ℝ)^d := by
        rw [hrs, pow_two, mul_pow, mul_assoc, ← pow_add (s : ℝ) (k - d) d, ← he]
      simp only [norm_mul, norm_pow, norm_star]
      rw [hcanon]
      calc
        ‖(scale : ℂ)‖^d * ‖a k‖ * ‖a (k-d)‖ *
            ((s : ℝ)^k * (s : ℝ)^(k-d) * (s : ℝ)^d) =
          ‖(scale : ℂ)‖^d * ((‖a k‖ * (s : ℝ)^k) * (‖a (k-d)‖ * (s : ℝ)^(k-d))) * (s : ℝ)^d := by ring
        _ ≤ ‖(scale : ℂ)‖^d * (C*C) := by
          apply (mul_le_of_le_one_right (by positivity) hsPow).trans
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (hC k) (hC (k-d)) (by positivity) hC₀
    · simp
      positivity
  exact ⟨hb, FormalMultilinearSeries.analyticOnNhd.mono (Metric.eball_subset_eball hb)⟩
