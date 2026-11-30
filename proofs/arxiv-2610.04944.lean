import OMAStatements.S_arxiv_2610_04944

open Set MeasureTheory OMA.S_arxiv_2610_04944

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  let f : ℝ → ℝ := fun t => t ^ 2 * (t - 1) / (1 + t ^ 2)
  have hDen (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have hc : Continuous f := by
    dsimp [f]
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun t => (hDen t).ne'
  have hFirst (t : ℝ) : HasDerivAt potential (120 * f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul 120
  have hSecond (t : ℝ) : HasDerivAt (deriv potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    rw [show deriv potential = fun x => 120 * f x from funext fun x => (hFirst x).deriv]
    have hi := hasDerivAt_id t
    have hsq := hi.pow 2
    have hnum := hsq.mul (hi.sub_const 1)
    have hden := hsq.const_add 1
    exact ((hnum.div hden (hDen t).ne').const_mul 120).congr_deriv (by
      norm_num [Pi.mul_apply, Pi.pow_apply]
      field_simp [(hDen t).ne']
      ring)
  have hInit : potential 0 ≤ 10 := by
    let p : ℝ → ℝ := fun x => x ^ 2 * (1 - x)
    have hp : Continuous p := by dsimp [p]; fun_prop
    have hPoly : (∫ x in (0 : ℝ)..1, p x) = 1 / 12 := by
      let P : ℝ → ℝ := fun x => x ^ 3 / 3 - x ^ 4 / 4
      have hd (x : ℝ) : HasDerivAt P (p x) x := by
        have hi := hasDerivAt_id x
        exact (((hi.pow 3).div_const 3).sub ((hi.pow 4).div_const 4)).congr_deriv (by
          norm_num [p]
          ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hp.intervalIntegrable 0 1)]
      norm_num [P]
    have hCompare : (∫ x in (0 : ℝ)..1, -f x) ≤ ∫ x in (0 : ℝ)..1, p x := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hc.neg.intervalIntegrable 0 1) (hp.intervalIntegrable 0 1)
      intro x hx
      change -(x ^ 2 * (x - 1) / (1 + x ^ 2)) ≤ x ^ 2 * (1 - x)
      rw [← neg_div, div_le_iff₀ (hDen x)]
      have hmul := mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2)) (sq_nonneg x)
      linear_combination hmul
    change 120 * (∫ x in (1 : ℝ)..0, f x) ≤ 10
    rw [intervalIntegral.integral_symm,
      ← intervalIntegral.integral_neg]
    linarith
  refine ⟨by simp [potential], hInit, ?_, ?_, fun t => ⟨?_, hFirst t, hSecond t, ?_⟩⟩
  · rw [(hFirst 0).deriv]; norm_num [f]
  · rw [(hFirst 1).deriv]; norm_num [f]
  · unfold potential
    rcases le_total 1 t with ht | ht
    · apply mul_nonneg (by norm_num)
      exact intervalIntegral.integral_nonneg ht fun x hx =>
        div_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.1)) (hDen x).le
    · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      apply mul_nonneg (by norm_num)
      apply intervalIntegral.integral_nonneg ht
      intro x hx
      rw [← neg_div]
      apply div_nonneg _ (hDen x).le
      linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2)]
  · rw [(hSecond t).deriv]
    have hDenSq : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have h₁ : |1 - t ^ 2| ≤ (1 + t ^ 2) ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (t ^ 2), sq_nonneg t]
    have h₂ : |2 * t| ≤ (1 + t ^ 2) ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1),
        sq_nonneg (t ^ 2), sq_nonneg t]
    have hq : |(1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 2 := by
      rw [abs_div, abs_of_pos hDenSq, div_le_iff₀ hDenSq]
      linarith [abs_add_le (1 - t ^ 2) (2 * t)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    have hTriangle := abs_add_le (1 : ℝ) (-((1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2))
    rw [← sub_eq_add_neg, abs_one, abs_neg] at hTriangle
    linarith
