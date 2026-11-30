import OMAStatements.S_mo_265224

open Set Filter Topology Polynomial
open scoped ContDiff
open OMA.S_mo_265224

noncomputable section

private def flat (p q : ℝ[X]) (t : ℝ) : ℝ :=
  (p.eval t⁻¹ * Real.sin (2 * t⁻¹) + q.eval t⁻¹ * Real.cos (2 * t⁻¹)) *
    expNegInvGlue t

private lemma flat_tendsto (p q : ℝ[X]) : Tendsto (flat p q) (𝓝 0) (𝓝 0) := by
  have hs : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ))
      (fun t : ℝ => ‖Real.sin (2 * t⁻¹)‖) :=
    isBoundedUnder_of_eventually_le (a := 1) <| Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hc : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ))
      (fun t : ℝ => ‖Real.cos (2 * t⁻¹)‖) :=
    isBoundedUnder_of_eventually_le (a := 1) <| Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hp := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).zero_mul_isBoundedUnder_le hs
  have hq := (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).zero_mul_isBoundedUnder_le hc
  simpa only [add_zero] using (hp.add hq).congr (f₂ := flat p q) fun t => by
    unfold flat
    ring

private lemma flat_derivative (p q : ℝ[X]) (t : ℝ) :
    HasDerivAt (flat p q)
      (flat (X^2 * (p - derivative p + 2 * q)) (X^2 * (q - derivative q - 2 * p)) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have he : flat (X^2 * (p - derivative p + 2 * q))
        (X^2 * (q - derivative q - 2 * p)) t = 0 := by
      simp [flat, expNegInvGlue.zero_of_nonpos ht.le]
    rw [he]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [flat, expNegInvGlue.zero_of_nonpos hx.le]
  · have hz (a b : ℝ[X]) : flat a b 0 = 0 := by simp [flat, expNegInvGlue.zero]
    rw [hz, hasDerivAt_iff_tendsto_slope]
    refine ((flat_tendsto (p * X) (q * X)).mono_left inf_le_left).congr fun t => ?_
    simp only [slope_def_field, div_eq_mul_inv, flat, eval_mul, eval_X,
      expNegInvGlue.zero, mul_zero, sub_zero]
    ring
  · have hi := hasDerivAt_inv ht.ne'
    have hs := (hi.const_mul 2).sin
    have hc := (hi.const_mul 2).cos
    have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p t
    have hq := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul q t
    have hfun : flat p q =
        (fun x => eval x⁻¹ p * expNegInvGlue x * Real.sin (2 * x⁻¹) +
          eval x⁻¹ q * expNegInvGlue x * Real.cos (2 * x⁻¹)) := by
      funext x
      unfold flat
      ring
    rw [hfun]
    refine ((hp.mul hs).add (hq.mul hc)).congr_deriv ?_
    simp [flat, ← inv_pow]
    ring

private lemma flat_smooth (p q : ℝ[X]) : ContDiff ℝ ∞ (flat p q) := by
  apply contDiff_all_iff_nat.mpr
  intro n
  induction n generalizing p q with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun t => (flat_derivative p q t).continuousAt))
  | succ n ih =>
    rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun t => (flat_derivative p q t).differentiableAt, by simp, ?_⟩
    have he : deriv (flat p q) =
        flat (X^2 * (p - derivative p + 2*q)) (X^2 * (q - derivative q - 2*p)) :=
      funext fun t => (flat_derivative p q t).deriv
    rw [he]
    exact ih _ _

private def shape (t : ℝ) : ℝ := 2 * expNegInvGlue t + flat 1 0 t

private lemma shape_smooth : ContDiff ℝ ∞ shape :=
  (contDiff_const.mul expNegInvGlue.contDiff).add (flat_smooth 1 0)

private lemma shape_zero : shape 0 = 0 := by simp [shape, flat, expNegInvGlue.zero]

private lemma shape_pos {t : ℝ} (ht : 0 < t) : 0 < shape t := by
  have hh := Real.neg_one_le_sin (2 * t⁻¹)
  have he := expNegInvGlue.pos_of_pos ht
  have h : shape t = (2 + Real.sin (2 * t⁻¹)) * expNegInvGlue t := by
    simp [shape, flat, add_mul]
  rw [h]
  exact mul_pos (by linarith) he

private lemma shape_stationary {t : ℝ}
    (hs : Real.sin (2 * t⁻¹) = 0) (hc : Real.cos (2 * t⁻¹) = 1) :
    HasDerivAt shape 0 t := by
  have hf := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) t
  have h := (hf.const_mul 2).add (flat_derivative 1 0 t)
  have he : shape = (fun x => 2 * (eval x⁻¹ (1 : ℝ[X]) * expNegInvGlue x)) + flat 1 0 := by
    funext x
    simp [shape]
  rw [he]
  refine h.congr_deriv ?_
  simp [flat, hs, hc]
  ring

private def slopeY (t : ℝ) : ℝ := 1 + shape (-t)

private lemma slopeY_smooth : ContDiff ℝ ∞ slopeY :=
  contDiff_const.add (shape_smooth.comp contDiff_id.neg)

private def curveY (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, slopeY s

private lemma curveY_deriv (t : ℝ) : HasDerivAt curveY (slopeY t) t := by
  have h := slopeY_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private lemma curveY_smooth : ContDiff ℝ ∞ curveY := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (curveY_deriv t).differentiableAt, ?_⟩
  have h : deriv curveY = slopeY := funext fun t => (curveY_deriv t).deriv
  rw [h]
  exact slopeY_smooth

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265224.main) := by
  intro h
  have hx : derivWithin (id : ℝ → ℝ) univ = fun _ => 1 := by
    funext t
    simp
  have hy : derivWithin curveY univ = slopeY := by
    funext t
    rw [derivWithin_univ]
    exact (curveY_deriv t).deriv
  have hlim := h univ ordConnected_univ id curveY contDiff_id.contDiffOn curveY_smooth.contDiffOn
    (fun t _ => by simp [hx]) 0 (mem_univ _) 1 (by norm_num) (subset_univ _)
    (by simp [speedSq, hx, hy, slopeY, shape_zero]) (by
      intro t ht
      simp only [speedSq, hx, hy, slopeY]
      have hh := shape_pos (neg_pos.mpr ht.2)
      nlinarith [sq_nonneg (shape (-t))])
  let u (n : ℕ) : ℝ := ((n + 1 : ℕ) * Real.pi)⁻¹
  have hu (n : ℕ) : 0 < u n := by
    dsimp [u]
    positivity
  have hh : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const Real.pi_pos
  have hulim : Tendsto (fun n => -u n) atTop (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [u] using (tendsto_inv_atTop_zero.comp hh).neg,
        Eventually.of_forall fun n => neg_neg_of_pos (hu n)⟩
  have hzero (n : ℕ) : curvature univ id curveY (-u n) = 0 := by
    have harg : 2 * (u n)⁻¹ = (n + 1 : ℕ) * (2 * Real.pi) := by simp [u]; ring
    have hsin : Real.sin (2 * (u n)⁻¹) = 0 := by
      rw [harg, show ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    have hcos : Real.cos (2 * (u n)⁻¹) = 1 := by rw [harg, Real.cos_nat_mul_two_pi]
    have hdy : deriv slopeY (-u n) = 0 := by
      have hs : HasDerivAt shape 0 ((fun t : ℝ => -t) (-u n)) := by
        simpa only [neg_neg] using shape_stationary hsin hcos
      have hs := hs.comp (-u n) (hasDerivAt_id (-u n)).neg
      have hY : HasDerivAt slopeY (0 * -(1 : ℝ)) (-u n) := (hs.const_add 1)
      rw [zero_mul] at hY
      exact hY.deriv
    simp [curvature, hx, hy, hdy]
  have he := (tendsto_atTop.1 (hlim.comp hulim)) (1 : ℝ)
  obtain ⟨n, hn⟩ := eventually_atTop.1 he
  have hf : (1 : ℝ) ≤ |curvature univ id curveY (-u n)| := hn n le_rfl
  rw [hzero, abs_zero] at hf
  norm_num at hf
