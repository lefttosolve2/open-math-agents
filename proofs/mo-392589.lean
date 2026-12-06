import OMAStatements.S_mo_392589

open MeasureTheory Set Real

namespace OMA.P392589

noncomputable def tt (k : ℕ) : ℝ := (ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (k.factorial : ℝ)

lemma tt_succ (k : ℕ) : tt (k + 1) = tt k * ((1 / 2 + k) / (k + 1)) := by
  unfold tt
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

lemma tt_nonneg (k : ℕ) : 0 ≤ tt k := by
  unfold tt
  have := ascPochhammer_pos k (1 / 2 : ℝ) (by norm_num)
  positivity

lemma tt_le_one (k : ℕ) : tt k ≤ 1 := by
  induction k with
  | zero => simp [tt]
  | succ k ih =>
    rw [tt_succ]
    have h1 : (1 / 2 + (k : ℝ)) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h0 : 0 ≤ (1 / 2 + (k : ℝ)) / (k + 1) := by positivity
    calc tt k * ((1 / 2 + k) / (k + 1)) ≤ 1 * 1 := mul_le_mul ih h1 h0 zero_le_one
      _ = 1 := by ring

lemma choose_eq (k : ℕ) : Ring.choose (-(1 / 2) : ℝ) k = (-1) ^ k * tt k := by
  rw [Ring.choose_neg, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  unfold tt
  simp only [Units.smul_def, Int.coe_negOnePow, zsmul_eq_mul, smul_eq_mul]
  have : (1 / 2 + (k : ℝ) - 1 - k + 1) = 1 / 2 := by ring
  rw [this, Int.natAbs_natCast]
  ring

lemma asc_five (k : ℕ) :
    (ascPochhammer ℝ k).eval (5 / 4 : ℝ) = (ascPochhammer ℝ k).eval (1 / 4 : ℝ) * (4 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

lemma integral_pow_log (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ m * log x = -1 / ((m : ℝ) + 1) ^ 2 := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hc : Continuous fun x : ℝ =>
      x ^ (m + 1) * log x / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    have e : (fun x : ℝ => x ^ (m + 1) * log x / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
        = fun x => x ^ m * (x * log x) / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
      ext x; ring
    rw [e]
    exact (((continuous_pow m).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_pow _).div_const _)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => x ^ (m + 1) * log x / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
      (x ^ m * log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := ((hasDerivAt_pow (m + 1) x).mul (hasDerivAt_log hx0)).div_const ((m : ℝ) + 1)
    have h2 := (hasDerivAt_pow (m + 1) x).div_const (((m : ℝ) + 1) ^ 2)
    have key : HasDerivAt
        (fun x : ℝ => x ^ (m + 1) * log x / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2)
        ((((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1) * log x + x ^ (m + 1) * x⁻¹) / ((m : ℝ) + 1) -
          ((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1) / ((m : ℝ) + 1) ^ 2) x := h1.sub h2
    refine key.congr_deriv ?_
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring
  have hi : IntervalIntegrable (fun x : ℝ => x ^ m * log x) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
      (continuousOn_pow m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd hi]
  norm_num
  field_simp

lemma expand (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (-1) ^ k * tt k * (x ^ (4 * k) * log x)) (log x / sqrt (1 + x ^ 4)) := by
  have hx4 : x ^ 4 < 1 := by
    have h0 : 0 ≤ x := hx.1.le
    have := pow_lt_one₀ h0 hx.2 (n := 4) (by norm_num)
    exact this
  have hn : ‖x‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    simp [abs_of_pos hx.1, hx.2]
  have hn4 : ‖x‖₊ ^ 4 < 1 := pow_lt_one₀ (by positivity) hn (by norm_num)
  have hb := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (-(1 / 2) : ℝ))).hasSum
    (y := x ^ 4) (by
      simp [enorm_eq_nnnorm]
      exact_mod_cast hn4)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at hb
  have := hb.mul_right (log x)
  have e1 : (fun k : ℕ => (-1) ^ k * tt k * (x ^ (4 * k) * log x)) =
      fun i => Ring.choose (-(1 / 2) : ℝ) i * (x ^ 4) ^ i * log x := by
    ext k
    rw [choose_eq, ← pow_mul]
    ring
  have e2 : log x / sqrt (1 + x ^ 4) = (1 + x ^ 4) ^ (-(1 / 2) : ℝ) * log x := by
    rw [sqrt_eq_rpow, rpow_neg (by positivity)]
    ring
  rw [e1, e2]
  exact this

end OMA.P392589

open OMA.P392589 in
theorem OMA.solution : type_of% @OMA.S_mo_392589.main := by
  show ∫ x in (0 : ℝ)..1, log x / sqrt (1 + x ^ 4) =
    -OMA.S_mo_392589.hyp3F2 (1 / 4) (1 / 4) (1 / 2) (5 / 4) (5 / 4) (-1)
  set F : ℕ → ℝ → ℝ := fun k x => (-1) ^ k * tt k * (x ^ (4 * k) * log x) with hF
  have hint : ∀ k : ℕ, IntegrableOn (fun x : ℝ => x ^ (4 * k) * log x) (Ioo (0 : ℝ) 1) := by
    intro k
    have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
      (continuousOn_pow (4 * k))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    exact this.mono_set Ioo_subset_Ioc_self
  have hsetint : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, x ^ (4 * k) * log x
      = -1 / (4 * (k : ℝ) + 1) ^ 2 := by
    intro k
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow_log]
    push_cast
    ring
  have hFint : ∀ k, Integrable (F k) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k => (hint k).const_mul _
  have hnorm : ∀ k : ℕ, ∫ x in Ioo (0 : ℝ) 1, ‖F k x‖ = tt k * (1 / (4 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have h : ∀ x ∈ Ioo (0 : ℝ) 1, ‖F k x‖ = -(tt k) * (x ^ (4 * k) * log x) := by
      intro x hx
      have hl : log x < 0 := log_neg hx.1 hx.2
      have hp : 0 < x ^ (4 * k) := pow_pos hx.1 _
      simp only [hF, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (tt_nonneg k), abs_of_neg (mul_neg_of_pos_of_neg hp hl)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul, hsetint]
    ring
  have hsum : Summable fun k => ∫ x in Ioo (0 : ℝ) 1, ‖F k x‖ := by
    simp_rw [hnorm]
    have hs : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
    · have := tt_nonneg k
      positivity
    · have h1 := tt_le_one k
      have h2 : 1 / (4 * (k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      calc tt k * (1 / (4 * (k : ℝ) + 1) ^ 2) ≤ 1 * (1 / ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 / ((k : ℝ) + 1) ^ 2 := one_mul _
  have key := integral_tsum_of_summable_integral_norm hFint hsum
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun x hx => (expand x hx).tsum_eq.symm), ← key]
  unfold OMA.S_mo_392589.hyp3F2
  rw [← tsum_neg]
  congr 1
  ext k
  have hA : 0 < (ascPochhammer ℝ k).eval (1 / 4 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have hF' : ∫ x in Ioo (0 : ℝ) 1, F k x = (-1) ^ k * tt k * (-1 / (4 * (k : ℝ) + 1) ^ 2) := by
    simp only [hF]
    rw [integral_const_mul, hsetint]
  rw [hF', asc_five]
  unfold tt
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp
