import OMAStatements.S_mo_396909

open Real Set MeasureTheory intervalIntegral Filter

namespace SophomoreBound

-- An upper bound from the exponential series on [-1, 1], scaled by sixteen.
private noncomputable def expUpper (q : ℝ) : ℝ :=
  ((∑ i ∈ Finset.range 9, (q / 16) ^ i / i.factorial) +
    |q / 16| ^ 9 * (10 / (362880 * 9))) ^ 16

private theorem le_expUpper {q : ℝ} (hq : |q / 16| ≤ 1) : exp q ≤ expUpper q := by
  have h := (abs_le.mp (Real.exp_bound hq (n := 9) (by decide))).2
  norm_num only [Nat.reduceAdd, Nat.factorial, Nat.cast_ofNat] at h
  have he : exp (q / 16) ≤
      (∑ i ∈ Finset.range 9, (q / 16) ^ i / i.factorial) +
        |q / 16| ^ 9 * (10 / (362880 * 9)) := by linarith
  calc
    exp q = exp (q / 16) ^ 16 := by
      rw [← exp_nat_mul]
      congr 1
      norm_num
      ring
    _ ≤ expUpper q := pow_le_pow_left₀ (exp_nonneg _) he 16

private theorem log_lower {m L : ℝ} (hm : 0 < m) (hL : |L / 16| ≤ 1)
    (h : expUpper L ≤ m) : L ≤ log m := by
  rw [← exp_le_exp, exp_log hm]
  exact (le_expUpper hL).trans h

-- The exponential tangent bound also appears in the MathOverflow discussion.
-- Here the tangent to -x log x at m uses log m rounded down to L.
private theorem tangent {x m L : ℝ} (hx : 0 < x) (hm : 0 < m) (hL : L ≤ log m) :
    -(x * log x) ≤ m - (1 + L) * x := by
  have h := one_sub_inv_le_log_of_pos (div_pos hx hm)
  rw [log_div hx.ne' hm.ne', inv_div] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  have hx' : x * (m / x) = m := by field_simp
  rw [mul_sub, mul_one, hx', mul_sub] at h'
  nlinarith only [h', mul_le_mul_of_nonneg_left hL hx.le]

private noncomputable def powerTerm (x : ℝ) := exp (-(x * log x))
private noncomputable def integrand (x : ℝ) := sin (powerTerm x)

private theorem power_continuous : Continuous powerTerm :=
  continuous_exp.comp continuous_mul_log.neg

private theorem integrand_continuous : Continuous integrand :=
  continuous_sin.comp power_continuous

private theorem power_range {x : ℝ} (hx : 0 < x) : powerTerm x ∈ Icc 0 π := by
  have hlog : (-1 : ℝ) ≤ log (3 / 8) := by
    rw [← exp_le_exp, exp_log (by norm_num : (0 : ℝ) < 3 / 8)]
    linarith [exp_neg_one_lt_d9]
  have hb : powerTerm x ≤ exp (3 / 8) := by
    apply exp_le_exp.mpr
    convert tangent hx (by norm_num : (0 : ℝ) < 3 / 8) hlog using 1; ring
  have hc : exp (3 / 8) ≤ (3 / 2 : ℝ) :=
    (le_expUpper (q := 3 / 8) (by norm_num)).trans (by
      norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact ⟨exp_nonneg _, by linarith [hb, hc, Real.pi_gt_three]⟩

-- Two derivative comparisons turn the cubic sine lower bound into a quintic upper bound.
private theorem sin_upper {u : ℝ} (hu : 0 ≤ u) :
    sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have hc (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
    have hd (t : ℝ) : HasDerivAt f (sin t - t + t ^ 3 / 6) t := by
      have ht := hasDerivAt_id t
      convert (((hasDerivAt_const t (1 : ℝ)).sub ((ht.pow 2).div_const 2)).add
        ((ht.pow 4).div_const 24)).sub (hasDerivAt_cos t) using 1
      all_goals first | rfl | (norm_num [id]; ring)
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
          rw [interior_Ici] at ht
          linarith [sin_ge_sub_cube (le_of_lt ht)])
    have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
    dsimp [f] at h
    norm_num at h
    linarith
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hd (t : ℝ) : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t := by
    have ht := hasDerivAt_id t
    convert ((ht.sub ((ht.pow 3).div_const 6)).add
      ((ht.pow 5).div_const 120)).sub (hasDerivAt_sin t) using 1
    all_goals first | rfl | (norm_num [id]; ring)
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
        rw [interior_Ici] at ht
        linarith [hc t (le_of_lt ht)])
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) hu hu
  dsimp [f] at h
  norm_num at h
  linarith

-- Integrate the quadratic Taylor majorant for the exponential tangent.
private theorem quadratic_integral (a b c : ℝ) :
    (∫ x in a..b, 1 + c * (x - (a + b) / 2) + (c * (x - (a + b) / 2)) ^ 2) =
      (b - a) * (1 + (c * ((b - a) / 2)) ^ 2 / 3) := by
  rw [integral_comp_sub_right (f := fun x => 1 + c * x + (c * x) ^ 2)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [show (∫ x in a - (a + b) / 2..b - (a + b) / 2, c * x) =
      c * ∫ x in a - (a + b) / 2..b - (a + b) / 2, x from
      intervalIntegral.integral_const_mul c (fun x : ℝ => x)]
  simp only [mul_pow, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, integral_id, integral_pow]
  norm_num
  ring

private theorem segment {a b L U B : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hL : |L / 16| ≤ 1)
    (hlog : expUpper L ≤ (a + b) / 2)
    (hw : |(1 + L) * ((b - a) / 2)| ≤ 1)
    (hexp : |(-((a + b) / 2) * L) / 16| ≤ 1)
    (hu : expUpper (-((a + b) / 2) * L) *
      (1 + ((1 + L) * ((b - a) / 2)) ^ 2 / 3) ≤ U)
    (hu' : U ≤ 3 / 2)
    (hB : U - U ^ 3 / 6 + U ^ 5 / 120 ≤ B) :
    (∫ x in a..b, integrand x) ≤ (b - a) * B := by
  let m := (a + b) / 2
  let c := -(1 + L)
  have hm : 0 < m := by dsimp [m]; linarith
  have hw' : |c| * ((b - a) / 2) ≤ 1 := by
    rw [← abs_of_pos (half_pos (sub_pos.mpr hab)), ← abs_mul]
    simpa only [c, abs_mul, abs_neg] using hw
  have hlog' : L ≤ log m := log_lower hm hL hlog
  have hi := power_continuous.intervalIntegrable (μ := volume) a b
  have hf := integrand_continuous.intervalIntegrable (μ := volume) a b
  have majorant : (∫ x in a..b, powerTerm x) ≤ (b - a) * U := by
    calc
      (∫ x in a..b, powerTerm x) ≤
          ∫ x in a..b, exp (-m * L) * (1 + c * (x - m) + (c * (x - m)) ^ 2) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le hi (by apply Continuous.intervalIntegrable; fun_prop)
        intro x hx
        have hδ : |c * (x - m)| ≤ 1 := by
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg c)).trans hw'
          · dsimp [m]; linarith [hx.1]
          · dsimp [m]; linarith [hx.2]
        have ht := tangent (ha.trans_lt hx.1) hm hlog'
        have ht' : -(x * log x) ≤ -m * L + c * (x - m) := by
          dsimp [c]
          linarith only [ht]
        have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hδ)).2
        have he' : exp (c * (x - m)) ≤ 1 + c * (x - m) + (c * (x - m)) ^ 2 := by linarith
        change exp (-(x * log x)) ≤ _
        exact (exp_le_exp.mpr ht').trans (by
          rw [exp_add]
          exact mul_le_mul_of_nonneg_left he' (exp_nonneg _))
      _ = (b - a) * (exp (-m * L) * (1 + (c * ((b - a) / 2)) ^ 2 / 3)) := by
        rw [intervalIntegral.integral_const_mul, quadratic_integral]
        ring
      _ ≤ (b - a) * U := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
        refine (mul_le_mul_of_nonneg_right (le_expUpper hexp) (by positivity)).trans ?_
        simpa only [m, c, neg_mul, neg_sq] using hu
  have hs : ∀ᵐ x ∂volume.restrict (Ioc a b), powerTerm x ∈ Icc 0 π := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact power_range (ha.trans_lt hx.1)
  have hvol : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hfin : volume (Ioc a b) ≠ ⊤ := by simp [Real.volume_Ioc]
  have hj := strictConcaveOn_sin_Icc.concaveOn.set_average_mem_hypograph
    continuous_sin.continuousOn isClosed_Icc hvol hfin hs hi.1 hf.1
  change (⨍ x in Ioc a b, powerTerm x) ∈ Icc 0 π ∧
    (⨍ x in Ioc a b, integrand x) ≤ sin (⨍ x in Ioc a b, powerTerm x) at hj
  have hd : 0 < b - a := sub_pos.mpr hab
  simp only [setAverage_eq, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
    ← intervalIntegral.integral_of_le hab.le] at hj
  have havg : (b - a)⁻¹ * (∫ x in a..b, powerTerm x) ≤ U := by
    rw [← div_eq_inv_mul, div_le_iff₀ hd]
    simpa [mul_comm] using majorant
  have hu0 := hj.1.1.trans havg
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [hj.1.1, pi_gt_three]) (by linarith [hu', pi_gt_three]) havg
  have hbound := hj.2.trans (hsin.trans ((sin_upper hu0).trans hB))
  rwa [← div_eq_inv_mul, div_le_iff₀ hd, mul_comm] at hbound

private theorem tail :
    IntegrableOn integrand (Ioi 5) ∧
      (∫ x in Ioi (5 : ℝ), integrand x) ≤ (37 : ℝ) / 100000 := by
  have hlog : (3 / 2 : ℝ) ≤ log 5 := by linarith [log_five_gt_d9]
  have hbound (x : ℝ) (hx : x ∈ Ioi 5) : ‖integrand x‖ ≤ exp (-(3 / 2) * x) := by
    have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 5).trans hx
    have hl : (3 / 2 : ℝ) ≤ log x := hlog.trans (log_le_log (by norm_num) hx.le)
    calc
      ‖integrand x‖ = |sin (powerTerm x)| := Real.norm_eq_abs _
      _ ≤ |powerTerm x| := abs_sin_le_abs
      _ = powerTerm x := abs_of_nonneg (exp_nonneg _)
      _ ≤ exp (-(3 / 2) * x) := by
        apply exp_le_exp.mpr
        linarith only [mul_le_mul_of_nonneg_left hl hx0.le]
  have he := integrableOn_exp_mul_Ioi (a := -(3 / 2 : ℝ)) (by norm_num) 5
  have hf : IntegrableOn integrand (Ioi 5) :=
    he.mono' integrand_continuous.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
  refine ⟨hf, ?_⟩
  calc
    (∫ x in Ioi (5 : ℝ), integrand x) ≤ ∫ x in Ioi (5 : ℝ), exp (-(3 / 2) * x) :=
      setIntegral_mono_on hf he measurableSet_Ioi (fun x hx => by
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound x hx))
    _ = exp (-(15 / 2 : ℝ)) * (2 / 3) := by
      rw [integral_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0)]
      norm_num
      ring
    _ ≤ _ := by
      have he' : exp (-(15 / 2 : ℝ)) ≤ 111 / 200000 :=
        (le_expUpper (q := -(15 / 2 : ℝ)) (by norm_num)).trans (by
          norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
      linarith

private theorem near_zero :
    (∫ x in (0 : ℝ)..(3 / 1000), integrand x) ≤ 3 / 1000 := by
  have hi := integrand_continuous.intervalIntegrable (μ := volume) 0 (3 / 1000)
  calc
    (∫ x in (0 : ℝ)..(3 / 1000), integrand x) ≤ ∫ _x in (0 : ℝ)..(3 / 1000), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) hi intervalIntegrable_const
        (fun x _ => sin_le_one (powerTerm x))
    _ = _ := by simp [intervalIntegral.integral_const]

private theorem add_segment {a b A B : ℝ}
    (hA : (∫ x in (0 : ℝ)..a, integrand x) ≤ A)
    (hB : (∫ x in a..b, integrand x) ≤ (b - a) * B) :
    (∫ x in (0 : ℝ)..b, integrand x) ≤ A + (b - a) * B := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integrand_continuous.intervalIntegrable (μ := volume) 0 a)
    (integrand_continuous.intervalIntegrable (μ := volume) a b)]
  exact add_le_add hA hB

-- Each row gives the right endpoint, a lower bound for the logarithm of the
-- midpoint, an upper bound for the mean of powerTerm, and a sine upper bound.
set_option maxHeartbeats 1000000 in
private theorem finite_bound :
    (∫ x in (0 : ℝ)..5, integrand x) ≤ (16173 : ℝ) / 10000 := by
  have h0 := near_zero
  have h1 := add_segment h0 (segment (b := 0.012) (L := (-4.89287)) (U := 1.03749) (B := 0.86139)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h2 := add_segment h1 (segment (b := 0.027) (L := (-3.93736)) (U := 1.07998) (B := 0.88229)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h3 := add_segment h2 (segment (b := 0.052) (L := (-3.23147)) (U := 1.13645) (B := 0.90763)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h4 := add_segment h3 (segment (b := 0.09) (L := (-2.64509)) (U := 1.20699) (B := 0.93528)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h5 := add_segment h4 (segment (b := 0.14) (L := (-2.16284)) (U := 1.28276) (B := 0.95992)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h6 := add_segment h5 (segment (b := 0.21) (L := (-1.74298)) (U := 1.35696) (B := 0.97887)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h7 := add_segment h6 (segment (b := 0.32) (L := (-1.32804)) (U := 1.42197) (B := 0.99122)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h8 := add_segment h7 (segment (b := 0.5) (L := (-0.89161)) (U := 1.44137) (B := 0.99413)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h9 := add_segment h8 (segment (b := 0.7) (L := (-0.51084)) (U := 1.35976) (B := 0.97948)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h10 := add_segment h9 (segment (b := 0.85) (L := (-0.25491)) (U := 1.21969) (B := 0.93978)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h11 := add_segment h10 (segment (b := 1) (L := (-0.07798)) (U := 1.07651) (B := 0.88064)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h12 := add_segment h11 (segment (b := 1.15) (L := 0.07231) (U := 0.92721) (B := 0.80007)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h13 := add_segment h12 (segment (b := 1.3) (L := 0.20293) (U := 0.78202) (B := 0.70475)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h14 := add_segment h13 (segment (b := 1.45) (L := 0.31844) (U := 0.64753) (B := 0.60323)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h15 := add_segment h14 (segment (b := 1.6) (L := 0.42198) (U := 0.52744) (B := 0.50333)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h16 := add_segment h15 (segment (b := 1.75) (L := 0.5158) (U := 0.42331) (B := 0.41079)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h17 := add_segment h16 (segment (b := 1.9) (L := 0.60156) (U := 0.3352) (B := 0.32896)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h18 := add_segment h17 (segment (b := 2.05) (L := 0.68055) (U := 0.26216) (B := 0.25917)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h19 := add_segment h18 (segment (b := 2.2) (L := 0.75376) (U := 0.20271) (B := 0.20133)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h20 := add_segment h19 (segment (b := 2.35) (L := 0.82197) (U := 0.15509) (B := 0.15447)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h21 := add_segment h20 (segment (b := 2.5) (L := 0.88582) (U := 0.11749) (B := 0.11722)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h22 := add_segment h21 (segment (b := 2.65) (L := 0.94583) (U := 0.08818) (B := 0.08807)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h23 := add_segment h22 (segment (b := 2.8) (L := 1.00245) (U := 0.0656) (B := 0.06556)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h24 := add_segment h23 (segment (b := 3) (L := 1.0647) (U := 0.04626) (B := 0.04625)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h25 := add_segment h24 (segment (b := 3.25) (L := 1.13942) (U := 0.0291) (B := 0.0291)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h26 := add_segment h25 (segment (b := 3.5) (L := 1.21638) (U := 0.01691) (B := 0.01691)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h27 := add_segment h26 (segment (b := 3.75) (L := 1.28784) (U := 0.00965) (B := 0.00965)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h28 := add_segment h27 (segment (b := 4) (L := 1.35453) (U := 0.00541) (B := 0.00541)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h29 := add_segment h28 (segment (b := 4.3) (L := 1.42309) (U := 0.00285) (B := 0.00285)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h30 := add_segment h29 (segment (b := 4.65) (L := 1.49849) (U := 0.00131) (B := 0.00131)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  have h31 := add_segment h30 (segment (b := 5) (L := 1.5738) (U := 0.00054) (B := 0.00054)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num)
    (by norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
    (by norm_num) (by norm_num))
  exact h31.trans (by norm_num)

end SophomoreBound

open SophomoreBound

theorem OMA.solution : type_of% @OMA.S_mo_396909.main := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := integrand) (fun x hx => by
    change sin (x ^ (-x)) = sin (exp (-(x * log x)))
    rw [Real.rpow_def_of_pos hx]
    congr 2
    ring)]
  rw [← integral_interval_add_Ioi'
    (integrand_continuous.intervalIntegrable (μ := volume) 0 5) tail.1]
  have hs : (559 / 250 : ℝ) < sqrt 5 := by
    exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [hs, tail.2, finite_bound]

