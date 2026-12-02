import OMAStatements.S_mo_50671

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction

noncomputable section

namespace LaplaceRefutation

-- The quadratic change in phase gives cancellation before the fourth-order decay
-- of the modulus becomes appreciable.
private def base (x : ℝ) : ℂ := 1 + Complex.I * ((x ^ 2 : ℝ) : ℂ)

private def phase (x : ℝ) : ℂ := (base x)⁻¹

private lemma base_ne (x : ℝ) : base x ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [base, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hr
  linarith

private lemma base_sq (x : ℝ) : ‖base x‖ ^ 2 = 1 + x ^ 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [base, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma phase_norm (x : ℝ) : ‖phase x‖ ≤ 1 := by
  have hb : 1 ≤ ‖base x‖ := by
    nlinarith [base_sq x, norm_nonneg (base x), pow_nonneg (sq_nonneg x) 2]
  simpa [phase] using (inv_le_one_of_one_le₀ hb)

private lemma phase_at_zero : phase 0 = 1 := by simp [phase, base]

private lemma phase_norm_lt {x : ℝ} (hx : x ≠ 0) : ‖phase x‖ < ‖phase 0‖ := by
  have hb : 1 < ‖base x‖ := by
    by_contra! h
    have hx4 : 0 < x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]; positivity
    nlinarith [base_sq x, norm_nonneg (base x)]
  rw [phase_at_zero, norm_one]
  simpa [phase] using (inv_lt_one_of_one_lt₀ hb)

private lemma cDiff_phase : ContDiff ℝ 1 phase := by
  have hsq : ContDiff ℝ 1 (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.pow 2)
  have hb : ContDiff ℝ 1 base := contDiff_const.add (contDiff_const.mul hsq)
  exact hb.inv base_ne

private lemma cPhase : Continuous phase := cDiff_phase.continuous

private lemma phase_even (x : ℝ) : phase (-x) = phase x := by simp [phase, base]

private lemma deriv_phase (x : ℝ) :
    HasDerivAt phase (-(2 * Complex.I * (x : ℂ)) * phase x ^ 2) x := by
  have hb : HasDerivAt base (Complex.I * ((2 * x : ℝ) : ℂ)) x := by
    have hsq : HasDerivAt (fun y : ℝ => ((y ^ 2 : ℝ) : ℂ)) ((2 * x : ℝ) : ℂ) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 x).ofReal_comp
    exact (hsq.const_mul Complex.I).const_add 1
  convert hb.fun_inv (base_ne x) using 1 <;>
    first | rfl | (simp only [phase, div_eq_mul_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring)

private lemma phase_pow_deriv (m : ℕ) (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t => phase t ^ m)
      (-(2 * Complex.I * (m : ℂ) * (x : ℂ)) * phase x ^ (m + 1)) x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  convert (deriv_phase x).pow (j + 1) using 1 <;>
    first | rfl | (simp [Nat.cast_succ, pow_succ]; ring)

private lemma phase_pow_norm (n : ℕ) (x : ℝ) : ‖phase x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (phase_norm x) n

private def integralPhase (n : ℕ) : ℂ := ∫ x in (-1:ℝ)..1, phase x ^ n

private def tailKernel (m : ℕ) (x : ℝ) : ℂ := phase x ^ m / ((x ^ 2 : ℝ) : ℂ)

private lemma tail_deriv (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => phase t ^ m / (t : ℂ))
      (-(2 * Complex.I * (m : ℂ)) * phase x ^ (m + 1) - tailKernel m x) x := by
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hxC : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  convert (phase_pow_deriv m hm x).div hr hxC using 1 <;>
    first | rfl | (simp only [tailKernel, Complex.ofReal_pow]; field_simp [hxC])

private lemma tail_bound (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ‖∫ x in a..1, phase x ^ (m+1)‖ ≤ 1 / ((m : ℝ) * a) := by
  have hx : ∀ x ∈ uIcc a 1, 0 < x := by
    intro x h
    rw [uIcc_of_le ha1] at h
    exact ha.trans_le h.1
  have contE : ContinuousOn (tailKernel m) (uIcc a 1) := by
    unfold tailKernel
    exact (cPhase.pow _).continuousOn.div (by fun_prop)
      (fun x h => by exact_mod_cast (pow_pos (hx x h) 2).ne')
  have eq : -(2 * Complex.I * (m : ℂ)) * (∫ x in a..1, phase x ^ (m+1)) -
      (∫ x in a..1, tailKernel m x) =
      phase 1 ^ m / (1 : ℂ) - phase a ^ m / (a : ℂ) := by
    have hc : Continuous fun x => -(2 * Complex.I * (m : ℂ)) * phase x ^ (m+1) :=
      continuous_const.mul (cPhase.pow _)
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x h => tail_deriv m hm (hx x h).ne')
      ((hc.continuousOn.sub contE).intervalIntegrable)
    rwa [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) contE.intervalIntegrable,
      intervalIntegral.integral_const_mul] at ht

  have hnorm : ∀ x ∈ Icc a 1, ‖tailKernel m x‖ ≤ (x ^ 2)⁻¹ := by
    intro x h
    have hxpos : 0 < x := ha.trans_le h.1
    rw [tailKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg x), ← one_div]
    exact div_le_div_of_nonneg_right (phase_pow_norm m x) (sq_nonneg x)
  have cInv : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc a 1) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x h => (pow_pos (hx x h) 2).ne')
  have invInt : (∫ x in a..1, (x ^ 2)⁻¹) = a⁻¹ - 1 := by
    have h0 : (0 : ℝ) ∉ uIcc a 1 := fun h => (lt_irrefl 0) (hx 0 h)
    have h := integral_zpow (a := a) (b := 1) (n := (-2 : ℤ)) (.inr ⟨by norm_num, h0⟩)
    norm_num [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg, zpow_natCast] at h
    rw [h]
    ring
  have hint : ‖∫ x in a..1, tailKernel m x‖ ≤ a⁻¹ - 1 := by
    rw [← invInt]
    exact (intervalIntegral.norm_integral_le_integral_norm ha1).trans
      (intervalIntegral.integral_mono_on ha1 contE.norm.intervalIntegrable
        cInv.intervalIntegrable hnorm)
  have hright : ‖phase a ^ m / (a : ℂ)‖ ≤ a⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, ← one_div]
    exact div_le_div_of_nonneg_right (phase_pow_norm m a) ha.le
  have hleft : ‖phase 1 ^ m / (1 : ℂ)‖ ≤ 1 := by simpa using phase_pow_norm m 1
  have hsplit : -(2 * Complex.I * (m : ℂ)) * (∫ x in a..1, phase x ^ (m+1)) =
      (phase 1 ^ m / (1 : ℂ) - phase a ^ m / (a : ℂ)) + ∫ x in a..1, tailKernel m x := by
    linear_combination eq
  have hn' : ‖-(2 * Complex.I * (m : ℂ))‖ * ‖∫ x in a..1, phase x ^ (m+1)‖ ≤ 2 * a⁻¹ := by
    rw [← norm_mul, hsplit]
    apply (norm_add_le _ _).trans
    have hb := (norm_sub_le (phase 1 ^ m / (1 : ℂ)) (phase a ^ m / (a : ℂ))).trans
      (add_le_add hleft hright)
    exact (add_le_add hb hint).trans (by ring_nf; rfl)
  have hscalar : ‖-(2 * Complex.I * (m : ℂ))‖ = 2 * (m : ℝ) := by simp
  rw [hscalar] at hn'
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (le_div_iff₀ (mul_pos hmR ha)).mpr
  have hh := mul_le_mul_of_nonneg_right hn' (le_of_lt ha)
  have ha' : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
  calc
    ‖∫ x in a..1, phase x ^ (m+1)‖ * ((m : ℝ) * a)
        = (2 * (m : ℝ) * ‖∫ x in a..1, phase x ^ (m+1)‖) * a / 2 := by ring
    _ ≤ 1 := by linarith [show (2 * a⁻¹) * a = 2 by rw [mul_assoc, ha', mul_one], hh]

-- Split the even integral at distance k⁻² from the stationary point.
private lemma denominator_bound (k : ℕ) (hk : 1 ≤ k) :
    ‖integralPhase (k ^ 4 + 1)‖ ≤ 4 / (k : ℝ) ^ 2 := by
  let a : ℝ := 1 / (k : ℝ) ^ 2
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; apply div_le_one_of_le₀ <;> nlinarith
  let v : ℝ → ℂ := fun x => phase x ^ (k ^ 4 + 1)
  have cv : Continuous v := cPhase.pow _
  have hcenter : ‖∫ x in 0..a, v x‖ ≤ a := by
    simpa [abs_of_pos ha] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := a) (C := 1) (fun x _ => phase_pow_norm (k ^ 4 + 1) x))
  have htail : ‖∫ x in a..1, v x‖ ≤ a := by
    have hp : 0 < k ^ 4 := pow_pos (by omega) _
    have he : 1 / (((k ^ 4 : ℕ) : ℝ) * a) = a := by
      dsimp [a]
      push_cast
      field_simp
    exact (tail_bound (k ^ 4) hp ha ha1).trans_eq he
  have hz : ‖∫ x in 0..1, v x‖ ≤ 2*a := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cv.intervalIntegrable 0 a) (cv.intervalIntegrable a 1)]
    exact (norm_add_le _ _).trans (by linarith)
  have he : (∫ x in (-1:ℝ)..0, v x) = ∫ x in 0..1, v x := by
    simpa [v, phase_even] using
      (intervalIntegral.integral_comp_neg (f := v) (a := 0) (b := 1)).symm
  change ‖∫ x in (-1:ℝ)..1, v x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cv.intervalIntegrable (-1) 0) (cv.intervalIntegrable 0 1), he]
  refine (norm_add_le _ _).trans ((add_le_add hz hz).trans_eq ?_)
  dsimp [a]
  ring

private lemma phase_sq (x : ℝ) : Complex.normSq (phase x) = (1 + x ^ 4)⁻¹ := by
  rw [phase, Complex.normSq_inv, ← Complex.sq_norm, base_sq]

private def testWeight (n : ℕ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (starRingEnd ℂ) (phase x ^ n))
    (Complex.continuous_conj.comp (cPhase.pow _)) 1 (by
      intro x
      rw [Complex.norm_conj]
      exact phase_pow_norm n x)

private lemma testWeight_norm (n : ℕ) : ‖testWeight n‖ ≤ 1 := by
  unfold testWeight
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _

private lemma density_bound (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| ≤ 1 / (2 * (k : ℝ))) :
    (1/2 : ℝ) ≤ ((1 + x ^ 4)⁻¹) ^ (k ^ 4 + 1) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := x ^ 4
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hq : t ≤ (1 / (2 * (k : ℝ))) ^ 4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg x) hx 4
    rwa [← abs_pow, abs_of_nonneg ht0] at hh
  have hn : ((k ^ 4 + 1 : ℕ) : ℝ) * t ≤ 1 / 8 := by
    have hkp : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
    push_cast
    calc
      ((k : ℝ)^4 + 1) * t ≤ ((k : ℝ)^4 + 1) * (1 / (2*(k : ℝ)))^4 :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ (2*(k : ℝ)^4) * (1 / (2*(k : ℝ)))^4 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1/8 := by field_simp; ring
  have ht1 : t ≤ 1 / 8 := by
    have hm : (1:ℝ) ≤ ((k ^ 4 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    exact (by simpa using mul_le_mul_of_nonneg_right hm ht0 : t ≤ _).trans hn
  have hi : 1 - t ≤ (1 + t)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg t]
  have hp := pow_le_pow_left₀ (show 0 ≤ 1-t by linarith) hi (k ^ 4 + 1)
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -t by linarith) (k ^ 4 + 1)
  rw [← sub_eq_add_neg] at hb
  dsimp [t] at hi
  change (1/2 : ℝ) ≤ ((1+t)⁻¹) ^ (k ^ 4 + 1)
  exact (by linarith : (1/2:ℝ) ≤ 1 + ((k ^ 4 + 1 : ℕ) : ℝ) * -t).trans (hb.trans hp)

-- The conjugate test weight removes cancellation on the wider scale k⁻¹.
private lemma test_integral_bound (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ)) ≤ ‖∫ x in (-1:ℝ)..1, testWeight (k ^ 4 + 1) x * phase x ^ (k ^ 4 + 1)‖ := by
  let a := 1 / (2 * (k : ℝ))
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; apply div_le_one_of_le₀ <;> linarith
  let w : ℝ → ℝ := fun x => Complex.normSq (phase x ^ (k ^ 4 + 1))
  have cw : Continuous w := Complex.continuous_normSq.comp (cPhase.pow _)
  have ww : ∀ x, 0 ≤ w x := fun x => Complex.normSq_nonneg _
  have he (x : ℝ) : testWeight (k ^ 4 + 1) x * phase x ^ (k ^ 4 + 1) = (w x : ℂ) := by
    change (starRingEnd ℂ) (phase x ^ (k ^ 4 + 1)) * phase x ^ (k ^ 4 + 1) = _
    rw [mul_comm, Complex.mul_conj]
  simp_rw [he]
  have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm
    (cw.intervalIntegrable (μ := volume) (-1) 1)
  change (∫ x in (-1:ℝ)..1, (w x : ℂ)) = (((∫ x in (-1:ℝ)..1, w x) : ℝ) : ℂ) at hcast
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (intervalIntegral.integral_nonneg_of_forall (by norm_num) ww)]
  have hsub : (∫ x in -a..a, w x) ≤ ∫ x in (-1:ℝ)..1, w x :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) ha1
      (Eventually.of_forall ww) (cw.intervalIntegrable _ _)
  have hpoint : ∀ x ∈ Icc (-a) a, (1/2 : ℝ) ≤ w x := by
    intro x hx
    change (1/2 : ℝ) ≤ Complex.normSq (phase x ^ (k ^ 4 + 1))
    rw [map_pow, phase_sq]
    exact density_bound k hk (abs_le.mpr hx)
  have hb := intervalIntegral.integral_mono_on (show -a ≤ a by linarith)
    (continuous_const.intervalIntegrable (μ := volume) (-a) a)
    (cw.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const] at hb
  have hhalf : (a - -a) • (1/2 : ℝ) = a := by simp only [smul_eq_mul]; ring
  rw [hhalf] at hb
  exact hb.trans hsub

private def ratioMap (n : ℕ) : (ℝ →ᵇ ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => (∫ x in (-1:ℝ)..1, φ x * phase x ^ n) / integralPhase n
      map_add' := fun φ ψ => by
        simp only [BoundedContinuousFunction.add_apply, add_mul]
        have hφ : IntervalIntegrable (fun x => φ x * phase x ^ n) volume (-1) 1 :=
          (φ.continuous.mul (cPhase.pow n)).intervalIntegrable _ _
        have hψ : IntervalIntegrable (fun x => ψ x * phase x ^ n) volume (-1) 1 :=
          (ψ.continuous.mul (cPhase.pow n)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hφ hψ, add_div]
      map_smul' := fun r φ => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        rw [intervalIntegral.integral_const_mul, mul_div_assoc] }
    (2 / ‖integralPhase n‖) (fun φ => by
      change ‖(∫ x in (-1:ℝ)..1, φ x * phase x ^ n) / integralPhase n‖ ≤ _
      rw [norm_div]
      have h : ‖∫ x in (-1:ℝ)..1, φ x * phase x ^ n‖ ≤ 2 * ‖φ‖ := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -1) (b := 1) (C := ‖φ‖) (fun x _ => ?_)).trans_eq ?_
        · rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (phase_pow_norm n x) (norm_nonneg _)).trans
            (by simpa using φ.norm_coe_le_norm x)
        · norm_num
          ring
      exact (div_le_div_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring))

private lemma ratioMap_apply (n : ℕ) (φ : ℝ →ᵇ ℂ) :
    ratioMap n φ = (∫ x in (-1:ℝ)..1, φ x * phase x ^ n) / integralPhase n := rfl

private theorem noLimit
    (h : ∀ φ : ℝ →ᵇ ℂ, Tendsto (fun n => ratioMap n φ) atTop (𝓝 (φ 0))) : False := by
  let unitWeight := BoundedContinuousFunction.const ℝ (1 : ℂ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h unitWeight) (1/2) (by norm_num)
  have hnonzero (n : ℕ) (hn : N ≤ n) : integralPhase n ≠ 0 := by
    intro hz
    have ht := hN n hn
    change dist (ratioMap n unitWeight) 1 < (1 : ℝ) / 2 at ht
    have hu : ratioMap n unitWeight = integralPhase n / integralPhase n := by
      simp [unitWeight, ratioMap_apply, integralPhase]
    rw [hu, hz] at ht
    norm_num [dist_eq_norm] at ht
  obtain ⟨C, hC⟩ := banach_steinhaus (g := ratioMap) (fun φ => by
    obtain ⟨B, hB⟩ := (h φ).norm.bddAbove_range
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩)
  have hC0 : 0 ≤ C := (norm_nonneg (ratioMap 0)).trans (hC 0)
  obtain ⟨j, hj⟩ := exists_nat_gt (8 * C)
  let k := j + N + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNk : N ≤ k ^ 4 + 1 := by
    have hle : k ≤ k ^ 4 := by simpa using (pow_le_pow_right₀ hk (show 1 ≤ 4 by decide))
    dsimp [k] at hle ⊢
    omega
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j ≤ k by dsimp [k]; omega)
  let n := k ^ 4 + 1
  have hn := hnonzero n hNk
  have hop := ContinuousLinearMap.le_opNorm (ratioMap n) (testWeight n)
  have htest : ‖ratioMap n (testWeight n)‖ ≤ C := by
    refine hop.trans ((mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (testWeight_norm n) hC0
  rw [ratioMap_apply, norm_div] at htest
  have hupper := (div_le_iff₀ (norm_pos_iff.mpr hn)).mp htest
  have hsmall := mul_le_mul_of_nonneg_left (denominator_bound k hk) hC0
  have hlarge := (test_integral_bound k hk).trans (hupper.trans hsmall)
  rw [← mul_div_assoc] at hlarge
  have hcontr := (le_div_iff₀ (sq_pos_of_pos hk0)).mp hlarge
  have he : (1 / (2 * (k : ℝ))) * (k : ℝ) ^ 2 = (k : ℝ) / 2 := by
    field_simp
  rw [he] at hcontr
  linarith

end LaplaceRefutation

open LaplaceRefutation in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50671.main) := by
  intro claim
  apply noLimit
  intro φ
  have hderiv : deriv phase 0 = 0 := by
    simpa using (deriv_phase 0).deriv
  simpa only [ratioMap_apply, integralPhase, one_mul, div_one] using
    claim (-1) 1 0 (fun x => φ x) (fun _ => (1 : ℂ)) phase
      (by norm_num) (by norm_num) φ.continuous.continuousOn continuousOn_const cDiff_phase.contDiffOn
      (fun x _ hx => phase_norm_lt hx) hderiv one_ne_zero
