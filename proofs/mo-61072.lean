import OMAStatements.S_mo_61072

namespace OMA.S_mo_61072.Proof

open Filter Topology Metric Set MeasureTheory Complex InnerProductSpace
open scoped BigOperators

private noncomputable def coeff (r k : ℕ) : ℂ :=
  (((1 / 2 : ℝ) ^ (k * (r + 1))) : ℂ)

private noncomputable def term (r k : ℕ) (z : ℂ) : ℂ :=
  coeff r k * z ^ (2 ^ k)

private noncomputable def H_fn (r : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, term r k z

private noncomputable def h_fn (r : ℕ) (θ : ℝ) : ℂ :=
  H_fn r (Complex.exp ((θ : ℂ) * Complex.I))

private lemma norm_coeff (r k : ℕ) : ‖coeff r k‖ = (1 / 2 : ℝ) ^ (k * (r + 1)) := by
  simp [coeff]

private lemma norm_term_le {r : ℕ} (z : ℂ) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖term r k z‖ ≤ (1 / 2 : ℝ) ^ k := by
  rw [term, norm_mul, norm_coeff, norm_pow]
  have h1 : ‖z‖ ^ (2 ^ k) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have h2 : (1 / 2 : ℝ) ^ (k * (r + 1)) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right k (Nat.succ_pos r))
  calc (1 / 2 : ℝ) ^ (k * (r + 1)) * ‖z‖ ^ (2 ^ k)
      ≤ (1 / 2 : ℝ) ^ (k * (r + 1)) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / 2 : ℝ) ^ (k * (r + 1)) := mul_one _
    _ ≤ (1 / 2 : ℝ) ^ k := h2

private lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma continuousOn_H (r : ℕ) : ContinuousOn (H_fn r) (Metric.closedBall (0 : ℂ) 1) := by
  refine continuousOn_tsum (fun k => (by unfold term; fun_prop : Continuous (term r k)).continuousOn)
    summable_half_pow fun k z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact norm_term_le z hz k

private lemma differentiableOn_H {r : ℕ} (hr : 1 ≤ r) :
    DifferentiableOn ℂ (H_fn r) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hderiv : HasDerivAt (H_fn r) (∑' k : ℕ, coeff r k * ((2 ^ k : ℕ) : ℂ) * z ^ (2 ^ k - 1)) z := by
    apply hasDerivAt_tsum_of_isPreconnected (g := fun k w => term r k w)
      (g' := fun k w => coeff r k * ((2 ^ k : ℕ) : ℂ) * w ^ (2 ^ k - 1))
      (u := fun k => (1 / 2 : ℝ) ^ k) (t := Metric.ball (0 : ℂ) 1) (y₀ := 0)
    · exact summable_half_pow
    · exact Metric.isOpen_ball
    · exact (convex_ball (0 : ℂ) 1).isPreconnected
    · intro k w _
      have h1 : HasDerivAt (fun w : ℂ => w ^ (2 ^ k)) (((2 ^ k : ℕ) : ℂ) * w ^ (2 ^ k - 1)) w :=
        hasDerivAt_pow (2 ^ k) w
      simpa [term, mul_assoc] using h1.const_mul (coeff r k)
    · intro k w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, norm_coeff, Complex.norm_natCast, norm_pow]
      have hpow1 : ‖w‖ ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw.le
      have hpow2 : (1 / 2 : ℝ) ^ (k * (r + 1)) * (2 ^ k : ℝ) = (1 / 2 : ℝ) ^ (k * r) := by
        rw [show k * (r + 1) = k * r + k by ring, pow_add, mul_assoc]
        simp only [one_div, inv_pow]
        rw [inv_mul_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
      have hpow3 : (1 / 2 : ℝ) ^ (k * r) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right k hr)
      calc (1 / 2 : ℝ) ^ (k * (r + 1)) * ((2 ^ k : ℕ) : ℝ) * ‖w‖ ^ (2 ^ k - 1)
          ≤ (1 / 2 : ℝ) ^ (k * (r + 1)) * (2 ^ k : ℝ) * 1 := by
            push_cast
            exact mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (k * r) := by rw [mul_one, hpow2]
        _ ≤ (1 / 2 : ℝ) ^ k := hpow3
    · exact Metric.mem_ball_self zero_lt_one
    · exact Summable.of_norm_bounded summable_half_pow
        (fun k => norm_term_le 0 (by simp) k)
    · exact hz
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma harmonicOnNhd_of_differentiableOn {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) : HarmonicOnNhd F U := by
  intro z hz
  have hAnal : AnalyticOnNhd ℂ F U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hF
  have hC2_C : ContDiffOn ℂ 2 F U := hAnal.contDiffOn hU.uniqueDiffOn
  have hC2_R : ContDiffOn ℝ 2 F U := hC2_C.restrict_scalars ℝ
  refine ⟨hC2_R.contDiffAt (hU.mem_nhds hz), ?_⟩
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hF_diff : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ F u := by
    filter_upwards [hU.mem_nhds hw] with u hu
    exact hF.differentiableAt (hU.mem_nhds hu)
  have hF'_diff : DifferentiableAt ℂ (deriv F) w :=
    (hAnal.deriv w hw).differentiableAt
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) w :=
    ((hC2_R.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_eval : ∀ v : ℂ, iteratedFDeriv ℝ 2 F w ![v, v] = deriv (deriv F) w * v * v := by
    intro v
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomp : fderiv ℝ (fun u => fderiv ℝ F u v) w v = fderiv ℝ (fderiv ℝ F) w v v := by
      have h1 : HasFDerivAt (fun u => (ContinuousLinearMap.apply ℝ ℂ v) (fderiv ℝ F u))
          ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ F) w)) w :=
        (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp w hfd_diff.hasFDerivAt
      simpa using congrArg (fun L => L v) h1.fderiv
    rw [← hcomp]
    have heq : (fun u => fderiv ℝ F u v) =ᶠ[𝓝 w] (fun u => deriv F u * v) := by
      filter_upwards [hF_diff] with u hu
      have h1 := (hu.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
      simp [h1, mul_comm]
    rw [heq.fderiv_eq]
    have hd : HasDerivAt (fun u => deriv F u * v) (deriv (deriv F) w * v) w :=
      hF'_diff.hasDerivAt.mul_const v
    have h1 := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h1]
    simp
    ring
  change iteratedFDeriv ℝ 2 F w ![1, 1] + iteratedFDeriv ℝ 2 F w ![Complex.I, Complex.I] = 0
  rw [h_eval 1, h_eval Complex.I]
  ring_nf
  simp [Complex.I_sq]

private lemma h_fn_eq_tsum (r : ℕ) (θ : ℝ) :
    h_fn r θ = ∑' k : ℕ, coeff r k * Complex.exp (((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ)) := by
  simp only [h_fn, H_fn, term]
  congr 1
  ext k
  rw [← Complex.exp_nat_mul]
  congr 2
  ring

private lemma h_fn_periodic (r : ℕ) (θ : ℝ) : h_fn r (θ + 2 * Real.pi) = h_fn r θ := by
  simp only [h_fn]
  congr 1
  rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_periodic _

private lemma iteratedDeriv_exp_mul (c : ℂ) (m : ℕ) (θ : ℝ) :
    iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) θ = c ^ m * Complex.exp (c * (θ : ℂ)) := by
  induction m generalizing θ with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
        fun t : ℝ => c ^ m * Complex.exp (c * (t : ℂ)) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (θ : ℂ)) * c) θ := by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      exact h1.cexp
    have hd2 := hd.const_mul (c ^ m)
    rw [hd2.deriv]
    ring

private lemma contDiff_h_fn (r : ℕ) : ContDiff ℝ (r : WithTop ℕ∞) (h_fn r) := by
  have heq : h_fn r = fun θ : ℝ => ∑' k : ℕ, coeff r k * Complex.exp (((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ)) :=
    funext (h_fn_eq_tsum r)
  rw [heq]
  refine contDiff_tsum (v := fun _ k => (1 / 2 : ℝ) ^ k) ?_ ?_ ?_
  · intro k
    have hlin : ContDiff ℝ (r : WithTop ℕ∞) (fun θ : ℝ => ((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact contDiff_const.mul (((Complex.contDiff_exp : ContDiff ℂ _ Complex.exp).restrict_scalars ℝ).comp hlin)
  · intro m _
    exact summable_half_pow
  · intro m k θ hm
    have hmr : m ≤ r := by exact_mod_cast hm
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul]
    rw [norm_mul, norm_mul, norm_coeff, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
    have hexp : ‖Complex.exp (((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
      have h1 : ((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ) = (((2 ^ k : ℕ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    have hpow : (1 / 2 : ℝ) ^ (k * (r + 1)) * ((2 ^ k : ℕ) : ℝ) ^ m = (1 / 2 : ℝ) ^ (k * (r + 1 - m)) := by
      have hle : k * m ≤ k * (r + 1) := Nat.mul_le_mul_left k (by omega)
      rw [show k * (r + 1) = k * (r + 1 - m) + k * m by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
      rw [pow_add, mul_assoc]
      have hcancel : (1 / 2 : ℝ) ^ (k * m) * ((2 ^ k : ℕ) : ℝ) ^ m = 1 := by
        push_cast
        rw [← pow_mul, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero (k * m) (by norm_num : (2 : ℝ) ≠ 0))]
      rw [hcancel, mul_one]
    rw [hpow]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_mul_of_pos_right k (by omega))

private lemma integral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [intervalIntegral.integral_const]
  · simp only [hn, ↓reduceIte]
    have hc : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) / ((n : ℂ) * Complex.I))
          (Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (n : ℂ) * Complex.I * (t : ℂ)) ((n : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((n : ℂ) * Complex.I)
      have h2 := h1.cexp.div_const ((n : ℂ) * Complex.I)
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun t : ℝ => Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)))).intervalIntegrable _ _)]
    have h2pi : Complex.exp ((n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [h2pi]
    simp

private lemma fourier_coeff_h_fn (r k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      h_fn r θ * Complex.exp (-((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ)) =
      coeff r k * ((2 * Real.pi : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hfun : (fun θ : ℝ => h_fn r θ * Complex.exp (-((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ))) =
      fun θ : ℝ => ∑' j : ℕ, coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) := by
    ext θ
    rw [h_fn_eq_tsum, ← tsum_mul_right]
    congr 1
    ext j
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfun]
  have htsum : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∑' j : ℕ, coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) =
      ∑' j : ℕ, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) := by
    apply MeasureTheory.integral_tsum
    · intro j
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · have hbound : ∀ j : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ))‖ₑ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ j * (2 * Real.pi)) := by
        intro j
        have hnorm : ∀ θ : ℝ, ‖coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ))‖ₑ ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
          intro θ
          rw [← ofReal_norm, norm_mul, norm_coeff]
          have hexp : ‖Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ))‖ = 1 := by
            have h1 : (((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
                (((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [h1, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, mul_one]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right j (Nat.succ_pos r)))
        calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ))‖ₑ
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
              lintegral_mono (fun θ => hnorm θ)
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ j * (2 * Real.pi)) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      have hsum_lt : (∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j * (2 * Real.pi))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_half_pow.mul_right (2 * Real.pi))]
        exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) hsum_lt)
  rw [htsum]
  have hterm : ∀ j : ℕ, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      coeff r j * Complex.exp ((((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) =
      if j = k then coeff r k * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro j
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      integral_exp_int_mul_I]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hne : (((2 ^ j : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ)) ≠ 0 := by
        intro h0
        have h1 : (2 ^ j : ℕ) = 2 ^ k := by omega
        exact hjk (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1)
      rw [if_neg hne, if_neg hjk, mul_zero]
  simp_rw [hterm]
  rw [tsum_ite_eq]

private lemma periodic_iteratedDeriv {f : ℝ → ℂ} (hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ)
    (m : ℕ) (θ : ℝ) :
    iteratedDeriv m f (θ + 2 * Real.pi) = iteratedDeriv m f θ := by
  induction m generalizing θ with
  | zero => simpa using hper θ
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hshift : (fun t : ℝ => iteratedDeriv m f (t + 2 * Real.pi)) = iteratedDeriv m f :=
      funext ih
    have h1 := congrArg (fun g => deriv g θ) hshift
    rw [deriv_comp_add_const] at h1
    exact h1

private lemma fourier_ibp {f : ℝ → ℂ} (hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ)
    {M : ℕ} (hf : ContDiff ℝ (M : WithTop ℕ∞) f) (N : ℕ) :
    ∀ m : ℕ, m ≤ M →
      (Complex.I * (N : ℂ)) ^ m *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m f θ * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ)) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm' : m ≤ M := by omega
    rw [pow_succ', mul_assoc, ih hm']
    have hcm : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := hf.of_le (by exact_mod_cast hm)
    have hderiv_u : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f θ) θ := by
      intro θ _
      rw [iteratedDeriv_succ]
      have hd : Differentiable ℝ (iteratedDeriv m f) :=
        hcm.differentiable_iteratedDeriv m (by norm_cast; omega)
      exact (hd θ).hasDerivAt
    have hderiv_v : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (-(N : ℂ) * Complex.I * (t : ℂ)))
          (-(N : ℂ) * Complex.I * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => -(N : ℂ) * Complex.I * (t : ℂ)) (-(N : ℂ) * Complex.I) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-(N : ℂ) * Complex.I)
      simpa [mul_comm] using h1.cexp
    have hu' : IntervalIntegrable (iteratedDeriv (m + 1) f) volume 0 (2 * Real.pi) :=
      (hcm.continuous_iteratedDeriv (m + 1) le_rfl).intervalIntegrable _ _
    have hv' : IntervalIntegrable
        (fun θ : ℝ => -(N : ℂ) * Complex.I * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv_u hderiv_v hu' hv'
    have h2pi : Complex.exp (-(N : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -(N : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (-(N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      simpa using Complex.exp_int_mul_two_pi_mul_I (-(N : ℤ))
    have hper_m : iteratedDeriv m f (2 * Real.pi) = iteratedDeriv m f 0 := by
      simpa using periodic_iteratedDeriv hper m 0
    have hbdry : iteratedDeriv m f (2 * Real.pi) * Complex.exp (-(N : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) -
        iteratedDeriv m f 0 * Complex.exp (-(N : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) = 0 := by
      rw [hper_m, h2pi]
      simp
    rw [hbdry, zero_sub] at hibp
    have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m f θ * (-(N : ℂ) * Complex.I * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ))) =
        (-(N : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv m f θ * Complex.exp (-(N : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext θ; ring
    rw [hmul] at hibp
    have hneg : (Complex.I * (N : ℂ)) = -(-(N : ℂ) * Complex.I) := by ring
    rw [hneg, neg_mul, hibp, neg_neg]

private lemma not_contDiff_top_h_fn (r : ℕ) : ¬ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h_fn r) := by
  intro hinf
  have hC : ContDiff ℝ (((r + 2 : ℕ) : ℕ∞) : WithTop ℕ∞) (h_fn r) :=
    hinf.of_le (by exact_mod_cast (le_top : ((r + 2 : ℕ) : ℕ∞) ≤ ⊤))
  have hcont : Continuous (iteratedDeriv (r + 2) (h_fn r)) :=
    hC.continuous_iteratedDeriv (r + 2) le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ k ≤ max M 0 := by
    intro k
    have hibp := fourier_ibp (h_fn_periodic r) hC (2 ^ k) (r + 2) le_rfl
    rw [fourier_coeff_h_fn r k] at hibp
    have hnorm_lhs : ‖(Complex.I * ((2 ^ k : ℕ) : ℂ)) ^ (r + 2) * (coeff r k * ((2 * Real.pi : ℝ) : ℂ))‖ =
        (2 : ℝ) ^ k * (2 * Real.pi) := by
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast,
        norm_coeff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← mul_assoc]
      congr 1
      push_cast
      rw [← pow_mul, show k * (r + 2) = k + k * (r + 1) by ring, pow_add, mul_assoc,
        one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero (k * (r + 1)) (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
    have hnorm_rhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv (r + 2) (h_fn r) θ * Complex.exp (-((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ))‖ ≤
        max M 0 * |2 * Real.pi - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      rw [norm_mul]
      have hexp : ‖Complex.exp (-((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := by
        have h1 : -((2 ^ k : ℕ) : ℂ) * Complex.I * (θ : ℂ) = ((-((2 ^ k : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      exact (hM θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left M 0)
    have hle : (2 : ℝ) ^ k * (2 * Real.pi) ≤ max M 0 * (2 * Real.pi) := by
      rw [← hnorm_lhs, hibp]
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hnorm_rhs
    exact le_of_mul_le_mul_right hle (by positivity)
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  have h1 : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  linarith [hbound k]

end OMA.S_mo_61072.Proof

theorem OMA.solution : type_of% @OMA.S_mo_61072.main := by
  intro r hr
  refine ⟨OMA.S_mo_61072.Proof.h_fn r, OMA.S_mo_61072.Proof.h_fn_periodic r,
    OMA.S_mo_61072.Proof.contDiff_h_fn r, ?_, ?_⟩
  · exact ⟨OMA.S_mo_61072.Proof.H_fn r,
      OMA.S_mo_61072.Proof.harmonicOnNhd_of_differentiableOn Metric.isOpen_ball
        (OMA.S_mo_61072.Proof.differentiableOn_H hr),
      OMA.S_mo_61072.Proof.continuousOn_H r,
      fun _ => rfl⟩
  · intro H _ _ hHbdry ⟨U, H_ext, hU, hsub, hCinf, heq⟩
    have hcomp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun θ : ℝ => H_ext (Complex.exp ((θ : ℂ) * Complex.I))) := by
      have hexp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by
        have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun θ : ℝ => (θ : ℂ) * Complex.I) :=
          Complex.ofRealCLM.contDiff.mul contDiff_const
        exact ((Complex.contDiff_exp : ContDiff ℂ _ Complex.exp).restrict_scalars ℝ).comp hlin
      refine hCinf.comp_contDiff hexp fun θ => hsub ?_
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hfn_eq : (fun θ : ℝ => H_ext (Complex.exp ((θ : ℂ) * Complex.I))) =
        OMA.S_mo_61072.Proof.h_fn r := by
      ext θ
      have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
      rw [heq hmem, hHbdry θ]
    rw [hfn_eq] at hcomp
    exact OMA.S_mo_61072.Proof.not_contDiff_top_h_fn r hcomp
