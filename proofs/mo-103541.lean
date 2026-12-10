import OMAStatements.S_mo_103541

-- Problem: Recovering full regularity by energy method in the heat equation
-- Upstream: formal-conjectures statements/mo-103541.lean:0 (declaration OMA.S_mo_103541.main)
-- Credit: @bosebaer123 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO103541Proof

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

open OMA.S_mo_103541

/-! ### Part 1: Fourier modes and test functions on the circle -/

private noncomputable def mode (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))

private lemma norm_mode (k : ℤ) (x : ℝ) : ‖mode k x‖ = 1 := by
  unfold mode
  have h : -(Complex.I * (k : ℂ) * (x : ℂ)) = ((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma mode_periodic (k : ℤ) : Function.Periodic (mode k) period := by
  intro x
  unfold mode period
  have h : -(Complex.I * (k : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ)) =
      -(Complex.I * (k : ℂ) * (x : ℂ)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma mode_hasDerivAt (k : ℤ) (x : ℝ) :
    HasDerivAt (mode k) (-(Complex.I * (k : ℂ)) * mode k x) x := by
  unfold mode
  have hlin : HasDerivAt (fun y : ℝ => -(Complex.I * (k : ℂ) * (y : ℂ)))
      (-(Complex.I * (k : ℂ))) x := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (-(Complex.I * (k : ℂ)))
  simpa [mul_comm] using hlin.cexp

private lemma deriv_mode (k : ℤ) :
    deriv (mode k) = fun x => -(Complex.I * (k : ℂ)) * mode k x := by
  ext x
  exact (mode_hasDerivAt k x).deriv

private lemma deriv_deriv_mode (k : ℤ) :
    deriv (deriv (mode k)) = fun x => -((k : ℂ) ^ 2) * mode k x := by
  ext x
  rw [deriv_mode]
  have hd : HasDerivAt (fun y : ℝ => -(Complex.I * (k : ℂ)) * mode k y)
      (-(Complex.I * (k : ℂ)) * (-(Complex.I * (k : ℂ)) * mode k x)) x :=
    (mode_hasDerivAt k x).const_mul _
  rw [hd.deriv]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc -(Complex.I * (k : ℂ)) * (-(Complex.I * (k : ℂ)) * mode k x)
      = Complex.I ^ 2 * (k : ℂ) ^ 2 * mode k x := by ring
    _ = -((k : ℂ) ^ 2) * mode k x := by rw [hI2]; ring

private lemma mode_contDiff (k : ℤ) : ContDiff ℝ ∞ (mode k) := by
  unfold mode
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp (((contDiff_const.mul h1).neg))

private lemma fourier_neg_eq_mode (k : ℤ) (x : ℝ) :
    @fourier period (-k) (x : AddCircle period) = mode k x := by
  rw [fourier_coe_apply]
  unfold mode period
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma pairing_angular_mode (v : CircleL1) (k : ℤ) :
    pairing (angular v) (mode k) = coeff v k := by
  unfold coeff pairing angular
  rw [fourierCoeff_eq_intervalIntegral v k 0, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [fourier_neg_eq_mode, smul_eq_mul]

private lemma pairing_angular_deriv_deriv_mode (v : CircleL1) (k : ℤ) :
    pairing (angular v) (deriv (deriv (mode k))) = -((k : ℂ) ^ 2) * coeff v k := by
  rw [← pairing_angular_mode v k, deriv_deriv_mode]
  unfold pairing
  have h : (∫ x in (0 : ℝ)..period, -((k : ℂ) ^ 2) * mode k x * angular v x) =
      -((k : ℂ) ^ 2) * ∫ x in (0 : ℝ)..period, mode k x * angular v x := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  rw [h, Complex.real_smul, Complex.real_smul]
  ring

/-! ### Part 2: Smooth periodic initial data decay via 3x integration by parts -/

private lemma periodic_deriv {h : ℝ → ℂ} {P : ℝ} (hp : Function.Periodic h P) :
    Function.Periodic (deriv h) P := by
  intro x
  have hcomp : (fun y : ℝ => h (y + P)) = h := funext hp
  have hd : deriv (fun y : ℝ => h (y + P)) x = deriv h (x + P) := by
    simpa [one_mul] using deriv_comp_add_const h P x
  rw [← hd, hcomp]

private lemma pairing_mode_ibp {h : ℝ → ℂ} (hp : Function.Periodic h period)
    (hs : ContDiff ℝ ∞ h) {k : ℤ} (hk : k ≠ 0) :
    pairing h (mode k) = (1 / (Complex.I * (k : ℂ))) * pairing (deriv h) (mode k) := by
  unfold pairing
  have hIk : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  set c : ℂ := -(Complex.I * (k : ℂ))
  have hc : c ≠ 0 := neg_ne_zero.mpr hIk
  set v : ℝ → ℂ := fun x => c⁻¹ * mode k x
  have hv_deriv : ∀ x, HasDerivAt v (mode k x) x := fun x => by
    have hd := (mode_hasDerivAt k x).const_mul c⁻¹
    change HasDerivAt v (c⁻¹ * (c * mode k x)) x at hd
    rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hd
  have hh_deriv : ∀ x, HasDerivAt h (deriv h x) x := fun x =>
    (hs.differentiable (by simp) x).hasDerivAt
  have hh_cont : Continuous h := hs.continuous
  have hdh_cont : Continuous (deriv h) := hs.continuous_deriv (by simp)
  have hv_cont : Continuous v := continuous_const.mul (mode_contDiff k).continuous
  have hm_cont : Continuous (mode k) := (mode_contDiff k).continuous
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := h) (v := v) (u' := deriv h) (v' := mode k) (a := 0) (b := period)
    hh_cont.continuousOn hv_cont.continuousOn
    (fun x _ => hh_deriv x) (fun x _ => hv_deriv x)
    (hdh_cont.intervalIntegrable 0 period) (hm_cont.intervalIntegrable 0 period)
  have hbd : h period * v period - h 0 * v 0 = 0 := by
    have hp1 : h period = h 0 := by simpa using hp 0
    have hp2 : mode k period = mode k 0 := by simpa using mode_periodic k 0
    simp [v, hp1, hp2]
  rw [hbd, zero_sub] at hibp
  have hcomm1 : (∫ x in (0 : ℝ)..period, mode k x * h x) =
      ∫ x in (0 : ℝ)..period, h x * mode k x :=
    intervalIntegral.integral_congr fun x _ => mul_comm _ _
  have hcomm2 : (∫ x in (0 : ℝ)..period, deriv h x * v x) =
      c⁻¹ * ∫ x in (0 : ℝ)..period, mode k x * deriv h x := by
    have h1 : (∫ x in (0 : ℝ)..period, deriv h x * v x) =
        ∫ x in (0 : ℝ)..period, c⁻¹ * (mode k x * deriv h x) :=
      intervalIntegral.integral_congr fun x _ => by dsimp [v]; ring
    rw [h1, intervalIntegral.integral_const_mul]
  rw [hcomm1, hibp, hcomm2]
  have hneg : -(c⁻¹) = 1 / (Complex.I * (k : ℂ)) := by
    dsimp [c]; field_simp [hIk]
  rw [← neg_mul, hneg, Complex.real_smul, Complex.real_smul]
  ring

private lemma pairing_g_decay {g : ℝ → ℂ} (hp : Function.Periodic g period)
    (hs : ContDiff ℝ ∞ g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℤ, k ≠ 0 → ‖pairing g (mode k)‖ ≤ B / |(k : ℝ)| ^ 3 := by
  have hs1 : ContDiff ℝ ∞ (deriv g) :=
    contDiffOn_univ.mp (hs.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hs2 : ContDiff ℝ ∞ (deriv (deriv g)) :=
    contDiffOn_univ.mp (hs1.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hs3 : Continuous (deriv (deriv (deriv g))) := hs2.continuous_deriv (by simp)
  have hp1 : Function.Periodic (deriv g) period := periodic_deriv hp
  have hp2 : Function.Periodic (deriv (deriv g)) period := periodic_deriv hp1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs3.continuousOn : ContinuousOn (deriv (deriv (deriv g))) (Icc 0 period))
  refine ⟨max B 0, le_max_right _ _, fun k hk => ?_⟩
  have h1 := pairing_mode_ibp hp hs hk
  have h2 := pairing_mode_ibp hp1 hs1 hk
  have h3 := pairing_mode_ibp hp2 hs2 hk
  rw [h1, h2, h3]
  have hnorm_fac : ‖(1 : ℂ) / (Complex.I * (k : ℂ))‖ = 1 / |(k : ℝ)| := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hnorm_pair : ‖pairing (deriv (deriv (deriv g))) (mode k)‖ ≤ max B 0 := by
    unfold pairing
    have hP_pos : 0 < period := periodPositive.out
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd : ‖∫ x in (0 : ℝ)..period, mode k x * deriv (deriv (deriv g)) x‖ ≤
        max B 0 * |period - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hP_pos.le] at hx
      rw [norm_mul, norm_mode, one_mul]
      exact (hB x ⟨hx.1.le, hx.2⟩).trans (le_max_left _ _)
    rw [sub_zero, abs_of_pos hP_pos] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (show 0 ≤ 1 / period by positivity)
    calc (1 / period) * ‖∫ x in (0 : ℝ)..period, mode k x * deriv (deriv (deriv g)) x‖
        ≤ (1 / period) * (max B 0 * period) := hmul
      _ = max B 0 := by field_simp [hP_pos.ne']
  rw [norm_mul, norm_mul, norm_mul, hnorm_fac]
  calc (1 / |(k : ℝ)|) * ((1 / |(k : ℝ)|) * ((1 / |(k : ℝ)|) *
        ‖pairing (deriv (deriv (deriv g))) (mode k)‖))
      ≤ (1 / |(k : ℝ)|) * ((1 / |(k : ℝ)|) * ((1 / |(k : ℝ)|) * max B 0)) := by
        gcongr
    _ = max B 0 / |(k : ℝ)| ^ 3 := by ring

private lemma summable_initial_h2 {g : ℝ → ℂ} (hp : Function.Periodic g period)
    (hs : ContDiff ℝ ∞ g) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ s_fin : Finset ℤ,
      ∑ k ∈ s_fin, (weight 2 k) ^ 2 * ‖pairing g (mode k)‖ ^ 2 ≤ Cg := by
  obtain ⟨B, hB0, hB⟩ := pairing_g_decay hp hs
  have hsum_int : Summable (fun k : ℤ => (1 : ℝ) / ((k : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine ⟨by simp [hnat], ?_⟩
    simp [neg_sq, hnat]
  have hsum_dom : Summable (fun k : ℤ =>
      if k = 0 then ‖pairing g (mode 0)‖ ^ 2 else 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) := by
    have hbase := hsum_int.mul_left (4 * B ^ 2)
    refine Summable.congr_cofinite hbase ?_
    change ∀ᶠ k in cofinite, _
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact hk (by simp [hne])
  have hle_pt : ∀ k : ℤ, (weight 2 k) ^ 2 * ‖pairing g (mode k)‖ ^ 2 ≤
      if k = 0 then ‖pairing g (mode 0)‖ ^ 2 else 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k
    have hw : weight 2 k = 1 + (k : ℝ) ^ 2 := by
      unfold weight
      norm_num
    rw [hw]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
        nlinarith [sq_abs (k : ℝ)]
      have h1k : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by linarith
      have h1k_sq : (1 + (k : ℝ) ^ 2) ^ 2 ≤ 4 * (k : ℝ) ^ 4 := by nlinarith
      have hbd := hB k hk
      have hbd_sq : ‖pairing g (mode k)‖ ^ 2 ≤ (B / |(k : ℝ)| ^ 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
      have hcalc : (B / |(k : ℝ)| ^ 3) ^ 2 = B ^ 2 / (k : ℝ) ^ 6 := by
        rw [div_pow, ← pow_mul]
        have : |(k : ℝ)| ^ 6 = (k : ℝ) ^ 6 := by
          calc |(k : ℝ)| ^ 6 = (|(k : ℝ)| ^ 2) ^ 3 := by ring
            _ = ((k : ℝ) ^ 2) ^ 3 := by rw [sq_abs]
            _ = (k : ℝ) ^ 6 := by ring
        rw [this]
      rw [hcalc] at hbd_sq
      have hk6 : (k : ℝ) ^ 2 ≠ 0 := by positivity
      calc (1 + (k : ℝ) ^ 2) ^ 2 * ‖pairing g (mode k)‖ ^ 2
          ≤ (4 * (k : ℝ) ^ 4) * (B ^ 2 / (k : ℝ) ^ 6) :=
            mul_le_mul h1k_sq hbd_sq (sq_nonneg _) (by positivity)
        _ = 4 * B ^ 2 * (1 / (k : ℝ) ^ 2) := by field_simp [hk6]
  refine ⟨∑' k : ℤ, if k = 0 then ‖pairing g (mode 0)‖ ^ 2
      else 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2),
    tsum_nonneg fun k => by split_ifs <;> positivity, fun s_fin => ?_⟩
  calc ∑ k ∈ s_fin, (weight 2 k) ^ 2 * ‖pairing g (mode k)‖ ^ 2
      ≤ ∑ k ∈ s_fin, (if k = 0 then ‖pairing g (mode 0)‖ ^ 2
          else 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k _ => hle_pt k
    _ ≤ ∑' k : ℤ, (if k = 0 then ‖pairing g (mode 0)‖ ^ 2
          else 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) :=
        hsum_dom.sum_le_tsum s_fin (fun k _ => by split_ifs <;> positivity)

/-! ### Part 3: Scalar Volterra ODE uniqueness via Fubini + FTC -/

private noncomputable def cexpR (x : ℝ) : ℂ := ((Real.exp x : ℝ) : ℂ)

private lemma cexpR_add (x y : ℝ) : cexpR x * cexpR y = cexpR (x + y) := by
  unfold cexpR
  rw [← Complex.ofReal_mul, Real.exp_add]

private lemma cexpR_zero : cexpR 0 = 1 := by
  simp [cexpR]

private lemma cexpR_ne_zero (x : ℝ) : cexpR x ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x)

private lemma norm_cexpR (x : ℝ) : ‖cexpR x‖ = Real.exp x := by
  rw [cexpR, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma continuous_cexpR : Continuous cexpR :=
  Complex.continuous_ofReal.comp Real.continuous_exp

private lemma hasDerivAt_cexpR_mul (a x : ℝ) :
    HasDerivAt (fun y : ℝ => cexpR (a * y)) ((a : ℂ) * cexpR (a * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (a * y)) (Real.exp (a * x) * a) x := hlin.exp
  have hc : HasDerivAt (fun y : ℝ => cexpR (a * y)) (((Real.exp (a * x) * a : ℝ) : ℂ)) x :=
    hexp.ofReal_comp
  have hval : ((Real.exp (a * x) * a : ℝ) : ℂ) = (a : ℂ) * cexpR (a * x) := by
    rw [Complex.ofReal_mul, mul_comm]; rfl
  rwa [hval] at hc

private lemma hasDerivAt_cexpR_neg_mul_sub (a r x : ℝ) :
    HasDerivAt (fun y : ℝ => cexpR (-(a * (y - r))))
      (-(a : ℂ) * cexpR (-(a * (x - r)))) x := by
  have hlin0 : HasDerivAt (fun y : ℝ => (-a) * (y - r)) (-a) x := by
    simpa using ((hasDerivAt_id x).sub_const r).const_mul (-a)
  have hlin : HasDerivAt (fun y : ℝ => -(a * (y - r))) (-a) x := by
    have heq : (fun y : ℝ => (-a) * (y - r)) = fun y => -(a * (y - r)) := by ext y; ring
    rwa [heq] at hlin0
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(a * (y - r))))
      (Real.exp (-(a * (x - r))) * (-a)) x := hlin.exp
  have hc : HasDerivAt (fun y : ℝ => cexpR (-(a * (y - r))))
      (((Real.exp (-(a * (x - r))) * (-a) : ℝ) : ℂ)) x :=
    hexp.ofReal_comp
  have hval : ((Real.exp (-(a * (x - r))) * (-a) : ℝ) : ℂ) =
      -(a : ℂ) * cexpR (-(a * (x - r))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_neg, mul_comm]; rfl
  rwa [hval] at hc

private lemma volterra_duhamel_solution {T : ℝ} (hT : 0 ≤ T) (k : ℤ) (g₀ : ℂ)
    {f_k : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f_k (timeMeasure T))
    {Mf : ℝ} (hMf0 : 0 ≤ Mf) (hf_bd : ∀ᵐ τ ∂timeMeasure T, ‖f_k τ‖ ≤ Mf)
    {w : ℝ → ℂ} (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_eq : ∀ t ∈ Icc 0 T, w t = g₀ + ∫ τ in (0 : ℝ)..t, (-((k : ℂ) ^ 2) * w τ + f_k τ)) :
    ∀ t ∈ Icc 0 T, w t =
      cexpR (-((k : ℝ) ^ 2 * t)) * g₀ +
        ∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * f_k τ := by
  set a : ℝ := (k : ℝ) ^ 2
  have ha0 : 0 ≤ a := sq_nonneg _
  have ha_cast : ((k : ℂ) ^ 2) = (a : ℂ) := by dsimp [a]; push_cast; rfl
  have hf_int_Icc : IntegrableOn f_k (Icc 0 T) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Mf))
      hf_meas ?_
    exact hf_bd
  have hf_int : ∀ t ∈ Icc 0 T, IntervalIntegrable f_k volume 0 t := fun t ht => by
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    exact (hf_int_Icc.mono_set hsub).intervalIntegrable
  -- Define the candidate Duhamel solution y on ℝ
  set f_ext : ℝ → ℂ := Set.indicator (Icc 0 T) f_k
  have hf_ext_int : Integrable f_ext volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf_int_Icc
  set y : ℝ → ℂ := fun t =>
    cexpR (-(a * t)) * g₀ +
      cexpR (-(a * t)) * ∫ τ in (0 : ℝ)..t, cexpR (a * τ) * f_ext τ
  have hy_eq : ∀ t ∈ Icc 0 T, y t =
      cexpR (-(a * t)) * g₀ +
        ∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * f_k τ := by
    intro t ht
    dsimp only [y]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le ht.1] at hτ
    have hmem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    simp only [f_ext, Set.indicator_of_mem hmem]
    rw [← mul_assoc, cexpR_add]
    congr 2; ring
  have hcont_eneg : Continuous (fun t : ℝ => cexpR (-(a * t))) :=
    continuous_cexpR.comp (continuous_const.mul continuous_id).neg
  have hcont_epos : Continuous (fun t : ℝ => cexpR (a * t)) :=
    continuous_cexpR.comp (continuous_const.mul continuous_id)
  have hcont_prim : Continuous (fun t : ℝ => ∫ τ in (0 : ℝ)..t, cexpR (a * τ) * f_ext τ) := by
    refine intervalIntegral.continuous_primitive (fun u v => ?_) 0
    exact (hf_ext_int.intervalIntegrable).continuousOn_mul hcont_epos.continuousOn
  have hy_cont : Continuous y :=
    (hcont_eneg.mul continuous_const).add (hcont_eneg.mul hcont_prim)
  -- Verify y satisfies the same Volterra equation on [0, T] via Fubini
  have hy_volt : ∀ t ∈ Icc 0 T,
      y t = g₀ + ∫ τ in (0 : ℝ)..t, (-(a : ℂ) * y τ + f_k τ) := by
    intro t ht
    rw [hy_eq t ht]
    have ht0 : 0 ≤ t := ht.1
    have hint_y : IntervalIntegrable (fun τ => -(a : ℂ) * y τ) volume 0 t :=
      (continuous_const.mul hy_cont).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hint_y (hf_int t ht)]
    -- Split -(a : ℂ) * y τ into homogeneous + Duhamel parts on [0, t]
    have hsplit : (∫ τ in (0 : ℝ)..t, -(a : ℂ) * y τ) =
        (∫ τ in (0 : ℝ)..t, -(a : ℂ) * (cexpR (-(a * τ)) * g₀)) +
        (∫ τ in (0 : ℝ)..t, -(a : ℂ) * ∫ r in (0 : ℝ)..τ, cexpR (-(a * (τ - r))) * f_k r) := by
      have hcont_h : Continuous (fun τ : ℝ => -(a : ℂ) * (cexpR (-(a * τ)) * g₀)) :=
        continuous_const.mul (hcont_eneg.mul continuous_const)
      have hcont_d : Continuous (fun τ : ℝ =>
          -(a : ℂ) * (cexpR (-(a * τ)) * ∫ r in (0 : ℝ)..τ, cexpR (a * r) * f_ext r)) :=
        continuous_const.mul (hcont_eneg.mul hcont_prim)
      have hcongr : (∫ τ in (0 : ℝ)..t, -(a : ℂ) * y τ) =
          ∫ τ in (0 : ℝ)..t, (-(a : ℂ) * (cexpR (-(a * τ)) * g₀) +
            -(a : ℂ) * (cexpR (-(a * τ)) *
              ∫ r in (0 : ℝ)..τ, cexpR (a * r) * f_ext r)) :=
        intervalIntegral.integral_congr fun τ _ => by dsimp [y]; ring
      rw [hcongr, intervalIntegral.integral_add (hcont_h.intervalIntegrable 0 t)
        (hcont_d.intervalIntegrable 0 t)]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht0] at hτ
      have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hr
      rw [uIoc_of_le hτ.1] at hr
      have hr_mem : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hτ_mem.2⟩
      simp only [f_ext, Set.indicator_of_mem hr_mem]
      rw [← mul_assoc, cexpR_add]
      congr 2; ring
    -- First integral: FTC for cexpR(-a*τ) * g₀
    have hhom : (∫ τ in (0 : ℝ)..t, -(a : ℂ) * (cexpR (-(a * τ)) * g₀)) =
        cexpR (-(a * t)) * g₀ - g₀ := by
      have hderiv : ∀ τ ∈ uIcc 0 t,
          HasDerivAt (fun x : ℝ => cexpR (-(a * x)) * g₀)
            (-(a : ℂ) * (cexpR (-(a * τ)) * g₀)) τ := fun τ _ => by
        have h1 : HasDerivAt (fun x : ℝ => cexpR (-(a * x)))
            (-(a : ℂ) * cexpR (-(a * τ))) τ := by
          simpa [neg_mul] using hasDerivAt_cexpR_mul (-a) τ
        have h2 := h1.mul_const g₀
        rwa [mul_assoc] at h2
      have hcont : Continuous (fun τ : ℝ => -(a : ℂ) * (cexpR (-(a * τ)) * g₀)) :=
        continuous_const.mul (hcont_eneg.mul continuous_const)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
      simp [cexpR_zero]
    -- Second integral: Fubini on Ioc 0 t × Ioc 0 t
    have hduh : (∫ τ in (0 : ℝ)..t, -(a : ℂ) *
          ∫ r in (0 : ℝ)..τ, cexpR (-(a * (τ - r))) * f_k r) =
        (∫ r in (0 : ℝ)..t, cexpR (-(a * (t - r))) * f_k r) -
          ∫ r in (0 : ℝ)..t, f_k r := by
      set μt := volume.restrict (Ioc (0 : ℝ) t)
      have hμt_fin : IsFiniteMeasure μt := ⟨by simp [μt]⟩
      set K : ℝ → ℝ → ℂ := fun τ r =>
        if r ≤ τ then -(a : ℂ) * cexpR (-(a * (τ - r))) * f_k r else 0
      have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μt.prod μt) := by
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          measurableSet_le measurable_snd measurable_fst
        have hce : Continuous (fun p : ℝ × ℝ =>
            -(a : ℂ) * cexpR (-(a * (p.1 - p.2)))) :=
          continuous_const.mul (continuous_cexpR.comp
            (continuous_const.mul (continuous_fst.sub continuous_snd)).neg)
        have hf_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => f_k p.2) (μt.prod μt) := by
          have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
          have hf_μt : AEStronglyMeasurable f_k μt := hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
          exact hf_μt.comp_snd
        exact (hce.aestronglyMeasurable.mul hf_snd).indicator hset |>.congr (Eventually.of_forall fun p => by
          by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, K, Set.indicator, h])
      have hK_int : Integrable (Function.uncurry K) (μt.prod μt) := by
        refine Integrable.mono' (integrable_const (a * Mf)) hK_meas ?_
        have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
        have hf_bd_μt : ∀ᵐ r ∂μt, ‖f_k r‖ ≤ Mf :=
          ae_restrict_of_ae_restrict_of_subset hsub hf_bd
        have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μt.prod μt), ‖f_k p.2‖ ≤ Mf :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hf_bd_μt
        filter_upwards [hprod_ae] with p hp
        dsimp only [Function.uncurry, K]
        split_ifs with hle
        · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0, norm_cexpR]
          have hexp_le : Real.exp (-(a * (p.1 - p.2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hle])
          calc a * Real.exp (-(a * (p.1 - p.2))) * ‖f_k p.2‖
              ≤ a * 1 * Mf := by gcongr
            _ = a * Mf := by ring
        · rw [norm_zero]; positivity
      have hswap := MeasureTheory.integral_integral_swap hK_int
      -- Identify LHS of hswap
      have hlhs' : (∫ τ in (0 : ℝ)..t, -(a : ℂ) *
            ∫ r in (0 : ℝ)..τ, cexpR (-(a * (τ - r))) * f_k r) =
          ∫ τ, (∫ r, K τ r ∂μt) ∂μt := by
        rw [intervalIntegral.integral_of_le ht0]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hτ.1.le]
        have hsub : Ioc 0 τ ⊆ Ioc 0 t := fun r hr => ⟨hr.1, hr.2.trans hτ.2⟩
        have h1 : (∫ r in Ioc 0 τ, -(a : ℂ) * (cexpR (-(a * (τ - r))) * f_k r)) =
            ∫ r in Ioc 0 t, (Ioc 0 τ).indicator
              (fun r => -(a : ℂ) * (cexpR (-(a * (τ - r))) * f_k r)) r := by
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        by_cases hle : r ≤ τ
        · have hrτ : r ∈ Ioc 0 τ := ⟨hr.1, hle⟩
          simp [K, hle, hrτ, mul_assoc]
        · have hrτ : r ∉ Ioc 0 τ := fun h => hle h.2
          simp [K, hle, hrτ]
      -- Identify RHS of hswap
      have hrhs' : (∫ r, (∫ τ, K τ r ∂μt) ∂μt) =
          (∫ r in (0 : ℝ)..t, cexpR (-(a * (t - r))) * f_k r) -
            ∫ r in (0 : ℝ)..t, f_k r := by
        have hinner : ∀ r ∈ Ioc 0 t, (∫ τ, K τ r ∂μt) =
            (cexpR (-(a * (t - r))) - 1) * f_k r := by
          intro r hr
          have hsub : Ioc r t ⊆ Ioc 0 t := fun τ hτ => ⟨hr.1.trans hτ.1, hτ.2⟩
          have h2 : (∫ τ in Ioc 0 t, K τ r) =
              ∫ τ in Ioc 0 t, (Ioc r t).indicator
                (fun τ => -(a : ℂ) * cexpR (-(a * (τ - r))) * f_k r) τ := by
            refine setIntegral_congr_ae measurableSet_Ioc ?_
            have hne : ∀ᵐ τ ∂volume, τ ≠ r := by
              rw [ae_iff]
              simp
            filter_upwards [hne] with τ hτne hτmem
            by_cases hle : r ≤ τ
            · have hlt : r < τ := lt_of_le_of_ne hle (Ne.symm hτne)
              have hmem : τ ∈ Ioc r t := ⟨hlt, hτmem.2⟩
              simp [K, hle, hmem]
            · have hmem : τ ∉ Ioc r t := fun h => hle h.1.le
              simp [K, hle, hmem]
          rw [h2, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
              ← intervalIntegral.integral_of_le hr.2]
          have hderiv : ∀ τ ∈ uIcc r t,
              HasDerivAt (fun x : ℝ => cexpR (-(a * (x - r))) * f_k r)
                (-(a : ℂ) * cexpR (-(a * (τ - r))) * f_k r) τ := fun τ _ =>
            (hasDerivAt_cexpR_neg_mul_sub a r τ).mul_const (f_k r)
          have hcont : Continuous (fun τ : ℝ =>
              -(a : ℂ) * cexpR (-(a * (τ - r))) * f_k r) :=
            (continuous_const.mul (continuous_cexpR.comp
              (continuous_const.mul (continuous_id.sub continuous_const)).neg)).mul continuous_const
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable r t)]
          simp [cexpR_zero, sub_mul]
        have heq_int : (∫ r, (∫ τ, K τ r ∂μt) ∂μt) =
            ∫ r in (0 : ℝ)..t, (cexpR (-(a * (t - r))) - 1) * f_k r := by
          rw [intervalIntegral.integral_of_le ht0]
          exact setIntegral_congr_fun measurableSet_Ioc hinner
        rw [heq_int]
        have hcont_e : Continuous (fun r : ℝ => cexpR (-(a * (t - r)))) :=
          continuous_cexpR.comp (continuous_const.mul (continuous_const.sub continuous_id)).neg
        have hint_ef : IntervalIntegrable (fun r => cexpR (-(a * (t - r))) * f_k r)
            volume 0 t :=
          (hf_int t ht).continuousOn_mul hcont_e.continuousOn
        have hrew : (∫ r in (0 : ℝ)..t, (cexpR (-(a * (t - r))) - 1) * f_k r) =
            ∫ r in (0 : ℝ)..t, (cexpR (-(a * (t - r))) * f_k r - f_k r) :=
          intervalIntegral.integral_congr fun r _ => by ring
        rw [hrew, intervalIntegral.integral_sub hint_ef (hf_int t ht)]
      rw [hlhs', hswap, hrhs']
    rw [hsplit, hhom, hduh]
    ring
  -- Now d = w - y is continuous on [0, T] with d(t) = ∫_0^t (-a * d(τ)) dτ, hence d = 0 on [0, T]
  set d : ℝ → ℂ := fun t => w t - y t
  have hd_cont : ContinuousOn d (Icc 0 T) := hw_cont.sub hy_cont.continuousOn
  have hd_eq : ∀ t ∈ Icc 0 T, d t = ∫ τ in (0 : ℝ)..t, -(a : ℂ) * d τ := by
    intro t ht
    have h1 := hw_eq t ht
    rw [ha_cast] at h1
    have h2 := hy_volt t ht
    have hint_w : IntervalIntegrable (fun τ => -(a : ℂ) * w τ) volume 0 t :=
      (continuousOn_const.mul (hw_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))).intervalIntegrable
    have hint_y : IntervalIntegrable (fun τ => -(a : ℂ) * y τ) volume 0 t :=
      (continuous_const.mul hy_cont).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add hint_w (hf_int t ht)] at h1
    rw [intervalIntegral.integral_add hint_y (hf_int t ht)] at h2
    have hsub : d t = (∫ τ in (0 : ℝ)..t, -(a : ℂ) * w τ) - ∫ τ in (0 : ℝ)..t, -(a : ℂ) * y τ := by
      dsimp [d]; rw [h1, h2]; ring
    rw [hsub, ← intervalIntegral.integral_sub hint_w hint_y]
    refine intervalIntegral.integral_congr fun τ _ => by dsimp [d]; ring
  have hd_zero : ∀ t ∈ Icc 0 T, d t = 0 := by
    by_cases hT0 : T = 0
    · intro t ht
      have ht0 : t = 0 := by linarith [ht.1, ht.2]
      subst ht0
      simpa using hd_eq 0 (left_mem_Icc.mpr hT)
    · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      -- Extend d continuously to ℝ via clamping to [0, T]
      set d_ext : ℝ → ℂ := fun x => d (max 0 (min T x))
      have hclamp_mem : ∀ x : ℝ, max 0 (min T x) ∈ Icc 0 T := fun x =>
        ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
      have hclamp_eq : ∀ x ∈ Icc 0 T, max 0 (min T x) = x := fun x hx => by
        rw [min_eq_right hx.2, max_eq_right hx.1]
      have hd_ext_cont : Continuous d_ext :=
        hd_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
      set φ : ℝ → ℂ := fun t => cexpR (a * t) * d t
      have hφ_cont : ContinuousOn φ (Icc 0 T) := hcont_epos.continuousOn.mul hd_cont
      have hφ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt φ 0 t := by
        intro t ht
        have hcont_g : Continuous (fun τ : ℝ => -(a : ℂ) * d_ext τ) :=
          continuous_const.mul hd_ext_cont
        have hprim : HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, -(a : ℂ) * d_ext τ)
            (-(a : ℂ) * d_ext t) t :=
          intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
            (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
        have hdt_eq : d_ext t = d t := by dsimp [d_ext]; rw [hclamp_eq t (Ioo_subset_Icc_self ht)]
        rw [hdt_eq] at hprim
        have hdd : HasDerivAt d (-(a : ℂ) * d t) t := by
          refine hprim.congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun x hx => ?_)
          rw [hd_eq x hx]
          refine intervalIntegral.integral_congr fun τ hτ => ?_
          rw [uIcc_of_le hx.1] at hτ
          have hτ_mem : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hx.2⟩
          dsimp [d_ext]
          rw [hclamp_eq τ hτ_mem]
        have hprod := (hasDerivAt_cexpR_mul a t).mul hdd
        have hzero_d : (a : ℂ) * cexpR (a * t) * d t + cexpR (a * t) * (-(a : ℂ) * d t) = 0 := by
          ring
        rwa [hzero_d] at hprod
      have hφ_const_Ioo : ∀ x ∈ Ioo 0 T, ∀ y ∈ Ioo 0 T, φ x = φ y := fun x hx y hy =>
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun z hz => (hφ_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz => (hφ_deriv z hz).deriv) hx hy
      set m : ℝ := T / 2
      have hm : m ∈ Ioo 0 T := by dsimp only [m]; exact ⟨by linarith, by linarith⟩
      have hφ_eq_m : ∀ t ∈ Icc 0 T, φ t = φ m := by
        intro t ht
        have hclos : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo (ne_of_lt hT_pos)]
        have : NeBot (𝓝[Ioo 0 T] t) := mem_closure_iff_nhdsWithin_neBot.mp hclos
        have ht1 : Tendsto φ (𝓝[Ioo 0 T] t) (𝓝 (φ t)) :=
          (hφ_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
        have ht2 : Tendsto φ (𝓝[Ioo 0 T] t) (𝓝 (φ m)) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
            (hφ_const_Ioo x hx m hm).symm)
        exact tendsto_nhds_unique ht1 ht2
      intro t ht
      have h0 : d 0 = 0 := by simpa using hd_eq 0 (left_mem_Icc.mpr hT)
      have hφt : φ t = φ 0 := (hφ_eq_m t ht).trans (hφ_eq_m 0 (left_mem_Icc.mpr hT)).symm
      dsimp [φ] at hφt
      rw [h0, mul_zero] at hφt
      exact (mul_eq_zero.mp hφt).resolve_left (cexpR_ne_zero _)
  intro t ht
  have hdt := hd_zero t ht
  have hwy : w t = y t := sub_eq_zero.mp hdt
  rw [hwy, hy_eq t ht]

/-! ### Part 4: Elementary real inequalities and weighted Cauchy-Schwarz -/

private lemma rpow_mul_exp_neg_le_two {p u : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hu : 0 ≤ u) :
    u ^ p * Real.exp (-u) ≤ 2 := by
  have hup : u ^ p ≤ 1 + u ^ 2 := by
    by_cases hu1 : u ≤ 1
    · have : u ^ p ≤ 1 := Real.rpow_le_one hu hu1 hp0
      nlinarith [sq_nonneg u]
    · push Not at hu1
      have : u ^ p ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hp2
      rw [Real.rpow_two] at this
      linarith
  have hexp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hle : 1 + u ^ 2 ≤ 2 * Real.exp u := by nlinarith
  calc u ^ p * Real.exp (-u)
      ≤ (1 + u ^ 2) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
    _ ≤ (2 * Real.exp u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 2 * (Real.exp u * Real.exp (-u)) := by ring
    _ = 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integral_exp_neg_mul_rpow_le {α X : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hX : 0 ≤ X) :
    ∫ u in (0 : ℝ)..X, Real.exp (-u) * u ^ (-α) ≤ 1 / (1 - α) + 1 := by
  have hrpow_int : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 b :=
    fun b _ => intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hexp_cont : Continuous (fun u : ℝ => Real.exp (-u)) :=
    Real.continuous_exp.comp continuous_neg
  have hint_prod : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun u : ℝ => Real.exp (-u) * u ^ (-α)) volume 0 b := fun b hb =>
    (hrpow_int b hb).continuousOn_mul hexp_cont.continuousOn
  by_cases hX1 : X ≤ 1
  · have hle : ∫ u in (0 : ℝ)..X, Real.exp (-u) * u ^ (-α) ≤ ∫ u in (0 : ℝ)..X, u ^ (-α) := by
      refine intervalIntegral.integral_mono_on hX (hint_prod X hX) (hrpow_int X hX) fun u hu => ?_
      have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      have h2 : 0 ≤ u ^ (-α) := Real.rpow_nonneg hu.1 _
      nlinarith
    have hval : ∫ u in (0 : ℝ)..X, u ^ (-α) = X ^ (1 - α) / (1 - α) := by
      rw [integral_rpow (Or.inl (by linarith))]
      have hpos : -α + 1 = 1 - α := by ring
      rw [hpos, Real.zero_rpow (by linarith), sub_zero]
    rw [hval] at hle
    have hXpow : X ^ (1 - α) ≤ 1 := Real.rpow_le_one hX hX1 (by linarith)
    have hdiv : X ^ (1 - α) / (1 - α) ≤ 1 / (1 - α) :=
      div_le_div_of_nonneg_right hXpow (by linarith)
    linarith
  · push Not at hX1
    have hsplit : (∫ u in (0 : ℝ)..X, Real.exp (-u) * u ^ (-α)) =
        (∫ u in (0 : ℝ)..1, Real.exp (-u) * u ^ (-α)) +
        (∫ u in (1 : ℝ)..X, Real.exp (-u) * u ^ (-α)) := by
      have hint1X : IntervalIntegrable (fun u : ℝ => Real.exp (-u) * u ^ (-α)) volume 1 X := by
        have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) * u ^ (-α)) (uIcc 1 X) := by
          refine hexp_cont.continuousOn.mul ?_
          refine ContinuousOn.rpow continuousOn_id continuousOn_const fun u hu => Or.inl ?_
          rw [uIcc_of_le hX1.le] at hu
          linarith [hu.1]
        exact hcont.intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals (hint_prod 1 zero_le_one) hint1X).symm
    have hpart1 : ∫ u in (0 : ℝ)..1, Real.exp (-u) * u ^ (-α) ≤ 1 / (1 - α) := by
      have hle : ∫ u in (0 : ℝ)..1, Real.exp (-u) * u ^ (-α) ≤ ∫ u in (0 : ℝ)..1, u ^ (-α) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_prod 1 zero_le_one)
          (hrpow_int 1 zero_le_one) fun u hu => ?_
        have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
        have h2 : 0 ≤ u ^ (-α) := Real.rpow_nonneg hu.1 _
        nlinarith
      have hval : ∫ u in (0 : ℝ)..1, u ^ (-α) = 1 / (1 - α) := by
        rw [integral_rpow (Or.inl (by linarith))]
        have hpos : -α + 1 = 1 - α := by ring
        rw [hpos, Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
      linarith
    have hpart2 : ∫ u in (1 : ℝ)..X, Real.exp (-u) * u ^ (-α) ≤ 1 := by
      have hint1X : IntervalIntegrable (fun u : ℝ => Real.exp (-u) * u ^ (-α)) volume 1 X := by
        have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) * u ^ (-α)) (uIcc 1 X) := by
          refine hexp_cont.continuousOn.mul ?_
          refine ContinuousOn.rpow continuousOn_id continuousOn_const fun u hu => Or.inl ?_
          rw [uIcc_of_le hX1.le] at hu
          linarith [hu.1]
        exact hcont.intervalIntegrable
      have hle : ∫ u in (1 : ℝ)..X, Real.exp (-u) * u ^ (-α) ≤ ∫ u in (1 : ℝ)..X, Real.exp (-u) := by
        refine intervalIntegral.integral_mono_on hX1.le hint1X (hexp_cont.intervalIntegrable 1 X)
          fun u hu => ?_
        have hpow : u ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu.1 (by linarith)
        have he0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        nlinarith
      have hval : ∫ u in (1 : ℝ)..X, Real.exp (-u) = Real.exp (-1) - Real.exp (-X) := by
        have hderiv : ∀ u ∈ uIcc 1 X, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u :=
          fun u _ => by
            have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
              (hasDerivAt_neg u).exp
            have hd' : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-u) * (-1))) u :=
              hd.neg
            rwa [mul_neg_one, neg_neg] at hd'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable 1 X)]
        ring
      have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have heX : 0 ≤ Real.exp (-X) := (Real.exp_pos _).le
      linarith
    linarith

private lemma integral_exp_neg_a_mul_rpow_le {a α t : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 ≤ t) :
    ∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ (-α) ≤ a ^ (α - 1) * (1 / (1 - α) + 1) := by
  rw [← intervalIntegral.integral_of_le ht]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => Real.exp (-u) * (u / a) ^ (-α)) (a := 0) (b := t) (c := a)
  simp only [mul_zero] at hsub
  have heq : (∫ r in (0 : ℝ)..t, Real.exp (-(a * r)) * r ^ (-α)) =
      a⁻¹ * ∫ u in (0 : ℝ)..(a * t), Real.exp (-u) * (u / a) ^ (-α) := by
    have hcongr : (∫ r in (0 : ℝ)..t, Real.exp (-(a * r)) * r ^ (-α)) =
        ∫ r in (0 : ℝ)..t, Real.exp (-(a * r)) * ((a * r) / a) ^ (-α) :=
      intervalIntegral.integral_congr fun r _ => by rw [mul_div_cancel_left₀ _ ha.ne']
    rw [hcongr, hsub ha.ne', smul_eq_mul]
  rw [heq]
  have hpull : (∫ u in (0 : ℝ)..(a * t), Real.exp (-u) * (u / a) ^ (-α)) =
      a ^ α * ∫ u in (0 : ℝ)..(a * t), Real.exp (-u) * u ^ (-α) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (mul_nonneg ha.le ht)] at hu
    rw [Real.div_rpow hu.1 ha.le, Real.rpow_neg ha.le, div_inv_eq_mul]
    ring
  rw [hpull, ← mul_assoc]
  have hpow_eq : a⁻¹ * a ^ α = a ^ (α - 1) := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 1; ring
  rw [hpow_eq]
  exact mul_le_mul_of_nonneg_left
    (integral_exp_neg_mul_rpow_le hα0 hα1 (mul_nonneg ha.le ht))
    (Real.rpow_nonneg ha.le _)

private lemma integral_cauchy_schwarz_nonneg {μ : Measure ℝ} {A B : ℝ → ℝ}
    (hA0 : ∀ᵐ x ∂μ, 0 ≤ A x) (hB0 : ∀ᵐ x ∂μ, 0 ≤ B x)
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ)
    (hAB : Integrable (fun x => A x * B x) μ) :
    (∫ x, A x * B x ∂μ) ^ 2 ≤ (∫ x, (A x) ^ 2 ∂μ) * (∫ x, (B x) ^ 2 ∂μ) := by
  set IA : ℝ := ∫ x, (A x) ^ 2 ∂μ
  set IB : ℝ := ∫ x, (B x) ^ 2 ∂μ
  have hIA0 : 0 ≤ IA := integral_nonneg fun x => sq_nonneg _
  have hIB0 : 0 ≤ IB := integral_nonneg fun x => sq_nonneg _
  have hIAB0 : 0 ≤ ∫ x, A x * B x ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hA0, hB0] with x h1 h2; exact mul_nonneg h1 h2)
  by_cases hIAz : IA = 0
  · have hAae : (fun x => (A x) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (A x)) hA2).mp hIAz
    have hABz : (fun x => A x * B x) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hAae] with x hx
      have hAx : A x = 0 := sq_eq_zero_iff.mp hx
      simp [hAx]
    rw [integral_congr_ae hABz, integral_zero, zero_pow two_ne_zero, hIAz, zero_mul]
  · by_cases hIBz : IB = 0
    · have hBae : (fun x => (B x) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (B x)) hB2).mp hIBz
      have hABz : (fun x => A x * B x) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hBae] with x hx
        have hBx : B x = 0 := sq_eq_zero_iff.mp hx
        simp [hBx]
      rw [integral_congr_ae hABz, integral_zero, zero_pow two_ne_zero, hIBz, mul_zero]
    · have hIA_pos : 0 < IA := lt_of_le_of_ne hIA0 (Ne.symm hIAz)
      have hIB_pos : 0 < IB := lt_of_le_of_ne hIB0 (Ne.symm hIBz)
      set c : ℝ := Real.sqrt (IB / IA)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hIB_pos hIA_pos)
      have hpw : ∀ x, A x * B x ≤ (c / 2) * (A x) ^ 2 + (1 / (2 * c)) * (B x) ^ 2 := fun x => by
        have h2c : 0 < 2 * c := by linarith
        have hsq : 0 ≤ (c * A x - B x) ^ 2 := sq_nonneg _
        have hmul : (2 * c) * (A x * B x) ≤
            (2 * c) * ((c / 2) * (A x) ^ 2 + (1 / (2 * c)) * (B x) ^ 2) := by
          have : (2 * c) * ((c / 2) * (A x) ^ 2 + (1 / (2 * c)) * (B x) ^ 2) =
              c ^ 2 * (A x) ^ 2 + (B x) ^ 2 := by field_simp [hc_pos.ne']
          rw [this]
          nlinarith
        exact le_of_mul_le_mul_left hmul h2c
      have hle := integral_mono hAB ((hA2.const_mul (c / 2)).add (hB2.const_mul (1 / (2 * c)))) hpw
      dsimp only [Pi.add_apply] at hle
      rw [integral_add (hA2.const_mul _) (hB2.const_mul _),
          integral_const_mul, integral_const_mul] at hle
      have hc2 : c ^ 2 = IB / IA := Real.sq_sqrt (div_pos hIB_pos hIA_pos).le
      have heq : (c / 2) * IA + (1 / (2 * c)) * IB = Real.sqrt (IA * IB) := by
        have hpos : 0 ≤ (c / 2) * IA + (1 / (2 * c)) * IB := by positivity
        rw [← Real.sqrt_sq hpos]
        congr 1
        calc ((c / 2) * IA + (1 / (2 * c)) * IB) ^ 2
            = c ^ 2 / 4 * IA ^ 2 + IA * IB / 2 + IB ^ 2 / (4 * c ^ 2) := by
              field_simp [hc_pos.ne']; ring
          _ = (IB / IA) / 4 * IA ^ 2 + IA * IB / 2 + IB ^ 2 / (4 * (IB / IA)) := by rw [hc2]
          _ = IA * IB := by field_simp [hIA_pos.ne', hIB_pos.ne']; ring
      rw [heq] at hle
      calc (∫ x, A x * B x ∂μ) ^ 2
          ≤ (Real.sqrt (IA * IB)) ^ 2 := pow_le_pow_left₀ hIAB0 hle 2
        _ = IA * IB := Real.sq_sqrt (mul_nonneg hIA0 hIB0)

/-! ### Part 5: Uniform H² bound for the Duhamel forcing integral -/

private lemma forcing_h2_bound {T s M : ℝ} (hT : 0 ≤ T) (hs : 0 < s) (hM0 : 0 ≤ M)
    {fk : ℤ → ℝ → ℂ}
    (hfk_meas : ∀ k : ℤ, AEStronglyMeasurable (fk k) (timeMeasure T))
    (hfk_bd : ∀ k : ℤ, ∀ᵐ τ ∂timeMeasure T, ‖fk k τ‖ ≤ M)
    (hfk_sum : ∀ s_fin : Finset ℤ, ∀ᵐ τ ∂timeMeasure T,
      ∑ k ∈ s_fin, (1 + (k : ℝ) ^ 2) ^ s * ‖fk k τ‖ ^ 2 ≤ M ^ 2) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ Icc 0 T, ∀ s_fin : Finset ℤ,
      ∑ k ∈ s_fin, (weight 2 k) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤ Cf := by
  set s' : ℝ := min s 1
  have hs'_pos : 0 < s' := lt_min hs zero_lt_one
  have hs'_le_s : s' ≤ s := min_le_left s 1
  have hs'_le_one : s' ≤ 1 := min_le_right s 1
  set α : ℝ := 1 - s' / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  have h1α : 1 - α = s' / 2 := by dsimp only [α]; ring
  set p : ℝ := 2 - 3 * s' / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp2 : p ≤ 2 := by dsimp only [p]; linarith
  set C1 : ℝ := 1 / (1 - α) + 1
  have hC1 : 0 ≤ C1 := by positivity
  set Cf : ℝ := (T * M) ^ 2 + 8 * C1 * M ^ 2 * (T ^ s' / s')
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf, hCf0, fun t ht s_fin => ?_⟩
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  -- Helper: measure-preserving reflection r ↦ t - r from Ioc 0 t into Icc 0 T
  have hrefl_ae : ∀ {P : ℝ → Prop}, (∀ᵐ τ ∂timeMeasure T, P τ) →
      ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), P (t - r) := by
    intro P hP
    have hmp := Measure.measurePreserving_sub_left volume t
    have hsub : (fun r => t - r) ⁻¹' (Icc 0 T) ⊇ Ioc 0 t := fun r hr => by
      simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hP_all : ∀ᵐ τ ∂volume, τ ∈ Icc 0 T → P τ := (ae_restrict_iff' measurableSet_Icc).mp hP
    have hP_pre : ∀ᵐ r ∂volume, (t - r) ∈ Icc 0 T → P (t - r) := hmp.quasiMeasurePreserving.ae hP_all
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [hP_pre] with r hr hrmem
    exact hr (hsub hrmem)
  have hrefl_meas : ∀ k : ℤ, AEStronglyMeasurable (fun r => fk k (t - r))
      (volume.restrict (Ioc 0 t)) := fun k => by
    have hmp := Measure.measurePreserving_sub_left volume t
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans htT⟩
    -- Map indicator (Icc 0 T) (fk k) via t - r
    have hfk_ind : AEStronglyMeasurable (Set.indicator (Icc 0 T) (fk k)) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hfk_meas k)
    have hcomp := hfk_ind.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    refine (hcomp.restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hmem : t - r ∈ Icc 0 T := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp [Set.indicator_of_mem hmem]
  -- Bound for k = 0
  have hzero : (weight 2 0) ^ 2 *
      ‖∫ τ in (0 : ℝ)..t, cexpR (-((0 : ℝ) ^ 2 * (t - τ))) * fk 0 τ‖ ^ 2 ≤
      (T * M) ^ 2 := by
    have hw0 : weight 2 0 = 1 := by unfold weight; norm_num
    rw [hw0, one_pow, one_mul]
    have hsimp : (∫ τ in (0 : ℝ)..t, cexpR (-((0 : ℝ) ^ 2 * (t - τ))) * fk 0 τ) =
        ∫ τ in (0 : ℝ)..t, fk 0 τ :=
      intervalIntegral.integral_congr fun τ _ => by simp [cexpR_zero]
    rw [hsimp]
    have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans htT⟩
    have hbd_t : ∀ᵐ τ ∂(volume.restrict (Ioc 0 t)), ‖fk 0 τ‖ ≤ M :=
      ae_restrict_of_ae_restrict_of_subset hsub (hfk_bd 0)
    have hnorm : ‖∫ τ in (0 : ℝ)..t, fk 0 τ‖ ≤ T * M := by
      rw [intervalIntegral.integral_of_le ht0]
      calc ‖∫ τ in Ioc 0 t, fk 0 τ‖
          ≤ ∫ τ in Ioc 0 t, ‖fk 0 τ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc 0 t, M := by
            refine integral_mono_ae ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbd_t
            have hmeas_t : AEStronglyMeasurable (fk 0) (volume.restrict (Ioc 0 t)) :=
              (hfk_meas 0).mono_measure (Measure.restrict_mono hsub le_rfl)
            exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono' hmeas_t.norm
              (by filter_upwards [hbd_t] with τ hτ; rwa [Real.norm_of_nonneg (norm_nonneg _)])
        _ = t * M := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht0, sub_zero]
        _ ≤ T * M := mul_le_mul_of_nonneg_right htT hM0
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  -- Bound for each k ≠ 0
  have hnonzero : ∀ k : ℤ, k ≠ 0 →
      (weight 2 k) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤
      8 * C1 * ∫ r in Ioc 0 t, r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2) := by
    intro k hk
    set a : ℝ := (k : ℝ) ^ 2
    have ha_ge1 : 1 ≤ a := by
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
      dsimp [a]; nlinarith [sq_abs (k : ℝ)]
    have ha_pos : 0 < a := by linarith
    have hw2 : weight 2 k = 1 + a := by unfold weight; dsimp [a]; norm_num
    rw [hw2]
    -- Step 1: norm_integral_le and substitute r = t - τ
    have hnorm_le : ‖∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * fk k τ‖ ≤
        ∫ r in Ioc 0 t, Real.exp (-(a * r)) * ‖fk k (t - r)‖ := by
      rw [intervalIntegral.integral_of_le ht0]
      have h1 : ‖∫ τ in Ioc 0 t, cexpR (-(a * (t - τ))) * fk k τ‖ ≤
          ∫ τ in Ioc 0 t, Real.exp (-(a * (t - τ))) * ‖fk k τ‖ := by
        calc ‖∫ τ in Ioc 0 t, cexpR (-(a * (t - τ))) * fk k τ‖
            ≤ ∫ τ in Ioc 0 t, ‖cexpR (-(a * (t - τ))) * fk k τ‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ τ in Ioc 0 t, Real.exp (-(a * (t - τ))) * ‖fk k τ‖ := by
              refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
              dsimp only
              rw [norm_mul, norm_cexpR]
      have h2 : (∫ τ in Ioc 0 t, Real.exp (-(a * (t - τ))) * ‖fk k τ‖) =
          ∫ r in Ioc 0 t, Real.exp (-(a * r)) * ‖fk k (t - r)‖ := by
        rw [← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le ht0]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (f := fun τ => Real.exp (-(a * (t - τ))) * ‖fk k τ‖) (a := 0) (b := t) t
        simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
        exact hcomp.symm
      linarith
    -- Step 2: Weighted Cauchy-Schwarz on Ioc 0 t
    set μt := volume.restrict (Ioc (0 : ℝ) t)
    set A : ℝ → ℝ := fun r => Real.exp (-(a * r) / 2) * r ^ (-α / 2)
    set B : ℝ → ℝ := fun r => Real.exp (-(a * r) / 2) * r ^ (α / 2) * ‖fk k (t - r)‖
    have hA0 : ∀ᵐ r ∂μt, 0 ≤ A r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _)
    have hB0 : ∀ᵐ r ∂μt, 0 ≤ B r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _)) (norm_nonneg _)
    have hA2_eq : (fun r => (A r) ^ 2) =ᵐ[μt] fun r => Real.exp (-(a * r)) * r ^ (-α) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp [A]
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]
      congr 2 <;> push_cast <;> ring
    have hB2_eq : (fun r => (B r) ^ 2) =ᵐ[μt]
        fun r => Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp [B]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (r ^ (α / 2)),
          ← Real.rpow_mul hr.1.le]
      have h1 : (2 : ℕ) * (-(a * r) / 2) = -(a * r) := by push_cast; ring
      have h2 : α / 2 * (2 : ℕ) = α := by push_cast; ring
      rw [h1, h2]
    have hAB_eq : (fun r => A r * B r) =ᵐ[μt]
        fun r => Real.exp (-(a * r)) * ‖fk k (t - r)‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp [A, B]
      have hexp : Real.exp (-(a * r) / 2) * Real.exp (-(a * r) / 2) = Real.exp (-(a * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrp : r ^ (-α / 2) * r ^ (α / 2) = 1 := by
        rw [← Real.rpow_add hr.1]
        have h0 : -α / 2 + α / 2 = 0 := by ring
        rw [h0, Real.rpow_zero]
      calc Real.exp (-(a * r) / 2) * r ^ (-α / 2) *
            (Real.exp (-(a * r) / 2) * r ^ (α / 2) * ‖fk k (t - r)‖)
          = (Real.exp (-(a * r) / 2) * Real.exp (-(a * r) / 2)) *
              (r ^ (-α / 2) * r ^ (α / 2)) * ‖fk k (t - r)‖ := by ring
        _ = Real.exp (-(a * r)) * ‖fk k (t - r)‖ := by rw [hexp, hrp, mul_one]
    have hA2_int : Integrable (fun r => (A r) ^ 2) μt := by
      have hint_base : Integrable (fun r => Real.exp (-(a * r)) * r ^ (-α)) μt := by
        have hce : Continuous (fun r : ℝ => Real.exp (-(a * r))) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
        have hprod := (intervalIntegral.intervalIntegrable_rpow' (r := -α) (a := 0) (b := t)
          (by linarith)).continuousOn_mul hce.continuousOn
        exact hprod.1
      exact hint_base.congr hA2_eq.symm
    have hfk_refl_bd : ∀ᵐ r ∂μt, ‖fk k (t - r)‖ ≤ M := hrefl_ae (hfk_bd k)
    have hB2_int : Integrable (fun r => (B r) ^ 2) μt := by
      have hmeas : AEStronglyMeasurable (fun r => Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) μt := by
        have hc : Continuous (fun r : ℝ => Real.exp (-(a * r)) * r ^ α) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
            (continuous_id.rpow_const fun _ => Or.inr hα0.le)
        exact hc.aestronglyMeasurable.mul ((hrefl_meas k).norm.pow 2)
      have hint_base : Integrable (fun r => Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) μt := by
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T ^ α * M ^ 2))
          hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hfk_refl_bd] with r hr hbd
        have hrα0 : 0 ≤ r ^ α := Real.rpow_nonneg hr.1.le _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hrα0) (sq_nonneg _))]
        have he1 : Real.exp (-(a * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        have hrT : r ^ α ≤ T ^ α := Real.rpow_le_rpow hr.1.le (hr.2.trans htT) hα0.le
        have hfk2 : ‖fk k (t - r)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        calc Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2
            ≤ 1 * T ^ α * M ^ 2 := by gcongr
          _ = T ^ α * M ^ 2 := by ring
      exact hint_base.congr hB2_eq.symm
    have hAB_int : Integrable (fun r => A r * B r) μt := by
      have hmeas : AEStronglyMeasurable (fun r => Real.exp (-(a * r)) * ‖fk k (t - r)‖) μt :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
          (hrefl_meas k).norm
      have hint_base : Integrable (fun r => Real.exp (-(a * r)) * ‖fk k (t - r)‖) μt := by
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)) hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hfk_refl_bd] with r hr hbd
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        have he1 : Real.exp (-(a * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
        calc Real.exp (-(a * r)) * ‖fk k (t - r)‖ ≤ 1 * M := by gcongr
          _ = M := one_mul M
      exact hint_base.congr hAB_eq.symm
    have hcs := integral_cauchy_schwarz_nonneg hA0 hB0 hA2_int hB2_int hAB_int
    rw [integral_congr_ae hAB_eq, integral_congr_ae hA2_eq, integral_congr_ae hB2_eq] at hcs
    have hsq_le : ‖∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * fk k τ‖ ^ 2 ≤
        (∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ (-α)) *
        (∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
    -- Step 3: Bound first factor and absorb (1 + a)^2 * a^(α - 1) into second integral
    have hfac1 : ∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ (-α) ≤ a ^ (α - 1) * C1 :=
      integral_exp_neg_a_mul_rpow_le ha_pos hα0 hα1 ht0
    have hI2_nonneg : 0 ≤ ∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2 :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr.1.le _)) (sq_nonneg _))
    have hstep : (1 + a) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * fk k τ‖ ^ 2 ≤
        C1 * ∫ r in Ioc 0 t, ((1 + a) ^ 2 * a ^ (α - 1)) *
          (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) := by
      rw [integral_const_mul]
      calc (1 + a) ^ 2 * ‖∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * fk k τ‖ ^ 2
          ≤ (1 + a) ^ 2 * ((∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ (-α)) *
              (∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
        _ ≤ (1 + a) ^ 2 * ((a ^ (α - 1) * C1) *
              (∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2)) := by
            gcongr
        _ = C1 * (((1 + a) ^ 2 * a ^ (α - 1)) *
              ∫ r in Ioc 0 t, Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) := by ring
    -- Pointwise bound inside the integral
    have hpw_int : ∀ᵐ r ∂μt,
        ((1 + a) ^ 2 * a ^ (α - 1)) * (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) ≤
        8 * (r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_pos : 0 < r := hr.1
      have h1a_le : 1 + a ≤ 2 * a := by linarith
      have h1a_pos : 0 < 1 + a := by linarith
      have h1a_split : (1 + a) ^ 2 = (1 + a) ^ (2 - s') * (1 + a) ^ s' := by
        rw [← Real.rpow_add h1a_pos, sub_add_cancel, Real.rpow_two]
      have h1a_pow : (1 + a) ^ (2 - s') ≤ 4 * a ^ (2 - s') := by
        have h1 : (1 + a) ^ (2 - s') ≤ (2 * a) ^ (2 - s') :=
          Real.rpow_le_rpow h1a_pos.le h1a_le (by linarith)
        rw [Real.mul_rpow (by norm_num) ha_pos.le] at h1
        have h2 : (2 : ℝ) ^ (2 - s') ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_two] at h2
        have h24 : (2 : ℝ) ^ (2 - s') ≤ 4 := by linarith
        calc (1 + a) ^ (2 - s') ≤ (2 : ℝ) ^ (2 - s') * a ^ (2 - s') := h1
          _ ≤ 4 * a ^ (2 - s') := mul_le_mul_of_nonneg_right h24 (Real.rpow_nonneg ha_pos.le _)
      have ha_comb : a ^ (2 - s') * a ^ (α - 1) = a ^ p := by
        rw [← Real.rpow_add ha_pos]
        congr 1; dsimp [α, p]; ring
      have har_exp : a ^ p * Real.exp (-(a * r)) * r ^ α ≤ 2 * r ^ (s' - 1) := by
        have hrew : a ^ p * Real.exp (-(a * r)) * r ^ α =
            ((a * r) ^ p * Real.exp (-(a * r))) * r ^ (s' - 1) := by
          rw [Real.mul_rpow ha_pos.le hr_pos.le]
          have hr_exp : r ^ p * r ^ (s' - 1) = r ^ α := by
            rw [← Real.rpow_add hr_pos]
            congr 1; dsimp [α, p]; ring
          calc a ^ p * Real.exp (-(a * r)) * r ^ α
              = a ^ p * Real.exp (-(a * r)) * (r ^ p * r ^ (s' - 1)) := by rw [hr_exp]
            _ = a ^ p * r ^ p * Real.exp (-(a * r)) * r ^ (s' - 1) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right
          (rpow_mul_exp_neg_le_two hp0 hp2 (mul_nonneg ha_pos.le hr_pos.le))
          (Real.rpow_nonneg hr_pos.le _)
      calc ((1 + a) ^ 2 * a ^ (α - 1)) * (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2)
          = (1 + a) ^ (2 - s') * a ^ (α - 1) * Real.exp (-(a * r)) * r ^ α *
              ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by rw [h1a_split]; ring
        _ ≤ (4 * a ^ (2 - s')) * a ^ (α - 1) * Real.exp (-(a * r)) * r ^ α *
              ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by
            gcongr
        _ = 4 * (a ^ p * Real.exp (-(a * r)) * r ^ α) *
              ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by
            rw [← ha_comb]; ring
        _ ≤ 4 * (2 * r ^ (s' - 1)) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by
            gcongr
        _ = 8 * (r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2)) := by ring
    have hint_lhs : Integrable (fun r => ((1 + a) ^ 2 * a ^ (α - 1)) *
        (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2)) μt :=
      (hB2_int.congr hB2_eq).const_mul _
    have hint_rhs : Integrable (fun r => r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2)) μt := by
      have hrpow_int : Integrable (fun r : ℝ => r ^ (s' - 1)) μt :=
        (intervalIntegral.intervalIntegrable_rpow' (r := s' - 1) (a := 0) (b := t) (by linarith)).1
      have hmeas : AEStronglyMeasurable
          (fun r => r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2)) μt :=
        (measurable_id.pow_const _).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul ((hrefl_meas k).norm.pow 2))
      refine Integrable.mono' (hrpow_int.mul_const ((1 + a) ^ s' * M ^ 2)) hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hfk_refl_bd] with r hr hbd
      have hrp0 : 0 ≤ r ^ (s' - 1) := Real.rpow_nonneg hr.1.le _
      rw [Real.norm_of_nonneg (mul_nonneg hrp0
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)))]
      have hfk2 : ‖fk k (t - r)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      gcongr
    have hint_le : ∫ r in Ioc 0 t, ((1 + a) ^ 2 * a ^ (α - 1)) *
          (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) ≤
        8 * ∫ r in Ioc 0 t, r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by
      rw [← integral_const_mul]
      exact integral_mono_ae hint_lhs (hint_rhs.const_mul 8) hpw_int
    calc (1 + a) ^ 2 * ‖∫ τ in (0 : ℝ)..t, cexpR (-(a * (t - τ))) * fk k τ‖ ^ 2
        ≤ C1 * ∫ r in Ioc 0 t, ((1 + a) ^ 2 * a ^ (α - 1)) *
            (Real.exp (-(a * r)) * r ^ α * ‖fk k (t - r)‖ ^ 2) := hstep
      _ ≤ C1 * (8 * ∫ r in Ioc 0 t, r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le hC1
      _ = 8 * C1 * ∫ r in Ioc 0 t, r ^ (s' - 1) * ((1 + a) ^ s' * ‖fk k (t - r)‖ ^ 2) := by ring
  -- Combine k = 0 and k ≠ 0 in s_fin
  set s_nz : Finset ℤ := s_fin.erase 0
  have hsplit_sum : ∑ k ∈ s_fin, (weight 2 k) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤
      (T * M) ^ 2 + ∑ k ∈ s_nz, (weight 2 k) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 := by
    by_cases h0 : (0 : ℤ) ∈ s_fin
    · rw [← Finset.add_sum_erase s_fin _ h0]
      exact add_le_add (by simpa using hzero) le_rfl
    · have herase : s_nz = s_fin := Finset.erase_eq_of_notMem h0
      rw [herase]
      linarith [sq_nonneg (T * M)]
  have hsum_nz : ∑ k ∈ s_nz, (weight 2 k) ^ 2 *
        ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤
      8 * C1 * M ^ 2 * (T ^ s' / s') := by
    set μt := volume.restrict (Ioc (0 : ℝ) t)
    have hle1 : ∑ k ∈ s_nz, (weight 2 k) ^ 2 *
          ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤
        ∑ k ∈ s_nz, (8 * C1 * ∫ r in Ioc 0 t,
          r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2)) :=
      Finset.sum_le_sum fun k hk => hnonzero k (Finset.ne_of_mem_erase hk)
    rw [← Finset.mul_sum] at hle1
    have hint_k : ∀ k ∈ s_nz, Integrable
        (fun r => r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2)) μt := by
      intro k _
      have hrpow_int : Integrable (fun r : ℝ => r ^ (s' - 1)) μt :=
        (intervalIntegral.intervalIntegrable_rpow' (r := s' - 1) (a := 0) (b := t) (by linarith)).1
      have hmeas : AEStronglyMeasurable
          (fun r => r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2)) μt :=
        (measurable_id.pow_const _).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.mul ((hrefl_meas k).norm.pow 2))
      refine Integrable.mono' (hrpow_int.mul_const ((1 + (k : ℝ) ^ 2) ^ s' * M ^ 2)) hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hrefl_ae (hfk_bd k)] with r hr hbd
      have hrp0 : 0 ≤ r ^ (s' - 1) := Real.rpow_nonneg hr.1.le _
      rw [Real.norm_of_nonneg (mul_nonneg hrp0
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))]
      have hfk2 : ‖fk k (t - r)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      gcongr
    rw [← integral_finsetSum s_nz hint_k] at hle1
    have hsum_ae : ∀ᵐ r ∂μt,
        ∑ k ∈ s_nz, r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2) ≤
        r ^ (s' - 1) * M ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hrefl_ae (hfk_sum s_nz)] with r hr hsum
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.1.le _)
      calc ∑ k ∈ s_nz, (1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2
          ≤ ∑ k ∈ s_nz, (1 + (k : ℝ) ^ 2) ^ s * ‖fk k (t - r)‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1k : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le h1k hs'_le_s) (sq_nonneg _)
        _ ≤ M ^ 2 := hsum
    have hrpow_int : Integrable (fun r : ℝ => r ^ (s' - 1)) μt :=
      (intervalIntegral.intervalIntegrable_rpow' (r := s' - 1) (a := 0) (b := t) (by linarith)).1
    have hint_le : (∫ r in Ioc 0 t, ∑ k ∈ s_nz,
          r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2)) ≤
        ∫ r in Ioc 0 t, r ^ (s' - 1) * M ^ 2 :=
      integral_mono_ae (integrable_finsetSum s_nz hint_k) (hrpow_int.mul_const _) hsum_ae
    have hval : ∫ r in Ioc 0 t, r ^ (s' - 1) * M ^ 2 = M ^ 2 * (t ^ s' / s') := by
      rw [integral_mul_const, ← intervalIntegral.integral_of_le ht0,
          integral_rpow (Or.inl (by linarith))]
      have hpos : s' - 1 + 1 = s' := by ring
      rw [hpos, Real.zero_rpow hs'_pos.ne', sub_zero, mul_comm]
    have ht_le_T : t ^ s' / s' ≤ T ^ s' / s' :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ht0 htT hs'_pos.le) hs'_pos.le
    calc ∑ k ∈ s_nz, (weight 2 k) ^ 2 *
            ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2
        ≤ 8 * C1 * ∫ r in Ioc 0 t, ∑ k ∈ s_nz,
            r ^ (s' - 1) * ((1 + (k : ℝ) ^ 2) ^ s' * ‖fk k (t - r)‖ ^ 2) := hle1
      _ ≤ 8 * C1 * (M ^ 2 * (t ^ s' / s')) := by
          rw [← hval]
          exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ 8 * C1 * (M ^ 2 * (T ^ s' / s')) := by gcongr
      _ = 8 * C1 * M ^ 2 * (T ^ s' / s') := by ring
  linarith

/-! ### Part 6: Assemble the H² CoeffSpace function and verify MemLp ⊤ -/

private lemma continuous_lp_single (k : ℤ) :
    Continuous (fun z : ℂ => lp.single (E := fun _ : ℤ => ℂ) 2 k z) := by
  refine Isometry.continuous ?_
  intro x y
  rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
  have hsub : lp.single (E := fun _ : ℤ => ℂ) 2 k x - lp.single 2 k y =
      lp.single (E := fun _ : ℤ => ℂ) 2 k (x - y) := by
    ext j
    by_cases h : j = k
    · subst h; simp [lp.coeFn_single]
    · simp [lp.coeFn_single]
  rw [hsub, enorm_eq_nnnorm, enorm_eq_nnnorm]
  congr 1
  ext
  exact lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) k (x - y)

private lemma main_proof : type_of% @OMA.S_mo_103541.main := by
  intro T s hT hs g hg_per hg_smooth u f hheat hf_sob
  -- Extract Vf and uniform bound M from InftySobolev T s f
  obtain ⟨Vf, hVf_mem, hVf_eq⟩ := hf_sob
  set M : ℝ := (eLpNormEssSup Vf (timeMeasure T)).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hVf_ne_top : eLpNormEssSup Vf (timeMeasure T) ≠ ⊤ := by
    have hlt := hVf_mem.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt
    exact hlt.ne
  have hVf_bd : ∀ᵐ t ∂timeMeasure T, ‖Vf t‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := Vf) (μ := timeMeasure T)] with t ht
    have h1 := ENNReal.toReal_mono hVf_ne_top ht
    simpa [M] using h1
  -- Coordinate functions fk, gk
  set fk : ℤ → ℝ → ℂ := fun k t => coeff (f t) k
  set gk : ℤ → ℂ := fun k => pairing g (mode k)
  -- Measurability and bounds of fk k from Vf
  have hcoord_cont : ∀ k : ℤ, Continuous (fun v : CoeffSpace => v k) := fun k => by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun w hw => ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (w - v) k
    simpa using hle.trans_lt hw
  have hfk_meas : ∀ k : ℤ, AEStronglyMeasurable (fk k) (timeMeasure T) := fun k => by
    have hVm : AEStronglyMeasurable (fun t => (weight s k)⁻¹ • Vf t k) (timeMeasure T) :=
      ((hcoord_cont k).comp_aestronglyMeasurable hVf_mem.aestronglyMeasurable).const_smul (weight s k)⁻¹
    refine hVm.congr ?_
    filter_upwards [hVf_eq] with t ht
    have hwk : 0 < weight s k := by unfold weight; positivity
    rw [ht k, inv_smul_smul₀ hwk.ne']
  have hfk_bd : ∀ k : ℤ, ∀ᵐ t ∂timeMeasure T, ‖fk k t‖ ≤ M := fun k => by
    filter_upwards [hVf_eq, hVf_bd] with t ht hbd
    have hwk_ge1 : 1 ≤ weight s k := by
      unfold weight
      exact Real.one_le_rpow (by nlinarith [sq_nonneg (k : ℝ)]) (by positivity)
    have h1 : ‖Vf t k‖ ≤ ‖Vf t‖ := lp.norm_apply_le_norm (by norm_num) (Vf t) k
    rw [ht k, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith [norm_nonneg (fk k t)]
  have hfk_sum : ∀ s_fin : Finset ℤ, ∀ᵐ t ∂timeMeasure T,
      ∑ k ∈ s_fin, (1 + (k : ℝ) ^ 2) ^ s * ‖fk k t‖ ^ 2 ≤ M ^ 2 := fun s_fin => by
    filter_upwards [hVf_eq, hVf_bd] with t ht hbd
    have hterm : ∀ k : ℤ, (1 + (k : ℝ) ^ 2) ^ s * ‖fk k t‖ ^ 2 = ‖Vf t k‖ ^ (2 : ℝ) := fun k => by
      rw [ht k, norm_smul, Real.norm_of_nonneg (by unfold weight; positivity), Real.rpow_two, mul_pow]
      congr 1
      unfold weight
      rw [← Real.rpow_two ((1 + (k : ℝ) ^ 2) ^ (s / 2)), ← Real.rpow_mul (by positivity)]
      congr 1; ring
    simp_rw [hterm]
    have hsum_le : ∑ k ∈ s_fin, ‖Vf t k‖ ^ (2 : ℝ) ≤ ‖Vf t‖ ^ (2 : ℝ) := by
      have hhas := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Vf t)
      simp only [ENNReal.toReal_ofNat] at hhas
      exact hhas.summable.sum_le_tsum s_fin (fun k _ => by positivity) |>.trans_eq hhas.tsum_eq
    rw [Real.rpow_two] at hsum_le
    exact hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
  -- Mode-by-mode Duhamel identity: coeff (u t) k = yk k t a.e. on [0, T]
  set f_ext : ℤ → ℝ → ℂ := fun k => Set.indicator (Icc 0 T) (fk k)
  have hf_ext_int : ∀ k : ℤ, Integrable (f_ext k) volume := fun k => by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono' (hfk_meas k) (hfk_bd k)
  set yk : ℤ → ℝ → ℂ := fun k t =>
    cexpR (-((k : ℝ) ^ 2 * t)) * gk k +
      cexpR (-((k : ℝ) ^ 2 * t)) *
        ∫ τ in (0 : ℝ)..t, cexpR ((k : ℝ) ^ 2 * τ) * f_ext k τ
  have hyk_cont : ∀ k : ℤ, Continuous (yk k) := fun k => by
    have h1 : Continuous (fun t : ℝ => cexpR (-((k : ℝ) ^ 2 * t))) :=
      continuous_cexpR.comp (continuous_const.mul continuous_id).neg
    have h2 : Continuous (fun t : ℝ =>
        ∫ τ in (0 : ℝ)..t, cexpR ((k : ℝ) ^ 2 * τ) * f_ext k τ) := by
      refine intervalIntegral.continuous_primitive (fun u v => ?_) 0
      have hce : Continuous (fun τ : ℝ => cexpR ((k : ℝ) ^ 2 * τ)) :=
        continuous_cexpR.comp (continuous_const.mul continuous_id)
      exact ((hf_ext_int k).intervalIntegrable).continuousOn_mul hce.continuousOn
    exact (h1.mul continuous_const).add (h1.mul h2)
  have hyk_eq : ∀ k : ℤ, ∀ t ∈ Icc 0 T,
      yk k t = cexpR (-((k : ℝ) ^ 2 * t)) * gk k +
        ∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ := by
    intro k t ht
    dsimp only [yk]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with τ hτ
    rw [uIoc_of_le ht.1] at hτ
    have hmem : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    simp only [f_ext, Set.indicator_of_mem hmem]
    rw [← mul_assoc, cexpR_add]
    congr 2; ring
  have hcoeff_ae_k : ∀ k : ℤ, ∀ᵐ t ∂timeMeasure T, coeff (u t) k = yk k t := by
    intro k
    obtain ⟨hrhs_int, hrhs_ae⟩ := hheat (mode k) (mode_periodic k) (mode_contDiff k)
    set rhs_k : ℝ → ℂ := fun t => -((k : ℂ) ^ 2) * coeff (u t) k + fk k t
    have hrhs_eq : (fun t => pairing (angular (u t)) (deriv (deriv (mode k))) +
        pairing (angular (f t)) (mode k)) = rhs_k := by
      ext t
      rw [pairing_angular_deriv_deriv_mode, pairing_angular_mode]
    rw [hrhs_eq] at hrhs_int hrhs_ae
    set w : ℝ → ℂ := fun t => gk k + ∫ τ in (0 : ℝ)..t, rhs_k τ
    have hw_ae : ∀ᵐ t ∂timeMeasure T, coeff (u t) k = w t := by
      filter_upwards [hrhs_ae] with t ht
      rwa [pairing_angular_mode] at ht
    have hw_cont : ContinuousOn w (Icc 0 T) := by
      refine continuousOn_const.add ?_
      have hrhs_on : IntegrableOn rhs_k (uIcc 0 T) volume := by
        rw [uIcc_of_le hT]
        exact hrhs_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
      have hprim := intervalIntegral.continuousOn_primitive_interval hrhs_on
      rwa [uIcc_of_le hT] at hprim
    have hw_volt : ∀ t ∈ Icc 0 T,
        w t = gk k + ∫ τ in (0 : ℝ)..t, (-((k : ℂ) ^ 2) * w τ + fk k τ) := by
      intro t ht
      dsimp only [w]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hsub : Ioc 0 t ⊆ Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
      have hae_t : ∀ᵐ τ ∂volume, τ ∈ Ioc 0 t → coeff (u τ) k = w τ :=
        (ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset hsub hw_ae)
      filter_upwards [hae_t] with τ hτ hmem
      rw [uIoc_of_le ht.1] at hmem
      dsimp only [rhs_k]
      rw [hτ hmem]
    have hsol := volterra_duhamel_solution hT k (gk k) (hfk_meas k) hM0 (hfk_bd k) hw_cont hw_volt
    filter_upwards [hw_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
    rw [ht, hsol t hmem, hyk_eq k t hmem]
  -- Uniform H² bound for yk
  obtain ⟨Cg, hCg0, hCg⟩ := summable_initial_h2 hg_per hg_smooth
  obtain ⟨Cf, hCf0, hCf⟩ := forcing_h2_bound hT hs hM0 hfk_meas hfk_bd hfk_sum
  set B2 : ℝ := 2 * (Cg + Cf)
  have hB2_0 : 0 ≤ B2 := by positivity
  have hsum_yk : ∀ t ∈ Icc 0 T, ∀ s_fin : Finset ℤ,
      ∑ k ∈ s_fin, ‖weight 2 k • yk k t‖ ^ (2 : ℝ) ≤ B2 := by
    intro t ht s_fin
    have hpt : ∀ k : ℤ, ‖weight 2 k • yk k t‖ ^ (2 : ℝ) ≤
        2 * ((weight 2 k) ^ 2 * ‖gk k‖ ^ 2) +
        2 * ((weight 2 k) ^ 2 *
          ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2) := by
      intro k
      rw [Real.rpow_two, norm_smul, Real.norm_of_nonneg (by unfold weight; positivity), mul_pow,
          hyk_eq k t ht]
      have htri : ‖cexpR (-((k : ℝ) ^ 2 * t)) * gk k +
            ∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ≤
          ‖gk k‖ + ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_mul, norm_cexpR]
        have he1 : Real.exp (-((k : ℝ) ^ 2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (k : ℝ), ht.1])
        calc Real.exp (-((k : ℝ) ^ 2 * t)) * ‖gk k‖ ≤ 1 * ‖gk k‖ :=
              mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
          _ = ‖gk k‖ := one_mul _
      have hsq : ‖cexpR (-((k : ℝ) ^ 2 * t)) * gk k +
            ∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 ≤
          2 * ‖gk k‖ ^ 2 +
          2 * ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖gk k‖ -
          ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖)]
      have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (weight 2 k))
      linarith
    calc ∑ k ∈ s_fin, ‖weight 2 k • yk k t‖ ^ (2 : ℝ)
        ≤ ∑ k ∈ s_fin, (2 * ((weight 2 k) ^ 2 * ‖gk k‖ ^ 2) +
            2 * ((weight 2 k) ^ 2 *
              ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = 2 * (∑ k ∈ s_fin, (weight 2 k) ^ 2 * ‖gk k‖ ^ 2) +
          2 * (∑ k ∈ s_fin, (weight 2 k) ^ 2 *
            ‖∫ τ in (0 : ℝ)..t, cexpR (-((k : ℝ) ^ 2 * (t - τ))) * fk k τ‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * Cg + 2 * Cf := by linarith [hCg s_fin, hCf t ht s_fin]
      _ = B2 := by ring
  -- Construct U : ℝ → CoeffSpace
  have hmemU : ∀ t ∈ Icc 0 T, Memℓp (fun k : ℤ => weight 2 k • yk k t) 2 := fun t ht =>
    memℓp_gen' (by simpa only [ENNReal.toReal_ofNat] using hsum_yk t ht)
  let U : ℝ → CoeffSpace := fun t =>
    if ht : t ∈ Icc 0 T then ⟨fun k => weight 2 k • yk k t, hmemU t ht⟩ else 0
  have hU_apply : ∀ t (ht : t ∈ Icc 0 T) (k : ℤ), U t k = weight 2 k • yk k t := by
    intro t ht k
    dsimp only [U]
    rw [dif_pos ht]
  -- Uniform norm bound on [0, T]
  have hU_bd : ∀ᵐ t ∂timeMeasure T, ‖U t‖ ≤ Real.sqrt B2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hsq : ‖U t‖ ^ 2 ≤ B2 := by
      have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (U t)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
      rw [hnorm]
      simp_rw [hU_apply t ht]
      have hsumm : Summable (fun k : ℤ => ‖weight 2 k • yk k t‖ ^ (2 : ℝ)) := by
        simpa only [ENNReal.toReal_ofNat] using (hmemU t ht).summable (by norm_num)
      have hsumm2 : Summable (fun k : ℤ => ‖weight 2 k • yk k t‖ ^ 2) := by
        simpa only [Real.rpow_two] using hsumm
      exact hsumm2.tsum_le_of_sum_le fun s_fin => by
        simpa only [Real.rpow_two] using hsum_yk t ht s_fin
    exact (Real.le_sqrt_of_sq_le hsq)
  -- Measurability of U via finite truncations U_N
  let UN : ℕ → ℝ → CoeffSpace := fun N t =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N, lp.single 2 k (weight 2 k • yk k t)
  have hUN_cont : ∀ N : ℕ, Continuous (UN N) := fun N => by
    refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_lp_single k).comp ((hyk_cont k).const_smul (weight 2 k))
  have hUN_tendsto : ∀ᵐ t ∂timeMeasure T, Tendsto (fun N => UN N t) atTop (𝓝 (U t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas : HasSum (fun k : ℤ => ‖U t k‖ ^ 2) (‖U t‖ ^ 2) := by
      have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (U t)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    have hhas_tend : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, ‖U t k‖ ^ 2) atTop (𝓝 (‖U t‖ ^ 2)) := hhas
    rw [Metric.tendsto_atTop] at hhas_tend
    obtain ⟨s₀, hs₀⟩ := hhas_tend (ε ^ 2) (sq_pos_of_pos hε)
    set N₀ : ℕ := s₀.sup (fun k => k.natAbs)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hsub : s₀ ⊆ Finset.Icc (-(N : ℤ)) N := by
      intro k hk
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
      have h1 : -(N : ℤ) ≤ k := by omega
      have h2 : k ≤ (N : ℤ) := by omega
      exact ⟨h1, h2⟩
    have hdiff_coord : ∀ k : ℤ, (UN N t - U t) k =
        if k ∈ Finset.Icc (-(N : ℤ)) N then 0 else -(U t k) := by
      intro k
      have hsum_eval : (UN N t) k =
          if k ∈ Finset.Icc (-(N : ℤ)) N then weight 2 k • yk k t else 0 := by
        dsimp [UN]
        have hlin : ∀ (s : Finset ℤ) (g : ℤ → CoeffSpace),
            (∑ j ∈ s, g j) k = ∑ j ∈ s, (g j) k := by
          intro s g
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
        rw [hlin]
        simp only [lp.coeFn_single]
        by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hnk; exact absurd hk hnk
        · rw [if_neg hk, Finset.sum_eq_zero]
          intro j hj
          have hjk : k ≠ j := fun h => hk (h ▸ hj)
          simp [hjk]
      change (UN N t) k - (U t) k = _
      rw [hsum_eval]
      have hUtk : U t k = weight 2 k • yk k t := hU_apply t ht k
      by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N <;> simp [hk, hUtk]
    have hnorm_sq : ‖UN N t - U t‖ ^ 2 =
        ‖U t‖ ^ 2 - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ‖U t k‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (UN N t - U t)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
      rw [h1]
      have hsumm_U : Summable (fun k : ℤ => ‖U t k‖ ^ 2) := hhas.summable
      have htsum_eq : ∑' k : ℤ, ‖(UN N t - U t) k‖ ^ 2 =
          ∑' k : ℤ, (if k ∈ Finset.Icc (-(N : ℤ)) N then (0 : ℝ) else ‖U t k‖ ^ 2) := by
        congr 1; ext k
        rw [hdiff_coord k]
        split_ifs <;> simp
      rw [htsum_eq]
      set F : Finset ℤ := Finset.Icc (-(N : ℤ)) N
      set fin_fn : ℤ → ℝ := fun k => if k ∈ F then ‖U t k‖ ^ 2 else 0
      set fout_fn : ℤ → ℝ := fun k => if k ∈ F then 0 else ‖U t k‖ ^ 2
      have hsum_in : Summable fin_fn :=
        summable_of_ne_finset_zero (s := F) fun k hk => by simp [fin_fn, hk]
      have hsum_out : Summable fout_fn :=
        hsumm_U.of_nonneg_of_le (fun k => by dsimp [fout_fn]; split_ifs <;> positivity)
          (fun k => by dsimp [fout_fn]; split_ifs <;> [exact sq_nonneg _; exact le_rfl])
      have htsum_in : ∑' k : ℤ, fin_fn k = ∑ k ∈ F, ‖U t k‖ ^ 2 := by
        rw [tsum_eq_sum (s := F) (fun k hk => by simp [fin_fn, hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [fin_fn, hk]
      have hadd_fn : (fun k : ℤ => fin_fn k + fout_fn k) = fun k => ‖U t k‖ ^ 2 := by
        ext k; dsimp [fin_fn, fout_fn]; split_ifs <;> simp
      have hadd := hsum_in.tsum_add hsum_out
      rw [hadd_fn, htsum_in, hhas.tsum_eq] at hadd
      change ∑' k : ℤ, fout_fn k = ‖U t‖ ^ 2 - ∑ k ∈ F, ‖U t k‖ ^ 2
      linarith
    have hlt := hs₀ (Finset.Icc (-(N : ℤ)) N) hsub
    rw [Real.dist_eq, abs_lt] at hlt
    have hsq_lt : ‖UN N t - U t‖ ^ 2 < ε ^ 2 := by linarith [hnorm_sq, hlt.1]
    nlinarith [norm_nonneg (UN N t - U t)]
  have hU_meas : AEStronglyMeasurable U (timeMeasure T) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (hUN_cont N).aestronglyMeasurable) hUN_tendsto
  refine ⟨U, memLp_top_of_bound hU_meas (Real.sqrt B2) hU_bd, ?_⟩
  have hcoeff_all : ∀ᵐ t ∂timeMeasure T, ∀ k : ℤ, coeff (u t) k = yk k t :=
    ae_all_iff.mpr hcoeff_ae_k
  filter_upwards [hcoeff_all, ae_restrict_mem measurableSet_Icc] with t ht hmem k
  rw [ht k]
  exact hU_apply t hmem k

end MO103541Proof

theorem OMA.solution : type_of% @OMA.S_mo_103541.main :=
  MO103541Proof.main_proof
