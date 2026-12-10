import OMAStatements.S_mo_487088

-- Crux: For every ρ : ℂ with ρ.re = 1 / 2 and every C : ℝ with 0 ≤ C,
-- if there exists N : ℕ such that for every n : ℕ with N ≤ n,
-- ‖twistedSum ρ n‖ ≤ C * Real.log n, then for every z : ℂ with 0 < z.re and ρ + z ≠ 1,
-- riemannZeta (ρ + z) * (z * mellin (fun x : ℝ => twistedSum ρ ⌊x⌋₊) (-z)) = 1.

open Filter Finset MeasureTheory Topology Complex Asymptotics
open scoped BigOperators
open OMA.S_mo_487088 (twistedSum)

noncomputable section

private def mob (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)

private def coeff (ρ : ℂ) (n : ℕ) : ℂ := mob n / (n : ℂ) ^ ρ

private def step (ρ : ℂ) (x : ℝ) : ℂ := twistedSum ρ ⌊x⌋₊

private def transform (ρ z : ℂ) : ℂ := z * mellin (step ρ) (-z)

private lemma step_small (ρ : ℂ) {x : ℝ} (hx : x < 1) : step ρ x = 0 := by
  have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [step, hfloor, twistedSum]

private lemma step_loc (ρ : ℂ) : LocallyIntegrableOn (step ρ) (Set.Ioi 0) := by
  have h : LocallyIntegrableOn (step ρ) (Set.Ici (0 : ℝ)) := by
    unfold step twistedSum
    simpa [coeff, mob] using
      (locallyIntegrableOn_mul_sum_Icc (coeff ρ) (m := 1) (a := 0) le_rfl
        (locallyIntegrableOn_const (1 : ℂ)))
  exact h.mono_set Set.Ioi_subset_Ici_self

private lemma step_growth {ρ : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ C * Real.log n) :
    step ρ =O[atTop] Real.log := by
  refine IsBigO.of_bound C ?_
  filter_upwards [tendsto_nat_floor_atTop.eventually hb, eventually_ge_atTop (1 : ℝ)] with x h hx
  rw [Real.norm_of_nonneg (Real.log_nonneg hx)]
  have hf : (1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hf' : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hf)
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log hf' (Nat.floor_le (zero_le_one.trans hx))) hC)

private lemma mellin_step {ρ z : ℂ} :
    mellin (step ρ) (-z) = ∫ x in Set.Ioi (1 : ℝ), step ρ x * (x : ℂ) ^ (-(z + 1)) := by
  have hi : Set.indicator (Set.Ici (1 : ℝ)) (step ρ) = step ρ := by
    funext x
    by_cases hx : 1 ≤ x
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (1 : ℝ) from hx), step_small ρ (lt_of_not_ge hx)]
  unfold mellin
  rw [← hi, ← Set.indicator_smul, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_left.mpr (show Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 from fun _ hx => Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp hx))),
    integral_Ici_eq_integral_Ioi]
  simp only [smul_eq_mul, hi, neg_add', mul_comm]

private lemma transform_diff {ρ : ℂ} (hg : step ρ =O[atTop] Real.log) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (transform ρ) z := by
  have ht : step ρ =O[atTop] (fun x : ℝ => x ^ (-(-(z.re / 2)))) :=
    hg.trans (isLittleO_log_rpow_atTop (by linarith : 0 < -(-(z.re / 2)))).isBigO
  have hb : step ρ =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-( -z.re - 1))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [step_small ρ hx.2]
  have hd : DifferentiableAt ℂ (mellin (step ρ)) (-z) :=
    mellin_differentiableAt_of_isBigO_rpow (step_loc ρ) ht (by simp; linarith)
      hb (by simp)
  exact differentiableAt_id.mul (hd.comp z differentiableAt_id.neg)

private lemma coeff_shift (ρ z : ℂ) :
    LSeries.term (coeff ρ) z = LSeries.term mob (ρ + z) := by
  funext n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [LSeries.term, hn, if_false, coeff, Complex.cpow_add _ _ hn', div_div]

private lemma transform_right {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ C * Real.log n)
    {z : ℂ} (hz : 1 < (ρ + z).re) :
    riemannZeta (ρ + z) * transform ρ z = 1 := by
  have hz' : (1 / 2 : ℝ) < z.re := by rw [add_re, hρ] at hz; linarith
  have hm : LSeriesSummable mob (ρ + z) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz
  have hs : LSeriesSummable (coeff ρ) z := by
    unfold LSeriesSummable at hm ⊢
    rwa [coeff_shift]
  have hO : (fun n => ∑ k ∈ Finset.Icc 1 n, coeff ρ k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) := by
    obtain ⟨C, hC, hb⟩ := hb
    have hlog : Real.log =O[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
      (isLittleO_log_rpow_atTop (by norm_num)).isBigO
    refine (IsBigO.of_bound C ?_).trans (hlog.comp_tendsto tendsto_natCast_atTop_atTop)
    filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hnn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    simpa [coeff, mob, twistedSum, Real.norm_of_nonneg (Real.log_nonneg hnn)] using hn
  have hL := LSeries_eq_mul_integral (coeff ρ) (by norm_num : (0 : ℝ) ≤ 1 / 2) hz' hs hO
  have hEq : LSeries (coeff ρ) z = LSeries mob (ρ + z) := by
    simp only [LSeries, coeff_shift]
  have hT : transform ρ z = LSeries mob (ρ + z) := by
    rw [← hEq, hL, transform, mellin_step]
    rfl
  rw [hT, ← LSeries_one_eq_riemannZeta hz]
  exact LSeries_one_mul_Lseries_moebius hz

private def regularZeta (s : ℂ) : ℂ :=
  ((s - 1) * completedRiemannZeta₀ s - (s - 1) / s + 1) * (Gammaℝ s)⁻¹

private lemma regularZeta_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ regularZeta s := by
  have hid : DifferentiableAt ℂ (fun s : ℂ => s - 1) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  exact (((hid.mul differentiable_completedZeta₀.differentiableAt).sub
    (hid.div differentiableAt_id (ne_zero_of_re_pos hs))).add (differentiableAt_const 1)).mul
    differentiable_Gammaℝ_inv.differentiableAt

private lemma regularZeta_eq {s : ℂ} (hs : s ≠ 0) (h1 : s ≠ 1) :
    regularZeta s = (s - 1) * riemannZeta s := by
  rw [regularZeta, riemannZeta_def_of_ne_zero hs, completedRiemannZeta_eq]
  have hd : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [div_eq_mul_inv (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)), ← mul_assoc]
  congr 1
  field_simp
  ring

private lemma continuation {ρ : ℂ} (hρ : ρ.re = 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ C * Real.log n)
    {z : ℂ} (hz : 0 < z.re) (hz1 : ρ + z ≠ 1) :
    riemannZeta (ρ + z) * transform ρ z = 1 := by
  let U : Set ℂ := {w | 0 < w.re}
  have ou : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  let F : ℂ → ℂ := fun w => regularZeta (ρ + w) * transform ρ w
  let G : ℂ → ℂ := fun w => ρ + w - 1
  have hf : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) ou
    have hw' : 0 < w.re := hw
    have hp : 0 < (ρ + w).re := by rw [add_re, hρ]; linarith
    exact (((regularZeta_diff hp).comp w ((differentiableAt_const ρ).add differentiableAt_id)).mul
      (transform_diff (step_growth hC hb) hw')).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ ou
    unfold G
    fun_prop
  have hmem : (2 : ℂ) ∈ U := by change 0 < (2 : ℂ).re; norm_num
  have hfar : ∀ᶠ w : ℂ in 𝓝 2, 1 < (ρ + w).re := by
    have ho : IsOpen {w : ℂ | 1 < (ρ + w).re} :=
      isOpen_lt continuous_const (continuous_re.comp (continuous_const.add continuous_id))
    apply ho.mem_nhds
    change 1 < (ρ + 2).re
    rw [add_re, hρ]
    norm_num
  have heq : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [hfar] with w hw
    have hp : 0 < (ρ + w).re := zero_lt_one.trans hw
    change regularZeta (ρ + w) * transform ρ w = ρ + w - 1
    rw [regularZeta_eq (ne_zero_of_re_pos hp) (fun he => by norm_num [he] at hw), mul_assoc,
      transform_right hρ ⟨C, hC, hb⟩ hw, mul_one]
  have hh := hf.eqOn_of_preconnected_of_eventuallyEq hg hc hmem heq hz
  have hp : 0 < (ρ + z).re := by rw [add_re, hρ]; linarith
  change regularZeta (ρ + z) * transform ρ z = ρ + z - 1 at hh
  rw [regularZeta_eq (ne_zero_of_re_pos hp) hz1, mul_assoc] at hh
  exact mul_left_cancel₀ (sub_ne_zero.mpr hz1) (hh.trans (mul_one _).symm)

private lemma rh_of_right (hn : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hs htr h1
  apply le_antisymm
  · exact le_of_not_gt (fun h => hn s h h1 hs)
  · by_contra! h
    have h0 : s ≠ 0 := by intro he; norm_num [he, riemannZeta_zero] at hs
    have hs2 : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
      intro n he
      cases n with
      | zero => exact h0 (by simpa using he)
      | succ n =>
        apply htr
        refine ⟨n, ?_⟩
        push_cast at he
        linear_combination 2 * he
    have hga : Gammaℝ s ≠ 0 := by
      rw [Gammaℝ_def]
      exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
        (Complex.Gamma_ne_zero hs2)
    have hc : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hs
      exact hs.resolve_right hga
    have hr : (1 / 2 : ℝ) < (1 - s).re := by rw [sub_re, one_re]; linarith
    have h10 : (1 : ℂ) - s ≠ 1 := by intro he; apply h0; linear_combination -he
    apply hn (1 - s) hr h10
    rw [riemannZeta_def_of_ne_zero (ne_zero_of_re_pos (by linarith)), completedRiemannZeta_one_sub,
      hc, zero_div]

private lemma real_error_bound {ρ L : ℂ} {e : ℝ} (he : 0 ≤ e)
    (hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n - L * (Real.log n : ℂ)‖ ≤ e * Real.log n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
      ‖step ρ x - L * (Real.log x : ℂ)‖ ≤ e * Real.log x + K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let B : ℝ := ∑ n ∈ Finset.Icc 0 N, ‖twistedSum ρ n - L * (Real.log n : ℂ)‖
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨B + ‖L‖ * Real.log 2, add_nonneg hB (mul_nonneg (norm_nonneg _) (Real.log_nonneg (by norm_num))), ?_⟩
  intro x hx
  let n : ℕ := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hxle : x ≤ 2 * (n : ℝ) := by
    have hh : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hl : Real.log n ≤ Real.log x := Real.log_le_log hn0 hnle
  have hlu : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    exact Real.log_le_log (zero_lt_one.trans_le hx) hxle
  have hnb : ‖twistedSum ρ n - L * (Real.log n : ℂ)‖ ≤ e * Real.log n + B := by
    by_cases hnN : N ≤ n
    · exact (hN n hnN).trans (le_add_of_nonneg_right hB)
    · exact (single_le_sum (f := fun j : ℕ => ‖twistedSum ρ j - L * (Real.log j : ℂ)‖)
        (fun _ _ => norm_nonneg _) (mem_Icc.mpr ⟨Nat.zero_le _, le_of_not_ge hnN⟩)).trans
        (le_add_of_nonneg_left (mul_nonneg he (Real.log_nonneg hn')))
  calc
    _ = ‖(twistedSum ρ n - L * (Real.log n : ℂ)) + L * ((Real.log n - Real.log x : ℝ) : ℂ)‖ := by
      push_cast
      change ‖twistedSum ρ n - L * (Real.log x : ℂ)‖ = _
      congr 1
      ring
    _ ≤ ‖twistedSum ρ n - L * (Real.log n : ℂ)‖ + ‖L‖ * (Real.log x - Real.log n) := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hl),
        neg_sub] using norm_add_le (twistedSum ρ n - L * (Real.log n : ℂ))
          (L * ((Real.log n - Real.log x : ℝ) : ℂ))
    _ ≤ e * Real.log x + (B + ‖L‖ * Real.log 2) := by
      have h₁ := mul_le_mul_of_nonneg_left hl he
      have h₂ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith : Real.log x ≤ Real.log 2 + Real.log n)) (norm_nonneg L)
      linarith

private lemma log_kernel {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => Real.log x * x ^ (-t - 1)) (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), Real.log x * x ^ (-t - 1)) = 1 / t ^ 2 := by
  let F : ℝ → ℝ := fun x => -(t * Real.log x + 1) * x ^ (-t) / t ^ 2
  have hd (x : ℝ) (hx : x ∈ Set.Ici (1 : ℝ)) :
      HasDerivAt F (Real.log x * x ^ (-t - 1)) x := by
    have hp : 0 < x := zero_lt_one.trans_le (Set.mem_Ici.mp hx)
    have he : x ^ (-t) = x ^ (-t - 1) * x := by
      calc
        _ = x ^ ((-t - 1) + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add hp, Real.rpow_one]
    have h' := ((((Real.hasDerivAt_log hp.ne').const_mul t).add_const 1).neg.mul
      (Real.hasDerivAt_rpow_const (p := -t) (Or.inl hp.ne'))).div_const (t ^ 2)
    have heq : (-(t * x⁻¹) * x ^ (-t) + -(t * Real.log x + 1) * (-t * x ^ (-t - 1))) / t ^ 2 =
        Real.log x * x ^ (-t - 1) := by
      rw [he]
      field_simp [hp.ne', ht.ne']
      ring
    exact heq ▸ h'
  have hn (x : ℝ) (hx : x ∈ Set.Ioi (1 : ℝ)) : 0 ≤ Real.log x * x ^ (-t - 1) := by
    have hx' : 1 < x := hx
    exact mul_nonneg (Real.log_nonneg hx'.le) (Real.rpow_nonneg (zero_lt_one.trans hx').le _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_atTop ht).tendsto_div_nhds_zero
    have hp := tendsto_rpow_neg_atTop ht
    have h := (((tendsto_const_nhds (x := t)).mul hl).add hp).neg.div_const (t ^ 2)
    simp only [mul_zero, add_zero, neg_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [F, Real.rpow_neg hx.le, div_eq_mul_inv]
    ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hlim]
  simp [F, Real.log_one, Real.one_rpow, neg_div]

private lemma one_kernel {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => x ^ (-t - 1)) (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), x ^ (-t - 1)) = 1 / t := by
  have ht' : -t - 1 < -1 := by linarith
  refine ⟨integrableOn_Ioi_rpow_of_lt ht' zero_lt_one, ?_⟩
  rw [integral_Ioi_rpow_of_lt ht' zero_lt_one, sub_add_cancel, Real.one_rpow, neg_div_neg_eq]

private lemma abel_bound {ρ L : ℂ} {e K : ℝ}
    (hb : ∀ x : ℝ, 1 ≤ x → ‖step ρ x - L * (Real.log x : ℂ)‖ ≤ e * Real.log x + K)
    {t : ℝ} (ht : 0 < t) : ‖(t : ℂ) * transform ρ t - L‖ ≤ e + K * t := by
  let V : Set ℝ := Set.Ioi 1
  let W : ℝ → ℝ := fun x => x ^ (-t - 1)
  let R : ℝ → ℂ := fun x => (step ρ x - L * (Real.log x : ℂ)) * (W x : ℂ)
  let P : ℝ → ℂ := fun x => L * ((Real.log x * W x : ℝ) : ℂ)
  obtain ⟨hw, hwI⟩ := one_kernel ht
  obtain ⟨hl, hlI⟩ := log_kernel ht
  have hP : IntegrableOn P V := hl.ofReal.const_mul L
  have hPI : (∫ x in V, P x) = L * ((1 / t ^ 2 : ℝ) : ℂ) := by
    rw [show P = (fun x => L * ((Real.log x * W x : ℝ) : ℂ)) from rfl,
      integral_const_mul, integral_complex_ofReal, hlI]
  have hb' (x : ℝ) (hx : x ∈ V) : ‖R x‖ ≤ e * (Real.log x * W x) + K * W x := by
    have hx' : 1 < x := hx
    have hw' : 0 ≤ W x := Real.rpow_nonneg (zero_lt_one.trans hx').le _
    change ‖(step ρ x - L * (Real.log x : ℂ)) * (W x : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw', ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx'.le) hw'
  have hB : IntegrableOn (fun x => e * (Real.log x * W x) + K * W x) V :=
    (hl.const_mul e).add (hw.const_mul K)
  have hB' : ∀ᵐ x ∂volume.restrict V, ‖R x‖ ≤ e * (Real.log x * W x) + K * W x :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hb')
  have hR : IntegrableOn R V := by
    have hstep := ((step_loc ρ).mono_set (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))).aestronglyMeasurable
    have hp : AEStronglyMeasurable (fun x : ℝ => L * (Real.log x : ℂ)) (volume.restrict V) :=
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp Real.measurable_log))).aestronglyMeasurable
    have hw' : AEStronglyMeasurable (fun x : ℝ => (W x : ℂ)) (volume.restrict V) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).aestronglyMeasurable
    exact hB.mono' ((hstep.sub hp).mul hw') hB'
  have hI : ‖∫ x in V, R x‖ ≤ e * (1 / t ^ 2) + K * (1 / t) := by
    refine (norm_integral_le_of_norm_le hB hB').trans_eq ?_
    rw [integral_add (hl.const_mul e) (hw.const_mul K), integral_const_mul, integral_const_mul, hlI, hwI]
  have hconv : (∫ x in Set.Ioi (1 : ℝ), step ρ x * (x : ℂ) ^ (-((t : ℂ) + 1))) =
      ∫ x in V, (R x + P x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : 0 ≤ x := zero_le_one.trans (Set.mem_Ioi.mp hx).le
    rw [show -((t : ℂ) + 1) = ((-t - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hx']
    simp only [R, P, W, Complex.ofReal_mul]
    ring
  have hEq : (t : ℂ) * transform ρ t - L = (t : ℂ) ^ 2 * ∫ x in V, R x := by
    rw [transform, mellin_step, hconv, integral_add hR hP, hPI]
    push_cast
    have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
    ring
  rw [hEq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t ^ 2 * (e * (1 / t ^ 2) + K * (1 / t)) := mul_le_mul_of_nonneg_left hI (sq_nonneg t)
    _ = e + K * t := by field_simp

private lemma residue_limit {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ C * Real.log n) :
    Tendsto (fun t : ℝ => (t : ℂ) * transform ρ t) (𝓝[>] 0)
      (𝓝 (deriv riemannZeta ρ)⁻¹) := by
  have hρ1 : ρ ≠ 1 := by intro he; norm_num [he] at hρ
  have hzD : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ :=
    (differentiableAt_riemannZeta hρ1).hasDerivAt
  have hc : HasDerivAt (fun z : ℂ => riemannZeta (ρ + z)) (deriv riemannZeta ρ) 0 := by
    exact (show HasDerivAt riemannZeta (deriv riemannZeta ρ) (ρ + 0) by simpa using hzD).comp_const_add ρ 0
  have hr : HasDerivAt (fun t : ℝ => riemannZeta (ρ + (t : ℂ))) (deriv riemannZeta ρ) 0 := by
    simpa only [Complex.ofReal_zero] using hc.comp_ofReal
  have hs := hr.tendsto_slope_zero_right.inv₀ hd
  refine hs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hrt : 0 < (t : ℂ).re := by simpa using ht.1
  have h1 : ρ + (t : ℂ) ≠ 1 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [add_re, ofReal_re, one_re, hρ] at he'
    linarith [ht.2]
  have hM := continuation hρ hC hb hrt h1
  have hh : riemannZeta (ρ + (t : ℂ)) ≠ 0 := by
    intro h
    simp [h] at hM
  have hT : transform ρ t = (riemannZeta (ρ + (t : ℂ)))⁻¹ := by
    apply mul_left_cancel₀ hh
    rw [hM, mul_inv_cancel₀ hh]
  simp [hz, hT, Algebra.smul_def, mul_comm]


private lemma residue_error {ρ D L : ℂ} {e : ℝ} (he : 0 ≤ e)
    (hl : Tendsto (fun t : ℝ => (t : ℂ) * transform ρ t) (𝓝[>] 0) (𝓝 D))
    (hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n - L * (Real.log n : ℂ)‖ ≤ e * Real.log n) :
    ‖D - L‖ ≤ e := by
  obtain ⟨K, _, hk⟩ := real_error_bound he hb
  have hpoly : Tendsto (fun t : ℝ => e + K * t) (𝓝[>] 0) (𝓝 e) := by
    have h : ContinuousAt (fun t : ℝ => e + K * t) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hl.sub tendsto_const_nhds).norm hpoly ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact abel_bound hk (Set.mem_Ioi.mp ht)

theorem OMA.solution : type_of% @OMA.S_mo_487088.main := by
  intro ρ hρ hz hd
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hlt N
    by_contra h
    have hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ C * Real.log n := by
      filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (1 : ℕ)] with n hn hn'
      exact le_of_not_gt (fun hgt => h ⟨n, hn, hn', hgt⟩)
    have hres := residue_limit hρ hz hd hC hb
    have he := residue_error (L := 0) hC hres (by simpa using hb)
    exact hlt.not_ge (by simpa using he)
  · rintro ⟨C, hC, hb⟩
    apply rh_of_right
    intro s hs hs1 hz'
    let z := s - ρ
    have he : ρ + z = s := by dsimp [z]; ring
    have hp : 0 < z.re := by dsimp [z]; rw [hρ]; linarith
    have hm := continuation hρ hC hb hp (he ▸ hs1)
    simp [he, hz'] at hm
  · intro L hL
    have herr (e : ℝ) (he : 0 < e) :
        ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n - L * (Real.log n : ℂ)‖ ≤ e * Real.log n := by
      filter_upwards [Metric.tendsto_nhds.mp hL e he, eventually_gt_atTop (1 : ℕ)] with n hn hn'
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
      rw [dist_eq_norm, div_sub' (Complex.ofReal_ne_zero.mpr hlog.ne'), norm_div,
        Complex.norm_real, Real.norm_of_nonneg hlog.le] at hn
      simpa only [mul_comm (Real.log n : ℂ) L] using ((div_lt_iff₀ hlog).mp hn).le
    have hC : 0 ≤ 1 + ‖L‖ := by positivity
    have hb : ∀ᶠ n : ℕ in atTop, ‖twistedSum ρ n‖ ≤ (1 + ‖L‖) * Real.log n := by
      filter_upwards [herr 1 zero_lt_one, eventually_gt_atTop (1 : ℕ)] with n hn hn'
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn'.le)
      have ht := norm_add_le (twistedSum ρ n - L * (Real.log n : ℂ)) (L * (Real.log n : ℂ))
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog] at ht
      linarith
    have hres := residue_limit hρ hz hd hC hb
    have heq : ‖(deriv riemannZeta ρ)⁻¹ - L‖ ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro e he
      simpa using residue_error he.le hres (herr e he)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm heq (norm_nonneg _)))).symm


end
