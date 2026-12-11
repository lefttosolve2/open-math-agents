import OMAStatements.S_mo_127161

namespace OMA.P_mo_127161

open OMA.S_mo_127161 MeasureTheory

/-! ### Section 0: Elementary calculus helpers (zero extra imports) -/

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y) ^ 2) (2 * f x * f') x := by
  have heq : (fun y => (f y) ^ 2) = f * f := by ext y; simp [sq]
  rw [heq]
  exact (hf.mul hf).congr_deriv (by ring)

private lemma hasDerivAt_cube {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y) ^ 3) (3 * (f x) ^ 2 * f') x := by
  have heq : (fun y => (f y) ^ 3) = f * f * f := by ext y; simp [pow_succ, mul_assoc]
  rw [heq]
  exact ((hf.mul hf).mul hf).congr_deriv (by simp only [Pi.mul_apply]; ring)

private lemma tendsto_add_left_nhdsWithin (x : ℝ) :
    Filter.Tendsto (fun t : ℝ => x + t) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds x) := by
  have h : Filter.Tendsto (fun t : ℝ => x + t) (nhds (0 : ℝ)) (nhds x) := by
    simpa using (continuous_const_add x).tendsto (0 : ℝ)
  exact h.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_inv_real {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    HasDerivAt (fun y => (f y)⁻¹) (-f' / (f x) ^ 2) x := by
  have hcont : ContinuousAt f x := hf.continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hf_tend : Filter.Tendsto (fun t : ℝ => f (x + t))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (f x)) :=
    hcont.tendsto.comp (tendsto_add_left_nhdsWithin x)
  have hne : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, f (x + t) ≠ 0 :=
    hf_tend.eventually_ne hfx
  have hinv_tend : Filter.Tendsto (fun t : ℝ => (f (x + t))⁻¹)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (f x)⁻¹) :=
    hf_tend.inv₀ hfx
  have hprod : Filter.Tendsto
      (fun t : ℝ => -(t⁻¹ • (f (x + t) - f x)) * (f (x + t))⁻¹ * (f x)⁻¹)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (-f' * (f x)⁻¹ * (f x)⁻¹)) :=
    ((hf.neg).mul hinv_tend).mul tendsto_const_nhds
  have hlim : -f' * (f x)⁻¹ * (f x)⁻¹ = -f' / (f x) ^ 2 := by field_simp [hfx]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hne] with t ht hft
  have ht0 : t ≠ 0 := ht
  simp only [smul_eq_mul]
  field_simp [ht0, hfx, hft]
  ring

private lemma hasDerivAt_div_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hgx : g x ≠ 0) :
    HasDerivAt (fun y => f y / g y) ((f' * g x - f x * g') / (g x) ^ 2) x := by
  have heq : (fun y => f y / g y) = f * (fun y => (g y)⁻¹) := by
    ext y; simp [div_eq_mul_inv]
  rw [heq]
  refine (hf.mul (hasDerivAt_inv_real hg hgx)).congr_deriv ?_
  field_simp [hgx]
  ring

private lemma hasDerivAt_sqrt_real {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfx : 0 < f x) :
    HasDerivAt (fun y => Real.sqrt (f y)) (f' / (2 * Real.sqrt (f x))) x := by
  have hcont : ContinuousAt f x := hf.continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hf_tend : Filter.Tendsto (fun t : ℝ => f (x + t))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (f x)) :=
    hcont.tendsto.comp (tendsto_add_left_nhdsWithin x)
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, 0 < f (x + t) :=
    hf_tend.eventually (Ioi_mem_nhds hfx)
  have hsqrt_tend : Filter.Tendsto (fun t : ℝ => Real.sqrt (f (x + t)) + Real.sqrt (f x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (2 * Real.sqrt (f x))) := by
    have h1 : Filter.Tendsto (fun t : ℝ => Real.sqrt (f (x + t)))
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (Real.sqrt (f x))) :=
      (Real.continuous_sqrt.tendsto (f x)).comp hf_tend
    simpa [two_mul] using h1.add tendsto_const_nhds
  have hden_pos : 0 < 2 * Real.sqrt (f x) := by positivity
  have hprod : Filter.Tendsto
      (fun t : ℝ => (t⁻¹ • (f (x + t) - f x)) / (Real.sqrt (f (x + t)) + Real.sqrt (f x)))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (f' / (2 * Real.sqrt (f x)))) :=
    hf.div hsqrt_tend hden_pos.ne'
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with t ht hft
  have ht0 : t ≠ 0 := ht
  have hsum_pos : 0 < Real.sqrt (f (x + t)) + Real.sqrt (f x) := by positivity
  simp only [smul_eq_mul]
  have hdiff : (Real.sqrt (f (x + t)) - Real.sqrt (f x)) *
      (Real.sqrt (f (x + t)) + Real.sqrt (f x)) = f (x + t) - f x := by
    have h1 : Real.sqrt (f (x + t)) ^ 2 = f (x + t) := Real.sq_sqrt hft.le
    have h2 : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx.le
    nlinarith
  field_simp [ht0, hsum_pos.ne']
  linarith

/-! ### Section 1: Integration by parts on `ℝ` and formal adjoint duality -/

private lemma exists_Ioo_superset_tsupport {h : ℝ → ℝ} (hh : HasCompactSupport h) :
    ∃ R : ℝ, 0 < R ∧ tsupport h ⊆ Set.Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hh.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0 + 1, by positivity, ?_⟩
  intro x hx
  have hdist : |x| ≤ r := by
    have hmem := hr hx
    simpa [Metric.mem_closedBall, Real.dist_eq] using hmem
  have hlt : |x| < max r 0 + 1 := lt_of_le_of_lt (le_trans hdist (le_max_left r 0)) (lt_add_one _)
  exact abs_lt.mp hlt

private lemma integral_eq_intervalIntegral_of_tsupport_subset {h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : tsupport h ⊆ Set.Ioo a b) :
    ∫ x, h x = ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_of_le hab]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hts
  have hIoo := hsub hts
  exact hx ⟨hIoo.1, le_of_lt hIoo.2⟩

private lemma ibp_compactSupport {u g : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_supp : HasCompactSupport u) (hg : ContDiff ℝ 1 g) :
    ∫ x, deriv u x * g x = -∫ x, u x * deriv g x := by
  obtain ⟨R, hRpos, hRsub⟩ := exists_Ioo_superset_tsupport hu_supp
  have hle : -R ≤ R := by linarith
  have hts1 : tsupport (fun x => deriv u x * g x) ⊆ Set.Ioo (-R) R :=
    (tsupport_mul_subset_left.trans (tsupport_deriv_subset (f := u))).trans hRsub
  have hts2 : tsupport (fun x => u x * deriv g x) ⊆ Set.Ioo (-R) R :=
    tsupport_mul_subset_left.trans hRsub
  rw [integral_eq_intervalIntegral_of_tsupport_subset hle hts1,
      integral_eq_intervalIntegral_of_tsupport_subset hle hts2]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -R) (b := R) (u := u) (v := g) (u' := deriv u) (v' := deriv g)
    (fun x _ => (hu.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt)
    ((hu.continuous_deriv (by norm_num)).intervalIntegrable (-R) R)
    ((hg.continuous_deriv (by norm_num)).intervalIntegrable (-R) R)
  have huR : u R = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hRsub h).2.ne rfl)
  have huNegR : u (-R) = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hRsub h).1.ne rfl)
  rw [huR, huNegR] at hibp
  linarith

private lemma adjoint_duality (μ σ f φ : ℝ → ℝ)
    (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ) (hf : ContDiff ℝ 2 f)
    (hφ : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x, itoBackwardGen μ σ φ x * f x = ∫ x, φ x * fokkerPlanckOp μ σ f x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hφ |>.2.2
  have hdφ_supp : HasCompactSupport (deriv φ) := hφ_supp.deriv
  have hddφ_cont : Continuous (deriv (deriv φ)) := hdφ1.continuous_deriv (by norm_num)
  have hddφ_supp : HasCompactSupport (deriv (deriv φ)) := hdφ_supp.deriv
  have hμf : ContDiff ℝ 1 (fun y => μ y * f y) := hμ.mul hf1
  have hσ2f : ContDiff ℝ 2 (fun y => (σ y) ^ 2 * f y) := (hσ.pow 2).mul hf
  have hσ2f1 : ContDiff ℝ 1 (fun y => (σ y) ^ 2 * f y) := hσ2f.of_le (by norm_num)
  have hdσ2f1 : ContDiff ℝ 1 (deriv (fun y => (σ y) ^ 2 * f y)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hσ2f |>.2.2
  have h1 : ∫ x, deriv φ x * (μ x * f x) = -∫ x, φ x * deriv (fun y => μ y * f y) x :=
    ibp_compactSupport hφ1 hφ_supp hμf
  have h2a : ∫ x, deriv (deriv φ) x * ((σ x) ^ 2 * f x) =
      -∫ x, deriv φ x * deriv (fun y => (σ y) ^ 2 * f y) x :=
    ibp_compactSupport hdφ1 hdφ_supp hσ2f1
  have h2b : ∫ x, deriv φ x * deriv (fun y => (σ y) ^ 2 * f y) x =
      -∫ x, φ x * deriv (deriv (fun y => (σ y) ^ 2 * f y)) x :=
    ibp_compactSupport hφ1 hφ_supp hdσ2f1
  have h2 : ∫ x, deriv (deriv φ) x * ((σ x) ^ 2 * f x) =
      ∫ x, φ x * deriv (deriv (fun y => (σ y) ^ 2 * f y)) x := by
    rw [h2a, h2b, neg_neg]
  have hint_L1 : Integrable (fun x => deriv φ x * (μ x * f x)) :=
    (hdφ1.continuous.mul hμf.continuous).integrable_of_hasCompactSupport hdφ_supp.mul_right
  have hint_L2 : Integrable (fun x => (1 / 2 : ℝ) * (deriv (deriv φ) x * ((σ x) ^ 2 * f x))) :=
    ((hddφ_cont.mul hσ2f.continuous).integrable_of_hasCompactSupport
      hddφ_supp.mul_right).const_mul (1 / 2)
  have hint_R1 : Integrable (fun x => -(φ x * deriv (fun y => μ y * f y) x)) :=
    ((hφ.continuous.mul (hμf.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport
      hφ_supp.mul_right).neg
  have hint_R2 : Integrable (fun x =>
      (1 / 2 : ℝ) * (φ x * deriv (deriv (fun y => (σ y) ^ 2 * f y)) x)) :=
    ((hφ.continuous.mul (hdσ2f1.continuous_deriv (by norm_num))).integrable_of_hasCompactSupport
      hφ_supp.mul_right).const_mul (1 / 2)
  have hLHS : (fun x => itoBackwardGen μ σ φ x * f x) =
      fun x => deriv φ x * (μ x * f x) +
        (1 / 2 : ℝ) * (deriv (deriv φ) x * ((σ x) ^ 2 * f x)) := by
    ext x; unfold itoBackwardGen; ring
  have hRHS : (fun x => φ x * fokkerPlanckOp μ σ f x) =
      fun x => -(φ x * deriv (fun y => μ y * f y) x) +
        (1 / 2 : ℝ) * (φ x * deriv (deriv (fun y => (σ y) ^ 2 * f y)) x) := by
    ext x; unfold fokkerPlanckOp; ring
  rw [hLHS, hRHS, integral_add hint_L1 hint_L2, integral_add hint_R1 hint_R2,
      integral_const_mul, integral_const_mul, integral_neg, h1, h2]

/-! ### Section 2: Explicit `C_c^2(ℝ)` bump function and Fundamental Lemma -/

private noncomputable def bump (x₀ r x : ℝ) : ℝ :=
  if |x - x₀| < r then (1 - ((x - x₀) / r) ^ 2) ^ 3 else 0

private noncomputable def bump1 (x₀ r x : ℝ) : ℝ :=
  if |x - x₀| < r then (-6 / r) * ((x - x₀) / r) * (1 - ((x - x₀) / r) ^ 2) ^ 2 else 0

private noncomputable def bump2 (x₀ r x : ℝ) : ℝ :=
  if |x - x₀| < r then
    (6 / r ^ 2) * (1 - ((x - x₀) / r) ^ 2) * (5 * ((x - x₀) / r) ^ 2 - 1)
  else 0

private lemma one_sub_sq_div_le {x₀ r x y : ℝ} (hr : 0 < r) (hx : |x - x₀| = r)
    (hy : |y - x₀| < r) :
    |1 - ((y - x₀) / r) ^ 2| ≤ (2 / r) * |y - x| := by
  have h1 : 1 - ((y - x₀) / r) ^ 2 = (r - |y - x₀|) * (r + |y - x₀|) / r ^ 2 := by
    have hsq : |y - x₀| ^ 2 = (y - x₀) ^ 2 := sq_abs (y - x₀)
    field_simp [hr.ne']
    linarith [hsq]
  rw [h1, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr)]
  have hsub : abs (r - |y - x₀|) ≤ |y - x| := by
    rw [abs_of_pos (sub_pos.mpr hy), ← hx]
    have htri := abs_sub_abs_le_abs_sub (x - x₀) (y - x₀)
    have heq : (x - x₀) - (y - x₀) = x - y := by ring
    rw [heq, abs_sub_comm x y] at htri
    exact htri
  have hsum : abs (r + |y - x₀|) ≤ 2 * r := by
    rw [abs_of_pos (by linarith [abs_nonneg (y - x₀)])]
    linarith
  calc abs (r - |y - x₀|) * abs (r + |y - x₀|) / r ^ 2
      ≤ |y - x| * (2 * r) / r ^ 2 := by gcongr
    _ = (2 / r) * |y - x| := by field_simp [hr.ne']

private lemma hasDerivAt_bump (x₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (bump x₀ r) (bump1 x₀ r x) x := by
  rcases lt_trichotomy |x - x₀| r with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y - x₀| < r} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : bump x₀ r =ᶠ[nhds x] fun y => (1 - ((y - x₀) / r) ^ 2) ^ 3 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [bump, hy]
    have hd : HasDerivAt (fun y => (1 - ((y - x₀) / r) ^ 2) ^ 3)
        ((-6 / r) * ((x - x₀) / r) * (1 - ((x - x₀) / r) ^ 2) ^ 2) x := by
      have hsub : HasDerivAt (fun y => (y - x₀) / r) (1 / r) x :=
        ((hasDerivAt_id x).sub_const x₀).div_const r
      have hsq : HasDerivAt (fun y => 1 - ((y - x₀) / r) ^ 2)
          (-(2 * ((x - x₀) / r) * (1 / r))) x :=
        ((hasDerivAt_sq hsub).const_sub 1).congr_deriv (by ring)
      exact (hasDerivAt_cube hsq).congr_deriv (by ring)
    simpa [bump1, hlt] using hd.congr_of_eventuallyEq hev
  · have hval : bump x₀ r x = 0 := by simp [bump, heq]
    have hd1 : bump1 x₀ r x = 0 := by simp [bump1, heq]
    rw [hd1, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (bump x₀ r (x + t) - bump x₀ r x)‖ ≤ (8 / r ^ 3) * |t| ^ 2 := by
      intro t ht
      rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hy : |x + t - x₀| < r
      · simp only [bump, hy, ↓reduceIte, abs_pow]
        have hle := one_sub_sq_div_le hr heq hy
        have hsub : x + t - x = t := by ring
        rw [hsub] at hle
        have hpow : |1 - ((x + t - x₀) / r) ^ 2| ^ 3 ≤ ((2 / r) * |t|) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 3
        calc |t|⁻¹ * |1 - ((x + t - x₀) / r) ^ 2| ^ 3
            ≤ |t|⁻¹ * ((2 / r) * |t|) ^ 3 := by gcongr
          _ = (8 / r ^ 3) * |t| ^ 2 := by
              have htpos : |t| ≠ 0 := abs_ne_zero.mpr ht
              field_simp [hr.ne', htpos]
              ring
      · simp only [bump, hy, ↓reduceIte, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' (a := fun t => (8 / r ^ 3) * |t| ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht
    · have hc : Continuous (fun t : ℝ => (8 / r ^ 3) * |t| ^ 2) :=
        continuous_const.mul (continuous_abs.pow 2)
      have h0 : Filter.Tendsto (fun t : ℝ => (8 / r ^ 3) * |t| ^ 2) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using hc.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {y : ℝ | r < |y - x₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : bump x₀ r =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      simp [bump, not_lt.mpr (le_of_lt hy)]
    simpa [bump1, not_lt.mpr (le_of_lt hgt)] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump1 (x₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (bump1 x₀ r) (bump2 x₀ r x) x := by
  rcases lt_trichotomy |x - x₀| r with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y - x₀| < r} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : bump1 x₀ r =ᶠ[nhds x]
        fun y => (-6 / r) * ((y - x₀) / r) * (1 - ((y - x₀) / r) ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [bump1, hy]
    have hd : HasDerivAt (fun y => (-6 / r) * ((y - x₀) / r) * (1 - ((y - x₀) / r) ^ 2) ^ 2)
        ((6 / r ^ 2) * (1 - ((x - x₀) / r) ^ 2) * (5 * ((x - x₀) / r) ^ 2 - 1)) x := by
      have hu : HasDerivAt (fun y => (y - x₀) / r) (1 / r) x :=
        ((hasDerivAt_id x).sub_const x₀).div_const r
      have h1 : HasDerivAt (fun y => 1 - ((y - x₀) / r) ^ 2)
          (-(2 * ((x - x₀) / r) * (1 / r))) x :=
        ((hasDerivAt_sq hu).const_sub 1).congr_deriv (by ring)
      have hv := hasDerivAt_sq h1
      refine ((hu.const_mul (-6 / r)).mul hv).congr_deriv ?_
      field_simp [hr.ne']
      ring
    simpa [bump2, hlt] using hd.congr_of_eventuallyEq hev
  · have hval : bump1 x₀ r x = 0 := by simp [bump1, heq]
    have hd2 : bump2 x₀ r x = 0 := by simp [bump2, heq]
    rw [hd2, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (bump1 x₀ r (x + t) - bump1 x₀ r x)‖ ≤ (24 / r ^ 3) * |t| := by
      intro t ht
      rw [hval, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hy : |x + t - x₀| < r
      · simp only [bump1, hy, ↓reduceIte]
        have hle := one_sub_sq_div_le hr heq hy
        have hsub : x + t - x = t := by ring
        rw [hsub] at hle
        have hu1 : |(x + t - x₀) / r| ≤ 1 := by
          rw [abs_div, abs_of_pos hr]
          exact (div_le_one hr).mpr (le_of_lt hy)
        have hpow : |1 - ((x + t - x₀) / r) ^ 2| ^ 2 ≤ ((2 / r) * |t|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
        have hmain : |(-6 / r) * ((x + t - x₀) / r) * (1 - ((x + t - x₀) / r) ^ 2) ^ 2|
            ≤ (6 / r) * 1 * ((2 / r) * |t|) ^ 2 := by
          rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_of_pos hr, abs_pow]
          gcongr
        calc |t|⁻¹ * |(-6 / r) * ((x + t - x₀) / r) * (1 - ((x + t - x₀) / r) ^ 2) ^ 2|
            ≤ |t|⁻¹ * ((6 / r) * 1 * ((2 / r) * |t|) ^ 2) := by gcongr
          _ = (24 / r ^ 3) * |t| := by
              have htpos : |t| ≠ 0 := abs_ne_zero.mpr ht
              field_simp [hr.ne', htpos]
              ring
      · simp only [bump1, hy, ↓reduceIte, abs_zero, mul_zero]
        positivity
    refine squeeze_zero_norm' (a := fun t => (24 / r ^ 3) * |t|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbound t ht
    · have hc : Continuous (fun t : ℝ => (24 / r ^ 3) * |t|) :=
        continuous_const.mul continuous_abs
      have h0 : Filter.Tendsto (fun t : ℝ => (24 / r ^ 3) * |t|) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using hc.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {y : ℝ | r < |y - x₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : bump1 x₀ r =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      simp [bump1, not_lt.mpr (le_of_lt hy)]
    simpa [bump2, not_lt.mpr (le_of_lt hgt)] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bump2 (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (bump2 x₀ r) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy |x - x₀| r with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y - x₀| < r} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : bump2 x₀ r =ᶠ[nhds x]
        fun y => (6 / r ^ 2) * (1 - ((y - x₀) / r) ^ 2) * (5 * ((y - x₀) / r) ^ 2 - 1) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [bump2, hy]
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · rw [ContinuousAt]
    have hval : bump2 x₀ r x = 0 := by simp [bump2, heq]
    rw [hval]
    have hbound : ∀ y : ℝ, ‖bump2 x₀ r y‖ ≤ (72 / r ^ 3) * |y - x| := by
      intro y
      rw [Real.norm_eq_abs]
      by_cases hy : |y - x₀| < r
      · simp only [bump2, hy, ↓reduceIte]
        have hle := one_sub_sq_div_le hr heq hy
        have hu1 : ((y - x₀) / r) ^ 2 ≤ 1 := by
          have habs : |(y - x₀) / r| ≤ 1 := by
            rw [abs_div, abs_of_pos hr]
            exact (div_le_one hr).mpr (le_of_lt hy)
          have hsq : |(y - x₀) / r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          simpa [sq_abs] using hsq
        have h5 : |5 * ((y - x₀) / r) ^ 2 - 1| ≤ 6 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg ((y - x₀) / r)]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / r ^ 2)]
        calc (6 / r ^ 2) * |1 - ((y - x₀) / r) ^ 2| * |5 * ((y - x₀) / r) ^ 2 - 1|
            ≤ (6 / r ^ 2) * ((2 / r) * |y - x|) * 6 := by gcongr
          _ = (72 / r ^ 3) * |y - x| := by field_simp [hr.ne']; ring
      · simp only [bump2, hy, ↓reduceIte, abs_zero]
        positivity
    refine squeeze_zero_norm hbound ?_
    have h0 : Filter.Tendsto (fun y : ℝ => (72 / r ^ 3) * |y - x|) (nhds x) (nhds 0) := by
      have hc : Continuous (fun y : ℝ => (72 / r ^ 3) * |y - x|) :=
        continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
      simpa using hc.tendsto x
    exact h0
  · have hopen : IsOpen {y : ℝ | r < |y - x₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : bump2 x₀ r =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      simp [bump2, not_lt.mpr (le_of_lt hy)]
    exact continuousAt_const.congr hev.symm

private lemma contDiff_bump (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (bump x₀ r) := by
  have hd1 : deriv (bump x₀ r) = bump1 x₀ r :=
    funext (fun x => (hasDerivAt_bump x₀ hr x).deriv)
  have hd2 : deriv (bump1 x₀ r) = bump2 x₀ r :=
    funext (fun x => (hasDerivAt_bump1 x₀ hr x).deriv)
  have h1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (bump1 x₀ r) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_bump1 x₀ hr x).differentiableAt, by simp, ?_⟩
    rw [hd2, contDiff_zero]
    exact continuous_bump2 x₀ hr
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (bump x₀ r) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_bump x₀ hr x).differentiableAt, by simp, ?_⟩
    rw [hd1]
    exact h1
  exact h2

private lemma hasCompactSupport_bump (x₀ r : ℝ) :
    HasCompactSupport (bump x₀ r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := x₀ - r) (b := x₀ + r)) ?_
  intro x hx
  have hlt : |x - x₀| < r := by
    by_contra hnot
    exact hx (by simp [bump, hnot])
  have habs := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

private lemma bump_nonneg (x₀ : ℝ) {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ bump x₀ r x := by
  unfold bump
  split_ifs with h
  · have hu : ((x - x₀) / r) ^ 2 ≤ 1 := by
      have habs : |(x - x₀) / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr]
        exact (div_le_one hr).mpr (le_of_lt h)
      have hsq : |(x - x₀) / r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    exact pow_nonneg (by linarith) 3
  · exact le_rfl

private lemma bump_self (x₀ : ℝ) {r : ℝ} (hr : 0 < r) : bump x₀ r x₀ = 1 := by
  simp [bump, hr]

private lemma fundamental_lemma_Cc2 {h : ℝ → ℝ} (hh : Continuous h)
    (hint : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∫ x, φ x * h x = 0) :
    ∀ x : ℝ, h x = 0 := by
  intro x₀
  by_contra hne
  have hpos_case : ∀ g : ℝ → ℝ, Continuous g →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∫ x, φ x * g x = 0) →
      0 < g x₀ → False := by
    intro g hg hgi hgx₀
    have hopen : IsOpen {x : ℝ | 0 < g x} := isOpen_lt continuous_const hg
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hopen x₀ hgx₀
    let φ := bump x₀ r
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_bump x₀ hrpos
    have hφ_supp : HasCompactSupport φ := hasCompactSupport_bump x₀ r
    have hnn : ∀ x : ℝ, 0 ≤ φ x * g x := by
      intro x
      by_cases hx : |x - x₀| < r
      · have hgx : 0 < g x := hrsub (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
        exact mul_nonneg (bump_nonneg x₀ hrpos x) hgx.le
      · simp [φ, bump, hx]
    have hcont : Continuous (fun x => φ x * g x) := hφ_cd.continuous.mul hg
    have hint_pos : 0 < ∫ x, φ x * g x := by
      have hint_int : Integrable (fun x => φ x * g x) :=
        hcont.integrable_of_hasCompactSupport hφ_supp.mul_right
      rw [integral_pos_iff_support_of_nonneg hnn hint_int]
      have hopen_supp : IsOpen (Function.support (fun x => φ x * g x)) :=
        isOpen_ne_fun hcont continuous_const
      have hmem : x₀ ∈ Function.support (fun x => φ x * g x) := by
        simp only [Function.mem_support, ne_eq, φ, bump_self x₀ hrpos, one_mul]
        exact hgx₀.ne'
      exact hopen_supp.measure_pos volume ⟨x₀, hmem⟩
    linarith [hgi φ hφ_cd hφ_supp]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hpos_case (fun x => -h x) hh.neg ?_ (neg_pos.mpr hlt)
    intro φ hφ hφ_supp
    have : (fun x => φ x * -h x) = fun x => -(φ x * h x) := by ext x; ring
    rw [this, integral_neg, hint φ hφ hφ_supp, neg_zero]
  · exact hpos_case h hh hint hgt

private lemma weak_iff_pointwise (μ σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ)
    (hμ : ContDiff ℝ 1 μ) (hσ : ContDiff ℝ 2 σ) (hf : ContDiff ℝ 2 (fun x => f x t))
    (hdt_cont : Continuous (fun x => deriv (fun s => f x s) t))
    (hdiff : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, φ x * deriv (fun s => f x s) t) t) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, itoBackwardGen μ σ φ x * f x t) t) ↔
    ∀ x : ℝ, deriv (fun s => f x s) t = fokkerPlanckOp μ σ (fun y => f y t) x := by
  have hfp_cont : Continuous (fokkerPlanckOp μ σ (fun y => f y t)) := by
    have hf1 : ContDiff ℝ 1 (fun x => f x t) := hf.of_le (by norm_num)
    have hμf : ContDiff ℝ 1 (fun y => μ y * f y t) := hμ.mul hf1
    have hσ2f : ContDiff ℝ 2 (fun y => (σ y) ^ 2 * f y t) := (hσ.pow 2).mul hf
    have hdσ2f1 : ContDiff ℝ 1 (deriv (fun y => (σ y) ^ 2 * f y t)) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hσ2f |>.2.2
    exact (hμf.continuous_deriv (by norm_num)).neg.add
      (continuous_const.mul (hdσ2f1.continuous_deriv (by norm_num)))
  constructor
  · intro hweak
    have hzero : ∀ x : ℝ,
        deriv (fun s => f x s) t - fokkerPlanckOp μ σ (fun y => f y t) x = 0 := by
      refine fundamental_lemma_Cc2 (hdt_cont.sub hfp_cont) ?_
      intro φ hφ hφ_supp
      have heq_int : ∫ x, φ x * deriv (fun s => f x s) t =
          ∫ x, φ x * fokkerPlanckOp μ σ (fun y => f y t) x := by
        rw [(hdiff φ hφ hφ_supp).unique (hweak φ hφ hφ_supp)]
        exact adjoint_duality μ σ (fun y => f y t) φ hμ hσ hf hφ hφ_supp
      have hint1 : Integrable (fun x => φ x * deriv (fun s => f x s) t) :=
        (hφ.continuous.mul hdt_cont).integrable_of_hasCompactSupport hφ_supp.mul_right
      have hint2 : Integrable (fun x => φ x * fokkerPlanckOp μ σ (fun y => f y t) x) :=
        (hφ.continuous.mul hfp_cont).integrable_of_hasCompactSupport hφ_supp.mul_right
      have hsub : (fun x => φ x * (deriv (fun s => f x s) t -
          fokkerPlanckOp μ σ (fun y => f y t) x)) =
          fun x => φ x * deriv (fun s => f x s) t -
            φ x * fokkerPlanckOp μ σ (fun y => f y t) x := by
        ext x; ring
      rw [hsub, integral_sub hint1 hint2, heq_int, sub_self]
    intro x
    exact sub_eq_zero.mp (hzero x)
  · intro hpde φ hφ hφ_supp
    have h1 := hdiff φ hφ hφ_supp
    have heq : ∫ x, φ x * deriv (fun s => f x s) t =
        ∫ x, itoBackwardGen μ σ φ x * f x t := by
      rw [adjoint_duality μ σ (fun y => f y t) φ hμ hσ hf hφ hφ_supp]
      congr 1
      ext x
      rw [hpde x]
    rwa [heq] at h1

/-! ### Section 3: Exact Gaussian transition density verification -/

private lemma hasDerivAt_gaussian_x (μ₀ : ℝ) {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => gaussianDiffusionDensity μ₀ σ₀ y t)
      (-((x - μ₀ * t) / (σ₀ ^ 2 * t)) * gaussianDiffusionDensity μ₀ σ₀ x t) x := by
  have hexp_arg : HasDerivAt (fun y => -((y - μ₀ * t) ^ 2) / (2 * σ₀ ^ 2 * t))
      (-((x - μ₀ * t) / (σ₀ ^ 2 * t))) x := by
    have h1 : HasDerivAt (fun y => (y - μ₀ * t) ^ 2) (2 * (x - μ₀ * t)) x :=
      (hasDerivAt_sq ((hasDerivAt_id x).sub_const (μ₀ * t))).congr_deriv
        (by simp only [id_eq]; ring)
    refine (h1.neg.div_const (2 * σ₀ ^ 2 * t)).congr_deriv ?_
    field_simp [hσ.ne', ht.ne']
  have hfull := (hexp_arg.exp).const_mul (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t))⁻¹
  refine hfull.congr_deriv ?_
  unfold gaussianDiffusionDensity
  ring

private lemma hasDerivAt_gaussian_xx (μ₀ : ℝ) {σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (fun y => gaussianDiffusionDensity μ₀ σ₀ y t))
      ((((x - μ₀ * t) ^ 2 / (σ₀ ^ 2 * t) ^ 2) - 1 / (σ₀ ^ 2 * t)) *
        gaussianDiffusionDensity μ₀ σ₀ x t) x := by
  have hd_eq : deriv (fun y => gaussianDiffusionDensity μ₀ σ₀ y t) =
      fun y => -((y - μ₀ * t) / (σ₀ ^ 2 * t)) * gaussianDiffusionDensity μ₀ σ₀ y t :=
    funext (fun y => (hasDerivAt_gaussian_x μ₀ hσ ht y).deriv)
  rw [hd_eq]
  have h1 : HasDerivAt (fun y => -((y - μ₀ * t) / (σ₀ ^ 2 * t))) (-(1 / (σ₀ ^ 2 * t))) x :=
    (((hasDerivAt_id x).sub_const (μ₀ * t)).div_const (σ₀ ^ 2 * t)).neg
  have h2 := hasDerivAt_gaussian_x μ₀ hσ ht x
  refine (h1.mul h2).congr_deriv ?_
  field_simp [hσ.ne', ht.ne']
  ring

private lemma hasDerivAt_gaussian_t (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => gaussianDiffusionDensity μ₀ σ₀ x s)
      ((-1 / (2 * t) + μ₀ * (x - μ₀ * t) / (σ₀ ^ 2 * t) +
        (x - μ₀ * t) ^ 2 / (2 * σ₀ ^ 2 * t ^ 2)) *
        gaussianDiffusionDensity μ₀ σ₀ x t) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < 2 * Real.pi * σ₀ ^ 2 * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t) := Real.sqrt_pos.mpr hc_pos
  have hlin : HasDerivAt (fun s => 2 * Real.pi * σ₀ ^ 2 * s) (2 * Real.pi * σ₀ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * σ₀ ^ 2)
  have hsqrt : HasDerivAt (fun s => Real.sqrt (2 * Real.pi * σ₀ ^ 2 * s))
      ((2 * Real.pi * σ₀ ^ 2) / (2 * Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t))) t :=
    hasDerivAt_sqrt_real hlin hc_pos
  have hinv : HasDerivAt (fun s => (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * s))⁻¹)
      (-((2 * Real.pi * σ₀ ^ 2) / (2 * Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t))) /
        (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t)) ^ 2) t :=
    hasDerivAt_inv_real hsqrt hsqrt_pos.ne'
  have hnum : HasDerivAt (fun s => -((x - μ₀ * s) ^ 2)) (2 * μ₀ * (x - μ₀ * t)) t := by
    have h1 : HasDerivAt (fun s => x - μ₀ * s) (-μ₀) t := by
      simpa using ((hasDerivAt_id t).const_mul μ₀).const_sub x
    exact (hasDerivAt_sq h1).neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun s => 2 * σ₀ ^ 2 * s) (2 * σ₀ ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * σ₀ ^ 2)
  have hquot : HasDerivAt (fun s => -((x - μ₀ * s) ^ 2) / (2 * σ₀ ^ 2 * s))
      ((2 * μ₀ * (x - μ₀ * t) * (2 * σ₀ ^ 2 * t) -
        (-((x - μ₀ * t) ^ 2)) * (2 * σ₀ ^ 2)) / (2 * σ₀ ^ 2 * t) ^ 2) t :=
    hasDerivAt_div_real hnum hden (by positivity)
  have hexp := hquot.exp
  refine (hinv.mul hexp).congr_deriv ?_
  unfold gaussianDiffusionDensity
  have hsq : Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t) ^ 2 = 2 * Real.pi * σ₀ ^ 2 * t :=
    Real.sq_sqrt hc_pos.le
  rw [hsq]
  field_simp [hσ.ne', ht.ne', hpi.ne', hsqrt_pos.ne']
  ring

private lemma gaussian_solves_fokkerPlanck (μ₀ σ₀ x t : ℝ) (hσ : 0 < σ₀) (ht : 0 < t) :
    deriv (fun s => gaussianDiffusionDensity μ₀ σ₀ x s) t =
      fokkerPlanckOp (fun _ => μ₀) (fun _ => σ₀)
        (fun y => gaussianDiffusionDensity μ₀ σ₀ y t) x := by
  rw [(hasDerivAt_gaussian_t μ₀ hσ x ht).deriv]
  unfold fokkerPlanckOp
  have hd1 : deriv (fun y => μ₀ * gaussianDiffusionDensity μ₀ σ₀ y t) x =
      μ₀ * (-((x - μ₀ * t) / (σ₀ ^ 2 * t)) * gaussianDiffusionDensity μ₀ σ₀ x t) :=
    ((hasDerivAt_gaussian_x μ₀ hσ ht x).const_mul μ₀).deriv
  have hd2_inner : deriv (fun y => σ₀ ^ 2 * gaussianDiffusionDensity μ₀ σ₀ y t) =
      fun y => σ₀ ^ 2 * deriv (fun z => gaussianDiffusionDensity μ₀ σ₀ z t) y := by
    ext y
    exact ((hasDerivAt_gaussian_x μ₀ hσ ht y).const_mul (σ₀ ^ 2)).deriv.trans (by
      rw [(hasDerivAt_gaussian_x μ₀ hσ ht y).deriv])
  have hd2 : deriv (deriv (fun y => σ₀ ^ 2 * gaussianDiffusionDensity μ₀ σ₀ y t)) x =
      σ₀ ^ 2 * ((((x - μ₀ * t) ^ 2 / (σ₀ ^ 2 * t) ^ 2) - 1 / (σ₀ ^ 2 * t)) *
        gaussianDiffusionDensity μ₀ σ₀ x t) := by
    rw [hd2_inner]
    exact ((hasDerivAt_gaussian_xx μ₀ hσ ht x).const_mul (σ₀ ^ 2)).deriv
  rw [hd1, hd2]
  field_simp [hσ.ne', ht.ne']
  ring

/-! ### Section 4: Total-variation obstruction on `M(ℝ)` -/

private lemma tvDist_ac_dirac (x₀ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hac : ν ≪ volume) :
    tvDist ν (Measure.dirac x₀) = 2 := by
  unfold tvDist
  have hν_sing : ν {x₀} = 0 := hac (by simp)
  have hν_real_sing : ν.real {x₀} = 0 := by simp [Measure.real, hν_sing]
  have hν_real_compl : ν.real {x₀}ᶜ = 1 := by
    have h1 := prob_compl_eq_one_sub (μ := ν) (measurableSet_singleton x₀)
    have h2 : ν {x₀}ᶜ = 1 := by rw [h1, hν_sing, tsub_zero]
    simp [Measure.real, h2]
  have hd_real_sing : (Measure.dirac x₀).real {x₀} = 1 := by
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x₀)]
  have hd_real_compl : (Measure.dirac x₀).real {x₀}ᶜ = 0 := by
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
  have hmem : (2 : ℝ) ∈ { r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
      r = |ν.real E - (Measure.dirac x₀).real E| +
        |ν.real Eᶜ - (Measure.dirac x₀).real Eᶜ| } := by
    refine ⟨{x₀}, measurableSet_singleton x₀, ?_⟩
    rw [hν_real_sing, hd_real_sing, hν_real_compl, hd_real_compl]
    norm_num
  have hbdd : ∀ r ∈ { r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
      r = |ν.real E - (Measure.dirac x₀).real E| +
        |ν.real Eᶜ - (Measure.dirac x₀).real Eᶜ| }, r ≤ 2 := by
    rintro r ⟨E, _, rfl⟩
    have hbound : ∀ s : Set ℝ, |ν.real s - (Measure.dirac x₀).real s| ≤ 1 := by
      intro s
      have hν0 : 0 ≤ ν.real s := measureReal_nonneg
      have hν1 : ν.real s ≤ 1 := by
        have h := measureReal_mono (μ := ν) (Set.subset_univ s)
        have huniv : ν.real Set.univ = 1 := by simp [Measure.real]
        linarith
      have hd0 : 0 ≤ (Measure.dirac x₀).real s := measureReal_nonneg
      have hd1 : (Measure.dirac x₀).real s ≤ 1 := by
        have h := measureReal_mono (μ := Measure.dirac x₀) (Set.subset_univ s)
        have huniv : (Measure.dirac x₀).real Set.univ = 1 := by simp [Measure.real]
        linarith
      rw [abs_le]
      constructor <;> linarith
    linarith [hbound E, hbound Eᶜ]
  exact le_antisymm (csSup_le ⟨2, hmem⟩ hbdd) (le_csSup ⟨2, hbdd⟩ hmem)

end OMA.P_mo_127161

theorem OMA.solution : type_of% @OMA.S_mo_127161.main :=
  ⟨fun μ σ f φ hμ hσ hf hφ hφ_supp =>
     OMA.P_mo_127161.adjoint_duality μ σ f φ hμ hσ hf hφ hφ_supp,
   fun μ σ f t hμ hσ hf hdt hdiff =>
     OMA.P_mo_127161.weak_iff_pointwise μ σ f t hμ hσ hf hdt hdiff,
   fun μ₀ σ₀ x t hσ ht =>
     OMA.P_mo_127161.gaussian_solves_fokkerPlanck μ₀ σ₀ x t hσ ht,
   fun x₀ ν hprob hac =>
     @OMA.P_mo_127161.tvDist_ac_dirac x₀ ν hprob hac⟩
