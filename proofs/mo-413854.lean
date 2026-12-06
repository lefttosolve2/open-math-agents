import OMAStatements.S_mo_413854

-- Problem: MathOverflow 413854
-- Credit: @kent234535
--
-- Let N = n + 1 and choose the logarithmic smooth cutoff
--   ψ_n(r) = Real.smoothTransition (2 + 2 * Real.log r / N),
--   u_n(r) = ψ_n(r) * χ(r) * r^{t_+}.
-- Then ψ_n(r) = 0 for r ≤ e^{-N} and ψ_n(r) = 1 for r ≥ e^{-N/2}.
-- Since χ = 1 on (0, 1] and vanishes for r ≥ R, u_n ∈ C^∞_0(0, ∞) and
-- w_n(r) = u_n(r) - χ(r) r^{t_+} = (ψ_n(r) - 1) r^{t_+} on (0, 1], vanishing for r ≥ e^{-N/2}.
-- Because 2 t_+ = 1 + √(1 + 4m) ≥ 1, we have ∫_0^∞ w_n(r)^2 dr ≤ ∫_0^{e^{-N/2}} e^{-N/2} dr = e^{-N} → 0.
-- Moreover, w_n * A(w_n) vanishes outside [e^{-N}/2, (e^{-N/2}+1)/2] ⊂ (0, 1), and integrating
-- by parts using t_+(t_+ - 1) = m yields
--   ∫_0^∞ w_n(r) A(w_n)(r) dr = ∫_{l_n}^{u_n} (ψ_n'(r))^2 r^{2t_+} dr
--     ≤ (4 C^2 / N^2) ∫_{e^{-N}/2}^1 r^{-1} dr = (4 C^2 / N^2) (N + log 2) → 0,
-- where C = sup |smoothTransition'|.

open MeasureTheory Filter OMA.S_mo_413854

private lemma tPlus_ge_half {m : ℝ} (_hm : -(1 / 4 : ℝ) ≤ m) : (1 / 2 : ℝ) ≤ tPlus m := by
  unfold tPlus
  have hs : 0 ≤ Real.sqrt (1 + 4 * m) := Real.sqrt_nonneg _
  linarith

private lemma tPlus_mul_sub_one {m : ℝ} (hm : -(1 / 4 : ℝ) ≤ m) :
    tPlus m * (tPlus m - 1) = m := by
  unfold tPlus
  have h0 : 0 ≤ 1 + 4 * m := by linarith
  have hsq : Real.sqrt (1 + 4 * m) ^ 2 = 1 + 4 * m := Real.sq_sqrt h0
  nlinarith

private noncomputable def cutPsi (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1))

private noncomputable def cutEta (n : ℕ) (r : ℝ) : ℝ :=
  cutPsi n r - 1

private noncomputable def aCut (n : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) + 1))

private noncomputable def cCut (n : ℕ) : ℝ :=
  Real.exp (-(((n : ℝ) + 1) / 2))

private lemma aCut_pos (n : ℕ) : 0 < aCut n := Real.exp_pos _

private lemma cCut_pos (n : ℕ) : 0 < cCut n := Real.exp_pos _

private lemma aCut_lt_cCut (n : ℕ) : aCut n < cCut n := by
  unfold aCut cCut
  apply Real.exp_lt_exp.mpr
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  linarith

private lemma cCut_lt_one (n : ℕ) : cCut n < 1 := by
  unfold cCut
  rw [Real.exp_lt_one_iff]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  linarith

private lemma cutPsi_eq_zero_of_le {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ aCut n) :
    cutPsi n r = 0 := by
  unfold cutPsi
  apply Real.smoothTransition.zero_of_nonpos
  have hlog : Real.log r ≤ -((n : ℝ) + 1) := by
    calc Real.log r ≤ Real.log (aCut n) := Real.log_le_log hr0 hr
      _ = -((n : ℝ) + 1) := Real.log_exp _
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 2 * Real.log r / ((n : ℝ) + 1) ≤ -2 := by
    rw [div_le_iff₀ hn]
    linarith
  linarith

private lemma cutPsi_eq_one_of_ge {n : ℕ} {r : ℝ} (hr : cCut n ≤ r) :
    cutPsi n r = 1 := by
  unfold cutPsi
  apply Real.smoothTransition.one_of_one_le
  have hlog : -(((n : ℝ) + 1) / 2) ≤ Real.log r := by
    calc -(((n : ℝ) + 1) / 2) = Real.log (cCut n) := (Real.log_exp _).symm
      _ ≤ Real.log r := Real.log_le_log (cCut_pos n) hr
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : -1 ≤ 2 * Real.log r / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn]
    linarith
  linarith

private lemma cutEta_eq_neg_one_of_le {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ aCut n) :
    cutEta n r = -1 := by
  unfold cutEta
  rw [cutPsi_eq_zero_of_le hr0 hr]
  norm_num

private lemma cutEta_eq_zero_of_ge {n : ℕ} {r : ℝ} (hr : cCut n ≤ r) :
    cutEta n r = 0 := by
  unfold cutEta
  rw [cutPsi_eq_one_of_ge hr, sub_self]

private lemma contDiffOn_rpow_Ioi (p : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => r ^ p) (Set.Ioi 0) := by
  intro r hr
  have hpos : (0 : ℝ) < r := hr
  have heq : (fun x : ℝ => x ^ p) =ᶠ[nhds r] (fun x : ℝ => Real.exp (Real.log x * p)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact Real.rpow_def_of_pos hx p
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact Real.contDiff_exp.contDiffAt.comp r
    ((Real.contDiffAt_log.mpr hpos.ne').mul contDiffAt_const)

private lemma contDiffOn_cutPsi (n : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutPsi n) (Set.Ioi 0) := by
  intro r hr
  have hpos : (0 : ℝ) < r := hr
  refine ContDiffAt.contDiffWithinAt ?_
  refine (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp r ?_
  exact contDiffAt_const.add ((contDiffAt_const.mul (Real.contDiffAt_log.mpr hpos.ne')).div_const _)

private lemma contDiffOn_cutEta (n : ℕ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutEta n) (Set.Ioi 0) :=
  (contDiffOn_cutPsi n).sub contDiffOn_const

private lemma hasDerivAt_rpow_of_pos {r : ℝ} (hr : 0 < r) (p : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ p) (p * r ^ (p - 1)) r :=
  Real.hasDerivAt_rpow_const (Or.inl hr.ne')

private lemma hasDerivAt_cutEta {n : ℕ} {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cutEta n)
      (deriv Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1)) *
        (2 / (((n : ℝ) + 1) * r))) r := by
  unfold cutEta cutPsi
  have hphi : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1)))
      (2 + 2 * Real.log r / ((n : ℝ) + 1)) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).differentiableAt.hasDerivAt
  have harg : HasDerivAt (fun x : ℝ => 2 + 2 * Real.log x / ((n : ℝ) + 1))
      (2 / (((n : ℝ) + 1) * r)) r := by
    have hlog := Real.hasDerivAt_log hr.ne'
    have h1 := ((hlog.const_mul 2).div_const ((n : ℝ) + 1)).const_add 2
    refine h1.congr_deriv ?_
    field_simp
  exact (hphi.comp r harg).sub_const 1

private lemma deriv_smoothTransition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    (hcont.abs.continuousOn)
  refine ⟨|deriv Real.smoothTransition x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact hx₀ hx
  · have hzero : deriv Real.smoothTransition x = 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.deriv_eq]
        simp
      · have hev : Real.smoothTransition =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq]
        simp
    rw [hzero, abs_zero]
    exact abs_nonneg _

private lemma l2_bound_and_integrable (m : ℝ) (hm : -(1 / 4 : ℝ) ≤ m) (χ : ℝ → ℝ)
    (hχ_one : ∀ r ∈ Set.Ioc (0 : ℝ) 1, χ r = 1) (n : ℕ) :
    let w := fun r => cutPsi n r * χ r * r ^ tPlus m - χ r * r ^ tPlus m
    IntegrableOn (fun r => w r ^ 2) (Set.Ioi 0) ∧
    (∫ r in Set.Ioi (0 : ℝ), w r ^ 2) ≤ cCut n ^ 2 := by
  intro w
  have hw_eq : ∀ r, w r = cutEta n r * χ r * r ^ tPlus m := fun r => by
    dsimp only [w, cutEta]
    ring
  have hw_zero : ∀ r, cCut n ≤ r → w r = 0 := fun r hr => by
    rw [hw_eq, cutEta_eq_zero_of_ge hr, zero_mul, zero_mul]
  have hc1 : cCut n < 1 := cCut_lt_one n
  have hc0 : 0 < cCut n := cCut_pos n
  have hw_on_Ioc : ∀ r ∈ Set.Ioc (0 : ℝ) (cCut n), w r = cutEta n r * r ^ tPlus m := by
    intro r hr
    rw [hw_eq, hχ_one r ⟨hr.1, hr.2.trans hc1.le⟩, mul_one]
  have hw_bound : ∀ r ∈ Set.Ioc (0 : ℝ) (cCut n), w r ^ 2 ≤ cCut n := by
    intro r hr
    rw [hw_on_Ioc r hr, mul_pow]
    have heta_sq : cutEta n r ^ 2 ≤ 1 := by
      have h0 : 0 ≤ cutPsi n r := Real.smoothTransition.nonneg _
      have h1 : cutPsi n r ≤ 1 := Real.smoothTransition.le_one _
      have he : -1 ≤ cutEta n r ∧ cutEta n r ≤ 0 := by unfold cutEta; constructor <;> linarith
      nlinarith
    have hrpow : (r ^ tPlus m) ^ 2 ≤ cCut n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]
      have h2t : 1 ≤ tPlus m * 2 := by linarith [tPlus_ge_half hm]
      have hr1 : r ≤ 1 := hr.2.trans hc1.le
      calc r ^ (tPlus m * 2) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr.1 hr1 h2t
        _ = r := Real.rpow_one r
        _ ≤ cCut n := hr.2
    calc cutEta n r ^ 2 * (r ^ tPlus m) ^ 2 ≤ 1 * (r ^ tPlus m) ^ 2 :=
          mul_le_mul_of_nonneg_right heta_sq (sq_nonneg _)
      _ = (r ^ tPlus m) ^ 2 := one_mul _
      _ ≤ cCut n := hrpow
  have hcont : ContinuousOn (fun r => w r ^ 2) (Set.Ioc 0 (cCut n)) := by
    have heq : Set.EqOn (fun r => w r ^ 2) (fun r => (cutEta n r * r ^ tPlus m) ^ 2)
        (Set.Ioc 0 (cCut n)) := fun r hr => by dsimp only; rw [hw_on_Ioc r hr]
    refine ContinuousOn.congr ?_ heq
    refine ((contDiffOn_cutEta n).continuousOn.mono Set.Ioc_subset_Ioi_self |>.mul
      ((contDiffOn_rpow_Ioi (tPlus m)).continuousOn.mono Set.Ioc_subset_Ioi_self)).pow 2
  have hint_Ioc : IntegrableOn (fun r => w r ^ 2) (Set.Ioc 0 (cCut n)) := by
    have hconst : IntegrableOn (fun _ : ℝ => cCut n) (Set.Ioc 0 (cCut n)) :=
      integrableOn_const (by simp)
    refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hw_bound r hr
  have hint_Ioi_c : IntegrableOn (fun r => w r ^ 2) (Set.Ioi (cCut n)) := by
    refine (integrableOn_zero (s := Set.Ioi (cCut n))).congr_fun ?_ measurableSet_Ioi
    intro r hr
    dsimp only
    rw [hw_zero r hr.le]
    ring
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (cCut n) ∪ Set.Ioi (cCut n) := by
    ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hr; by_cases h : r ≤ cCut n
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hr, _⟩ | hr); exact hr; exact hc0.trans hr
  have hint_Ioi : IntegrableOn (fun r => w r ^ 2) (Set.Ioi 0) := by
    rw [hunion]
    exact hint_Ioc.union hint_Ioi_c
  refine ⟨hint_Ioi, ?_⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (cCut n)) (Set.Ioi (cCut n)) :=
    Set.disjoint_left.mpr fun r hr1 hr2 => not_lt_of_ge hr1.2 hr2
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi_c]
  have hzero_int : (∫ r in Set.Ioi (cCut n), w r ^ 2) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro r hr
    rw [hw_zero r hr.le]
    ring
  rw [hzero_int, add_zero]
  have hconst : IntegrableOn (fun _ : ℝ => cCut n) (Set.Ioc 0 (cCut n)) :=
    integrableOn_const (by simp)
  calc (∫ r in Set.Ioc (0 : ℝ) (cCut n), w r ^ 2)
      ≤ ∫ r in Set.Ioc (0 : ℝ) (cCut n), cCut n := by
        refine setIntegral_mono_on hint_Ioc hconst measurableSet_Ioc fun r hr => hw_bound r hr
    _ = (volume (Set.Ioc (0 : ℝ) (cCut n))).toReal * cCut n := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ = cCut n ^ 2 := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero, sq]

private lemma opA_support_and_bound (m : ℝ) (hm : -(1 / 4 : ℝ) ≤ m) (χ : ℝ → ℝ)
    (hχ_one : ∀ r ∈ Set.Ioc (0 : ℝ) 1, χ r = 1) (C : ℝ) (_hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) (n : ℕ) :
    let w := fun r => cutPsi n r * χ r * r ^ tPlus m - χ r * r ^ tPlus m
    IntegrableOn (fun r => w r * opA m w r) (Set.Ioi 0) ∧
    0 ≤ (∫ r in Set.Ioi (0 : ℝ), w r * opA m w r) ∧
    (∫ r in Set.Ioi (0 : ℝ), w r * opA m w r) ≤
      4 * C ^ 2 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + Real.log 2) := by
  intro w
  set l : ℝ := aCut n / 2
  set u : ℝ := (cCut n + 1) / 2
  have ha0 : 0 < aCut n := aCut_pos n
  have hac : aCut n < cCut n := aCut_lt_cCut n
  have hc1 : cCut n < 1 := cCut_lt_one n
  have hl0 : 0 < l := by positivity
  have hla : l < aCut n := by dsimp [l]; linarith
  have hcu : cCut n < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hlu : l < u := hla.trans (hac.trans hcu)
  have hw_eq : ∀ r, w r = cutEta n r * χ r * r ^ tPlus m := fun r => by
    dsimp only [w, cutEta]; ring
  have hw_Ioo01 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, w r = cutEta n r * r ^ tPlus m := fun r hr => by
    rw [hw_eq, hχ_one r ⟨hr.1, hr.2.le⟩, mul_one]
  -- On (0, aCut n), w(r) = -r^tPlus, so opA m w r = 0
  have hopA_left : ∀ r ∈ Set.Ioo (0 : ℝ) (aCut n), opA m w r = 0 := by
    intro r hr
    have hev : w =ᶠ[nhds r] (fun x : ℝ => -(x ^ tPlus m)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      rw [hw_Ioo01 x ⟨hx.1, hx.2.trans (hac.trans hc1)⟩, cutEta_eq_neg_one_of_le hx.1 hx.2.le]
      ring
    have hev_deriv : deriv w =ᶠ[nhds r] (fun x : ℝ => -(tPlus m * x ^ (tPlus m - 1))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      have hevx : w =ᶠ[nhds x] (fun y : ℝ => -(y ^ tPlus m)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        rw [hw_Ioo01 y ⟨hy.1, hy.2.trans (hac.trans hc1)⟩, cutEta_eq_neg_one_of_le hy.1 hy.2.le]
        ring
      rw [hevx.deriv_eq]
      exact (hasDerivAt_rpow_of_pos hx.1 (tPlus m)).neg.deriv
    have h2 : deriv (deriv w) r = -(tPlus m * (tPlus m - 1) * r ^ (tPlus m - 2)) := by
      rw [hev_deriv.deriv_eq]
      have hd := (((hasDerivAt_rpow_of_pos hr.1 (tPlus m - 1)).const_mul (tPlus m)).neg).deriv
      have hfn : (fun x : ℝ => -(tPlus m * x ^ (tPlus m - 1))) = -fun y => tPlus m * y ^ (tPlus m - 1) :=
        rfl
      rw [hfn, hd, show tPlus m - 1 - 1 = tPlus m - 2 by ring]
      ring
    unfold opA
    rw [h2, hev.eq_of_nhds, neg_neg]
    have hpow : r ^ tPlus m / r ^ 2 = r ^ (tPlus m - 2) := by
      rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hr.1]
    have hm_eq := tPlus_mul_sub_one hm
    calc tPlus m * (tPlus m - 1) * r ^ (tPlus m - 2) + m / r ^ 2 * -(r ^ tPlus m)
        = m * r ^ (tPlus m - 2) - m * (r ^ tPlus m / r ^ 2) := by rw [hm_eq]; ring
      _ = 0 := by rw [hpow, sub_self]
  -- On (cCut n, ∞), w(r) = 0
  have hw_right : ∀ r ∈ Set.Ioi (cCut n), w r * opA m w r = 0 := fun r hr => by
    rw [hw_eq, cutEta_eq_zero_of_ge hr.le, zero_mul, zero_mul, zero_mul]
  -- Continuity of w * opA m w on (0, 1)
  have hcont_Ioo : ContinuousOn (fun r => w r * opA m w r) (Set.Ioo 0 1) := by
    set v : ℝ → ℝ := fun r => cutEta n r * r ^ tPlus m
    have hv_diff : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v (Set.Ioo 0 1) :=
      ((contDiffOn_cutEta n).mono Set.Ioo_subset_Ioi_self).mul
        ((contDiffOn_rpow_Ioi (tPlus m)).mono Set.Ioo_subset_Ioi_self)
    have hcongr_w : ∀ r ∈ Set.Ioo (0 : ℝ) 1, w r = v r := hw_Ioo01
    have hcongr_d2 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv w) r = deriv (deriv v) r := by
      intro r hr
      have hev2 : deriv w =ᶠ[nhds r] deriv v := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
        have hevx : w =ᶠ[nhds x] v := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
          exact hw_Ioo01 y hy
        exact hevx.deriv_eq
      exact hev2.deriv_eq
    have heq_op : Set.EqOn (fun r => w r * opA m w r)
        (fun r => v r * (-deriv (deriv v) r + m / r ^ 2 * v r)) (Set.Ioo 0 1) := by
      intro r hr
      dsimp only [opA]
      rw [hcongr_w r hr, hcongr_d2 r hr]
    refine ContinuousOn.congr ?_ heq_op
    have hv0 : ContinuousOn v (Set.Ioo 0 1) := hv_diff.continuousOn
    have hv2 : ContinuousOn (deriv (deriv v)) (Set.Ioo 0 1) := by
      have h1 : ContDiffOn ℝ ((1 : ℕ∞) + 1) v (Set.Ioo 0 1) :=
        hv_diff.of_le (by exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))
      have h2 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (deriv v) (Set.Ioo 0 1) :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h1 |>.2.2
      exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp h2 |>.2.2).continuousOn
    have hinv2 : ContinuousOn (fun r : ℝ => m / r ^ 2) (Set.Ioo 0 1) :=
      continuousOn_const.div (continuousOn_pow 2) fun r hr => pow_ne_zero 2 hr.1.ne'
    exact hv0.mul (hv2.neg.add (hinv2.mul hv0))
  have hIcc_sub : Set.Icc l u ⊆ Set.Ioo 0 1 := fun r hr =>
    ⟨hl0.trans_le hr.1, hr.2.trans_lt hu1⟩
  have hint_Icc : IntegrableOn (fun r => w r * opA m w r) (Set.Icc l u) volume :=
    (hcont_Ioo.mono hIcc_sub).integrableOn_Icc
  have hint_Ioc_lu : IntegrableOn (fun r => w r * opA m w r) (Set.Ioc l u) volume :=
    hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_Ioc_l : IntegrableOn (fun r => w r * opA m w r) (Set.Ioc 0 l) volume := by
    refine (integrableOn_zero (s := Set.Ioc 0 l)).congr_fun ?_ measurableSet_Ioc
    intro r hr
    dsimp only
    rw [hopA_left r ⟨hr.1, hr.2.trans_lt hla⟩, mul_zero]
  have hint_Ioi_u : IntegrableOn (fun r => w r * opA m w r) (Set.Ioi u) volume := by
    refine (integrableOn_zero (s := Set.Ioi u)).congr_fun ?_ measurableSet_Ioi
    intro r hr
    exact (hw_right r (hcu.trans hr)).symm
  have hunion1 : Set.Ioi (0 : ℝ) = (Set.Ioc 0 l ∪ Set.Ioc l u) ∪ Set.Ioi u := by
    ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
    · intro hr
      by_cases h1 : r ≤ l
      · exact Or.inl (Or.inl ⟨hr, h1⟩)
      · by_cases h2 : r ≤ u
        · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | hr)
      · exact hr
      · exact hl0.trans hr
      · exact (hl0.trans hlu).trans hr
  have hint_Ioi : IntegrableOn (fun r => w r * opA m w r) (Set.Ioi 0) := by
    rw [hunion1]
    exact (hint_Ioc_l.union hint_Ioc_lu).union hint_Ioi_u
  refine ⟨hint_Ioi, ?_⟩
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) l) (Set.Ioc l u) :=
    Set.disjoint_left.mpr fun r hr1 hr2 => not_lt_of_ge hr1.2 hr2.1
  have hdisj2 : Disjoint (Set.Ioc (0 : ℝ) l ∪ Set.Ioc l u) (Set.Ioi u) :=
    Set.disjoint_left.mpr fun r hr1 hr2 => by
      rcases hr1 with h1 | h2
      · exact not_lt_of_ge (h1.2.trans hlu.le) hr2
      · exact not_lt_of_ge h2.2 hr2
  have hzero1 : (∫ r in Set.Ioc (0 : ℝ) l, w r * opA m w r) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro r hr; rw [hopA_left r ⟨hr.1, hr.2.trans_lt hla⟩, mul_zero]
  have hzero2 : (∫ r in Set.Ioi u, w r * opA m w r) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero]
    intro r hr; exact hw_right r (hcu.trans hr)
  have hint_eq : (∫ r in Set.Ioi (0 : ℝ), w r * opA m w r) =
      ∫ r in l..u, w r * opA m w r := by
    rw [hunion1, setIntegral_union hdisj2 measurableSet_Ioi (hint_Ioc_l.union hint_Ioc_lu) hint_Ioi_u,
      setIntegral_union hdisj1 measurableSet_Ioc hint_Ioc_l hint_Ioc_lu,
      hzero1, hzero2, zero_add, add_zero, intervalIntegral.integral_of_le hlu.le]
  rw [hint_eq]
  -- Integration by parts on [l, u] ⊂ (0, 1)
  set t := tPlus m
  set dη := deriv (cutEta n)
  set d2η := deriv dη
  have hcd_η : ∀ r ∈ Set.Icc l u, ContDiffAt ℝ ((1 : ℕ∞) + 1) (cutEta n) r := fun r hr =>
    ((contDiffOn_cutEta n).contDiffAt (isOpen_Ioi.mem_nhds (hl0.trans_le hr.1))).of_le
      (by exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))
  have hd_η : ∀ r ∈ Set.Icc l u, HasDerivAt (cutEta n) (dη r) r := fun r hr =>
    ((hcd_η r hr).differentiableAt (by simp)).hasDerivAt
  have hd_dη : ∀ r ∈ Set.Icc l u, HasDerivAt dη (d2η r) r := by
    intro r hr
    have h1 : ContDiffAt ℝ 1 dη r := by
      have hcd_open : ContDiffOn ℝ ((1 : ℕ∞) + 1) (cutEta n) (Set.Ioi 0) :=
        (contDiffOn_cutEta n).of_le (by exact_mod_cast (le_top : ((1 : ℕ∞) + 1) ≤ ⊤))
      have hd_open : ContDiffOn ℝ 1 dη (Set.Ioi 0) :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hcd_open |>.2.2
      exact hd_open.contDiffAt (isOpen_Ioi.mem_nhds (hl0.trans_le hr.1))
    exact (h1.differentiableAt (by simp)).hasDerivAt
  have hIBP : ∀ r ∈ Set.Icc l u,
      w r * opA m w r =
        -(cutEta n r * d2η r * r ^ (2 * t) + 2 * t * cutEta n r * dη r * r ^ (2 * t - 1)) := by
    intro r hr
    have hr0 : 0 < r := hl0.trans_le hr.1
    have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hIcc_sub hr
    have hev_deriv : deriv w =ᶠ[nhds r]
        (fun x => dη x * x ^ t + cutEta n x * (t * x ^ (t - 1))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr01] with x hx
      have hevx : w =ᶠ[nhds x] (fun y => cutEta n y * y ^ t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hw_Ioo01 y hy
      rw [hevx.deriv_eq]
      have hxη : HasDerivAt (cutEta n) (dη x) x :=
        (((contDiffOn_cutEta n).contDiffAt (isOpen_Ioi.mem_nhds hx.1)).differentiableAt
          (by simp)).hasDerivAt
      exact (hxη.mul (hasDerivAt_rpow_of_pos hx.1 t)).deriv
    have hderiv2 : deriv (deriv w) r =
        d2η r * r ^ t + 2 * t * dη r * r ^ (t - 1) + t * (t - 1) * cutEta n r * r ^ (t - 2) := by
      rw [hev_deriv.deriv_eq]
      have hd_term1 : HasDerivAt (fun x => dη x * x ^ t)
          (d2η r * r ^ t + dη r * (t * r ^ (t - 1))) r :=
        (hd_dη r hr).mul (hasDerivAt_rpow_of_pos hr0 t)
      have hd_term2 : HasDerivAt (fun x => cutEta n x * (t * x ^ (t - 1)))
          (dη r * (t * r ^ (t - 1)) + cutEta n r * (t * ((t - 1) * r ^ (t - 1 - 1)))) r :=
        (hd_η r hr).mul ((hasDerivAt_rpow_of_pos hr0 (t - 1)).const_mul t)
      have hsum := (hd_term1.add hd_term2).deriv
      have hfn : (fun x => dη x * x ^ t + cutEta n x * (t * x ^ (t - 1))) =
          (fun x => dη x * x ^ t) + (fun x => cutEta n x * (t * x ^ (t - 1))) := rfl
      rw [hfn, hsum, show t - 1 - 1 = t - 2 by ring]
      ring
    have hpow1 : r ^ t * r ^ t = r ^ (2 * t) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have hpow2 : r ^ t * r ^ (t - 1) = r ^ (2 * t - 1) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have hpow3 : r ^ t / r ^ 2 * r ^ t = r ^ (2 * t - 2) := by
      rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, div_eq_mul_inv, ← Real.rpow_neg hr0.le,
        mul_assoc, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      ring_nf
    have hpow4 : r ^ t * r ^ (t - 2) = r ^ (2 * t - 2) := by
      rw [← Real.rpow_add hr0]; ring_nf
    have hm_eq := tPlus_mul_sub_one hm
    unfold opA
    rw [hw_Ioo01 r hr01, hderiv2]
    calc cutEta n r * r ^ t *
          (-(d2η r * r ^ t + 2 * t * dη r * r ^ (t - 1) +
            t * (t - 1) * cutEta n r * r ^ (t - 2)) + m / r ^ 2 * (cutEta n r * r ^ t))
        = -(cutEta n r * d2η r * (r ^ t * r ^ t) + 2 * t * cutEta n r * dη r * (r ^ t * r ^ (t - 1)))
          - t * (t - 1) * cutEta n r ^ 2 * (r ^ t * r ^ (t - 2))
          + m * cutEta n r ^ 2 * (r ^ t / r ^ 2 * r ^ t) := by ring
      _ = -(cutEta n r * d2η r * r ^ (2 * t) + 2 * t * cutEta n r * dη r * r ^ (2 * t - 1)) := by
          rw [hpow1, hpow2, hpow3, hpow4, hm_eq]; ring
  -- Primitive F(r) = -(cutEta n r * dη r * r^(2*t))
  set F : ℝ → ℝ := fun r => -(cutEta n r * dη r * r ^ (2 * t))
  have hF_deriv : ∀ r ∈ Set.uIcc l u,
      HasDerivAt F (w r * opA m w r - dη r ^ 2 * r ^ (2 * t)) r := by
    intro r hr
    rw [Set.uIcc_of_le hlu.le] at hr
    have hr0 : 0 < r := hl0.trans_le hr.1
    have h1 : HasDerivAt (fun x => cutEta n x * dη x) (dη r * dη r + cutEta n r * d2η r) r :=
      (hd_η r hr).mul (hd_dη r hr)
    have h2 : HasDerivAt (fun x => (cutEta n x * dη x) * x ^ (2 * t))
        ((dη r * dη r + cutEta n r * d2η r) * r ^ (2 * t) +
          (cutEta n r * dη r) * (2 * t * r ^ (2 * t - 1))) r :=
      h1.mul (hasDerivAt_rpow_of_pos hr0 (2 * t))
    refine h2.neg.congr_deriv ?_
    rw [hIBP r hr]
    ring
  have hint_dη2 : IntervalIntegrable (fun r => dη r ^ 2 * r ^ (2 * t)) volume l u := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hlu.le]
    have hdη_cont : ContinuousOn dη (Set.Icc l u) := by
      have hcd_open : ContDiffOn ℝ ((0 : ℕ∞) + 1) (cutEta n) (Set.Ioi 0) :=
        (contDiffOn_cutEta n).of_le (by exact_mod_cast (le_top : ((0 : ℕ∞) + 1) ≤ ⊤))
      have hd_open : ContinuousOn dη (Set.Ioi 0) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hcd_open).2.2.continuousOn
      exact hd_open.mono fun r hr => hl0.trans_le hr.1
    have hrpow_cont : ContinuousOn (fun r : ℝ => r ^ (2 * t)) (Set.Icc l u) :=
      (contDiffOn_rpow_Ioi (2 * t)).continuousOn.mono fun r hr => hl0.trans_le hr.1
    exact (hdη_cont.pow 2).mul hrpow_cont
  have hint_wA : IntervalIntegrable (fun r => w r * opA m w r) volume l u :=
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hlu.le]; exact hcont_Ioo.mono hIcc_sub))
  have hint_diff : IntervalIntegrable (fun r => w r * opA m w r - dη r ^ 2 * r ^ (2 * t)) volume l u :=
    hint_wA.sub hint_dη2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_diff
  have hFl : F l = 0 := by
    have hev : cutEta n =ᶠ[nhds l] (fun _ => (-1 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hl0, hla⟩] with x hx
      exact cutEta_eq_neg_one_of_le hx.1 hx.2.le
    have hd0 : dη l = 0 := by
      dsimp only [dη]
      rw [hev.deriv_eq]
      simp
    simp [F, hd0]
  have hFu : F u = 0 := by
    have hcu0 : cutEta n u = 0 := cutEta_eq_zero_of_ge hcu.le
    simp [F, hcu0]
  rw [hFl, hFu, sub_zero] at hFTC
  have hint_eq2 : (∫ r in l..u, w r * opA m w r) = ∫ r in l..u, dη r ^ 2 * r ^ (2 * t) := by
    have h1 := intervalIntegral.integral_sub hint_wA hint_dη2
    linarith
  rw [hint_eq2]
  constructor
  · apply intervalIntegral.integral_nonneg hlu.le
    intro r hr
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hl0.trans_le hr.1).le _)
  · -- Upper bound on ∫ r in l..u, dη r ^ 2 * r ^ (2 * t)
    set B : ℝ := 4 * C ^ 2 / ((n : ℝ) + 1) ^ 2
    have hB0 : 0 ≤ B := by positivity
    have hbound : ∀ r ∈ Set.Icc l u,
        dη r ^ 2 * r ^ (2 * t) ≤ B * r⁻¹ := by
      intro r hr
      have hr0 : 0 < r := hl0.trans_le hr.1
      have hr1 : r ≤ 1 := hr.2.trans_lt hu1 |>.le
      have hdη_eq : dη r =
          deriv Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1)) *
            (2 / (((n : ℝ) + 1) * r)) := (hasDerivAt_cutEta hr0).deriv
      have hdη_sq : dη r ^ 2 ≤ B * (1 / r ^ 2) := by
        rw [hdη_eq, mul_pow]
        have hC2 : deriv Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1)) ^ 2 ≤ C ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
        have hnonneg : 0 ≤ (2 / (((n : ℝ) + 1) * r)) ^ 2 := sq_nonneg _
        calc deriv Real.smoothTransition (2 + 2 * Real.log r / ((n : ℝ) + 1)) ^ 2 *
              (2 / (((n : ℝ) + 1) * r)) ^ 2
            ≤ C ^ 2 * (2 / (((n : ℝ) + 1) * r)) ^ 2 := mul_le_mul_of_nonneg_right hC2 hnonneg
          _ = B * (1 / r ^ 2) := by dsimp [B]; field_simp; norm_num
      have h2t : 1 ≤ 2 * t := by
        dsimp [t]
        linarith [tPlus_ge_half hm]
      have hrpow : r ^ (2 * t) ≤ r := by
        calc r ^ (2 * t) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 h2t
          _ = r := Real.rpow_one r
      calc dη r ^ 2 * r ^ (2 * t) ≤ (B * (1 / r ^ 2)) * r :=
            mul_le_mul hdη_sq hrpow (Real.rpow_nonneg hr0.le _) (by positivity)
        _ = B * r⁻¹ := by field_simp
    have hint_inv : IntervalIntegrable (fun r : ℝ => B * r⁻¹) volume l u := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hlu.le]
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun r hr h0 => by
        have hpos : 0 < r := hl0.trans_le hr.1
        exact hpos.ne' h0)
    have hint_mono : (∫ r in l..u, dη r ^ 2 * r ^ (2 * t)) ≤ ∫ r in l..u, B * r⁻¹ := by
      apply intervalIntegral.integral_mono_on hlu.le hint_dη2 hint_inv hbound
    have hlog_int : (∫ r in l..u, B * r⁻¹) = B * (Real.log u - Real.log l) := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos hl0 (hl0.trans hlu),
        Real.log_div (hl0.trans hlu).ne' hl0.ne']
    have hlog_bound : Real.log u - Real.log l ≤ (n : ℝ) + 1 + Real.log 2 := by
      have hlu_lt : Real.log u < 0 := Real.log_neg (hl0.trans hlu) hu1
      have hll : Real.log l = -((n : ℝ) + 1) - Real.log 2 := by
        dsimp [l, aCut]
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      linarith
    calc (∫ r in l..u, dη r ^ 2 * r ^ (2 * t))
        ≤ ∫ r in l..u, B * r⁻¹ := hint_mono
      _ = B * (Real.log u - Real.log l) := hlog_int
      _ ≤ B * ((n : ℝ) + 1 + Real.log 2) := mul_le_mul_of_nonneg_left hlog_bound hB0

theorem OMA.solution : type_of% @OMA.S_mo_413854.main := by
  intro m hm χ hχ_diff _hχ_Icc hχ_one ⟨R, _hRpos, hχ_zero⟩
  obtain ⟨C, hC0, hC⟩ := deriv_smoothTransition_bound
  refine ⟨fun n r => cutPsi n r * χ r * r ^ tPlus m, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((contDiffOn_cutPsi n).mul hχ_diff).mul (contDiffOn_rpow_Ioi (tPlus m))
  · intro n
    refine ⟨aCut n, max (aCut n) R, aCut_pos n, le_max_left _ _, fun r hr hrad => ?_⟩
    dsimp only
    rcases hrad with hlt | hgt
    · rw [cutPsi_eq_zero_of_le hr hlt.le, zero_mul, zero_mul]
    · have hRle : R ≤ r := le_trans (le_max_right _ _) hgt.le
      rw [hχ_zero r hRle, mul_zero, zero_mul]
  · intro n
    exact ⟨(l2_bound_and_integrable m hm χ hχ_one n).1,
      (opA_support_and_bound m hm χ hχ_one C hC0 hC n).1⟩
  · have h1 : Tendsto (fun n : ℕ => cCut n ^ 2) atTop (nhds 0) := by
      have hpow : ∀ n : ℕ, cCut n ^ 2 = Real.exp (-((n : ℝ) + 1)) := fun n => by
        dsimp [cCut]
        rw [← Real.exp_nat_mul]
        ring_nf
      simp_rw [hpow]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun n : ℕ => 4 * C ^ 2 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + Real.log 2))
        atTop (nhds 0) := by
      have heq : (fun n : ℕ => 4 * C ^ 2 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + Real.log 2)) =
          (fun n : ℕ => (4 * C ^ 2) * (((n : ℝ) + 1)⁻¹) + (4 * C ^ 2 * Real.log 2) * (((n : ℝ) + 1) ^ 2)⁻¹) := by
        ext n
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [heq]
      have hinv1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) atTop (nhds 0) := by
        have := hinv1.pow 2
        simpa [inv_pow] using this
      simpa using ((tendsto_const_nhds.mul hinv1).add (tendsto_const_nhds.mul hinv2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) ?_ ?_
    · intro n
      have hop := opA_support_and_bound m hm χ hχ_one C hC0 hC n
      have hnonneg1 : 0 ≤ ∫ r in Set.Ioi (0 : ℝ), (cutPsi n r * χ r * r ^ tPlus m - χ r * r ^ tPlus m) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun r _ => sq_nonneg _
      exact add_nonneg hnonneg1 hop.2.1
    · intro n
      exact add_le_add (l2_bound_and_integrable m hm χ hχ_one n).2
        (opA_support_and_bound m hm χ hχ_one C hC0 hC n).2.2
