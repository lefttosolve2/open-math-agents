import OMAStatements.S_mo_405514

open Filter Metric Set
open scoped Topology

noncomputable def OMA.sqE : OpenPartialHomeomorph ℂ ℂ :=
  (Complex.expOpenPartialHomeomorph.symm.trans
    (Homeomorph.mulLeft₀ (2:ℂ) two_ne_zero).toOpenPartialHomeomorph).trans
    Complex.expOpenPartialHomeomorph

lemma OMA.c1 : (Complex.expOpenPartialHomeomorph : ℂ → ℂ) = Complex.exp := rfl
lemma OMA.c2 : (Complex.expOpenPartialHomeomorph.symm : ℂ → ℂ) = Complex.log := rfl
lemma OMA.c3 : Complex.expOpenPartialHomeomorph.target = Complex.slitPlane := rfl
lemma OMA.c4 : Complex.expOpenPartialHomeomorph.source = {z : ℂ | z.im ∈ Ioo (-Real.pi) Real.pi} := rfl

lemma OMA.sqE_apply (z : ℂ) : OMA.sqE z = Complex.exp (2 * Complex.log z) := by
  simp [OMA.sqE, OMA.c1, OMA.c2]
lemma OMA.sqE_symm_apply (z : ℂ) : OMA.sqE.symm z = Complex.exp (2⁻¹ * Complex.log z) := by
  simp [OMA.sqE, OMA.c1, OMA.c2]
lemma OMA.mem_src : (1/2 : ℂ) ∈ OMA.sqE.source := by
  have h : (Complex.log (2⁻¹ : ℂ)).im = 0 := by
    have e : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.log_im, e]; exact Complex.arg_ofReal_of_nonneg (by norm_num)
  simp [OMA.sqE, OMA.c2, OMA.c3, OMA.c4, Complex.mem_slitPlane_iff, h, Real.pi_pos]
lemma OMA.sq_on_src (z : ℂ) (hz : z ∈ OMA.sqE.source) : OMA.sqE z = z ^ 2 := by
  have : z ≠ 0 := by
    simp [OMA.sqE, OMA.c2, OMA.c3, OMA.c4] at hz
    exact Complex.slitPlane_ne_zero hz.1
  rw [OMA.sqE_apply, two_mul, Complex.exp_add, Complex.exp_log this, sq]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405514.main) := by
  intro h
  have hsrc := OMA.mem_src
  have hq : OMA.sqE (1/2) = 1/4 := by rw [OMA.sq_on_src _ hsrc]; norm_num
  have hF : AnalyticAt ℂ (fun z => OMA.sqE z) (1/2) := by
    simp only [OMA.sqE_apply]
    exact (analyticAt_const.mul (analyticAt_clog (by simp [Complex.mem_slitPlane_iff]))).cexp
  have hI : AnalyticAt ℂ (fun w => OMA.sqE.symm w) (OMA.sqE (1/2)) := by
    simp only [OMA.sqE_symm_apply]
    rw [hq]
    exact (analyticAt_const.mul (analyticAt_clog (by simp [Complex.mem_slitPlane_iff]))).cexp
  obtain ⟨U, ε, Φ, hUo, hKU, hε, hΦ, h0, hev⟩ := h (closedBall 0 1) (isCompact_closedBall 0 1)
    (1/2) (by simp; norm_num) OMA.sqE hsrc hF hI 1
  have hcont : ContinuousAt (fun tz : ℂ × ℂ => OMA.sqE tz.2 + tz.1 * 1) ((0:ℂ), (1/2:ℂ)) := by
    apply ContinuousAt.add
    · exact (OMA.sqE.continuousAt hsrc).comp (f := Prod.snd) (x := ((0:ℂ), (1/2:ℂ))) continuous_snd.continuousAt
    · exact (continuous_fst.mul continuous_const).continuousAt
  have h1 : ∀ᶠ tz : ℂ × ℂ in 𝓝 ((0:ℂ), (1/2:ℂ)), OMA.sqE tz.2 + tz.1 * 1 ∈ OMA.sqE.target := by
    apply hcont.eventually_mem
    apply OMA.sqE.open_target.mem_nhds
    simpa using OMA.sqE.map_source hsrc
  have h2 : ∀ᶠ tz : ℂ × ℂ in 𝓝 ((0:ℂ), (1/2:ℂ)), tz.2 ∈ OMA.sqE.source :=
    continuous_snd.continuousAt.eventually_mem (OMA.sqE.open_source.mem_nhds hsrc)
  have hmain : ∀ᶠ tz : ℂ × ℂ in 𝓝 ((0:ℂ), (1/2:ℂ)), Φ tz ^ 2 = tz.2 ^ 2 + tz.1 := by
    filter_upwards [h1, h2, hev] with tz ht hs he
    rw [he, ← OMA.sq_on_src _ (OMA.sqE.map_target ht), OMA.sqE.right_inv ht,
      OMA.sq_on_src _ hs, mul_one]
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hmain
  set r : ℝ := min (min δ ε) 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    have := min_le_right (min δ ε) 1; linarith
  have hrδ : r < δ := by
    have := min_le_left (min δ ε) 1; have := min_le_left δ ε; linarith
  have hrε : r < ε := by
    have := min_le_left (min δ ε) 1; have := min_le_right δ ε; linarith
  have hr2 : r ^ 2 < r := by nlinarith
  set t : ℂ := -((r:ℂ) ^ 2) with ht
  have htn : ‖t‖ = r ^ 2 := by
    rw [ht, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  set f : ℂ → ℂ := fun z => Φ (t, z) with hfdef
  have hf : AnalyticOnNhd ℂ f (ball 0 1) := by
    intro z hz
    have hmem : (t, z) ∈ ball (0:ℂ) ε ×ˢ U := by
      refine ⟨?_, hKU (ball_subset_closedBall hz)⟩
      rw [mem_ball_zero_iff, htn]; linarith
    exact (hΦ _ hmem).comp (analyticAt_const.prod analyticAt_id)
  have hg : AnalyticOnNhd ℂ (fun z => f z ^ 2 - (z ^ 2 + t)) (ball 0 1) := by
    intro z hz
    exact ((hf z hz).pow 2).sub ((analyticAt_id.pow 2).add analyticAt_const)
  have hgz : (fun z => f z ^ 2 - (z ^ 2 + t)) =ᶠ[𝓝 (1/2 : ℂ)] 0 := by
    filter_upwards [ball_mem_nhds (1/2 : ℂ) hδ] with z hz
    have : dist (t, z) ((0:ℂ), (1/2:ℂ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hz⟩
      rw [dist_zero_right, htn]; linarith
    have := hδP this
    simp only [Pi.zero_apply, hfdef]
    rw [this]; ring
  have hEq := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
    (by simp; norm_num) hgz
  have hball : ∀ᶠ z in 𝓝 (r : ℂ), f z ^ 2 = z ^ 2 + t := by
    have hm : (r:ℂ) ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    filter_upwards [isOpen_ball.mem_nhds hm] with z hz
    have := hEq hz
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have hfr : f r = 0 := by
    have := hball.self_of_nhds
    rw [ht] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [this]; ring)
  have hrm : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hd1 : HasDerivAt (fun z => f z ^ 2) 0 r := by
    have h := ((hf _ hrm).differentiableAt.hasDerivAt).fun_pow 2
    rw [hfr] at h
    simpa using h
  have hd2 : HasDerivAt (fun z => f z ^ 2) (2 * (r:ℂ)) r := by
    have : HasDerivAt (fun z : ℂ => z ^ 2 + t) (2 * (r:ℂ)) r := by
      simpa using (hasDerivAt_pow 2 (r:ℂ)).add_const t
    exact this.congr_of_eventuallyEq hball
  have := hd1.unique hd2
  have : (r:ℂ) = 0 := by linear_combination -this / 2
  exact hr0.ne' (by exact_mod_cast this)
