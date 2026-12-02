import OMAStatements.S_mo_177165
import Mathlib

open scoped Manifold ContDiff Topology
open Set Filter

theorem OMA177165_key {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℝ M] [ChartedSpace ℝ N] (f : M → N)
    (hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) (U : Set M) (hd : Dense U)
    (hloc : ∀ m ∈ U, ∀ᶠ y in 𝓝 m, f y = f m) (x0 : M) :
    ∀ᶠ y in 𝓝 x0, f y = f x0 := by
  have h0 := (contMDiffAt_iff.mp (hs x0))
  obtain ⟨hcont, hdiff⟩ := h0
  set φ := chartAt ℝ x0 with hφ
  set ψ := chartAt ℝ (f x0) with hψ
  set g : ℝ → ℝ := fun t => ψ (f (φ.symm t)) with hg
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ] at hdiff
  have hd1 : ContDiffAt ℝ 1 g (φ x0) := hdiff.of_le (by exact_mod_cast le_top)
  have hx0 : x0 ∈ φ.source := mem_chart_source ℝ x0
  have ht0 : φ x0 ∈ φ.target := φ.map_source hx0
  have hsymm0 : φ.symm (φ x0) = x0 := φ.left_inv hx0
  have hfc : ContinuousAt (fun t => f (φ.symm t)) (φ x0) := by
    apply ContinuousAt.comp (g := f)
    · rw [hsymm0]; exact hcont
    · exact φ.continuousAt_symm ht0
  have hev : ∀ᶠ t in 𝓝 (φ x0), t ∈ φ.target ∧ f (φ.symm t) ∈ ψ.source ∧ ContDiffAt ℝ 1 g t := by
    have hA : ∀ᶠ t in 𝓝 (φ x0), t ∈ φ.target := φ.open_target.mem_nhds ht0
    have hB : ∀ᶠ t in 𝓝 (φ x0), f (φ.symm t) ∈ ψ.source := by
      apply hfc.preimage_mem_nhds
      rw [hsymm0]; exact ψ.open_source.mem_nhds (mem_chart_source ℝ (f x0))
    exact hA.and (hB.and (hd1.eventually (by simp)))
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set B := Metric.ball (φ x0) ε with hBdef
  have hgB : ContDiffOn ℝ 1 g B := fun t ht => (hB t ht).2.2.contDiffWithinAt
  have hderc : ContinuousOn (deriv g) B :=
    hgB.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  have hder0 : ∀ t ∈ B, deriv g t = 0 := by
    intro t ht
    by_contra hne
    -- an interval J around t where g is injective
    have hJ : ∃ δ > 0, Metric.ball t δ ⊆ B ∧ InjOn g (Metric.ball t δ) := by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : ∀ᶠ s in 𝓝 t, s ∈ B ∧ deriv g s < 0 :=
          (show ∀ᶠ s in 𝓝 t, s ∈ B from Metric.isOpen_ball.mem_nhds ht).and
            ((hderc.continuousAt (Metric.isOpen_ball.mem_nhds ht)).eventually (gt_mem_nhds hneg))
        obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.mp this
        refine ⟨δ, hδ, fun s hs => (hJ s hs).1, ?_⟩
        refine (strictAntiOn_of_deriv_neg (convex_ball t δ) ?_ ?_).injOn
        · exact (hgB.continuousOn.mono fun s hs => (hJ s hs).1)
        · intro s hs; rw [interior_eq_iff_isOpen.mpr Metric.isOpen_ball] at hs; exact (hJ s hs).2
      · have : ∀ᶠ s in 𝓝 t, s ∈ B ∧ 0 < deriv g s :=
          (show ∀ᶠ s in 𝓝 t, s ∈ B from Metric.isOpen_ball.mem_nhds ht).and
            ((hderc.continuousAt (Metric.isOpen_ball.mem_nhds ht)).eventually (lt_mem_nhds hpos))
        obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.mp this
        refine ⟨δ, hδ, fun s hs => (hJ s hs).1, ?_⟩
        refine (strictMonoOn_of_deriv_pos (convex_ball t δ) ?_ ?_).injOn
        · exact (hgB.continuousOn.mono fun s hs => (hJ s hs).1)
        · intro s hs; rw [interior_eq_iff_isOpen.mpr Metric.isOpen_ball] at hs; exact (hJ s hs).2
    obtain ⟨δ, hδ, hJB, hinj⟩ := hJ
    set J := Metric.ball t δ
    have hJt : J ⊆ φ.target := fun s hs => (hB s (hJB hs)).1
    have hV : IsOpen (φ.symm '' J) := φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball hJt
    obtain ⟨m, hmV, hmU⟩ :=
      hd.inter_open_nonempty _ hV ⟨φ.symm t, t, Metric.mem_ball_self hδ, rfl⟩
    obtain ⟨s, hsJ, rfl⟩ := hmV
    have hev2 : ∀ᶠ r in 𝓝 s, f (φ.symm r) = f (φ.symm s) ∧ r ∈ J :=
      ((φ.continuousAt_symm (hJt hsJ)).eventually (hloc _ hmU)).and
        (show ∀ᶠ r in 𝓝 s, r ∈ J from Metric.isOpen_ball.mem_nhds hsJ)
    obtain ⟨r, ⟨hr1, hr2⟩, hrs⟩ := ((hev2.filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin).exists (f := 𝓝[≠] s)
    apply hrs
    apply hinj hr2 hsJ
    simp only [hg, hr1]
  have hconst : ∀ t ∈ B, g t = g (φ x0) := fun t ht =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (hgB.differentiableOn (by simp)) (fun s hs => hder0 s hs) ht (Metric.mem_ball_self hε)
  have hφc : ∀ᶠ y in 𝓝 x0, φ y ∈ B :=
    (φ.continuousAt hx0).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hsrc : ∀ᶠ y in 𝓝 x0, y ∈ φ.source := φ.open_source.mem_nhds hx0
  filter_upwards [hφc, hsrc] with y hy1 hy2
  have h1 := hconst _ hy1
  have h2 := (hB _ hy1).2.1
  rw [φ.left_inv hy2] at h2
  simp only [hg, φ.left_inv hy2, hsymm0] at h1
  exact ψ.injOn h2 (mem_chart_source ℝ (f x0)) h1

noncomputable def OMA177165_q (n : ℕ) : ℝ := ((Denumerable.ofNat ℚ n : ℚ) : ℝ)

noncomputable def OMA177165_K : Set ℝ := Icc 0 1 \ ⋃ n : ℕ, Metric.ball (OMA177165_q n) ((1/8) * (1/2) ^ n)

theorem OMA177165_K_closed : IsClosed OMA177165_K :=
  isClosed_Icc.sdiff (isOpen_iUnion fun _ => Metric.isOpen_ball)

theorem OMA177165_K_dense : Dense OMA177165_Kᶜ := by
  refine Rat.denseRange_cast.mono ?_
  rintro _ ⟨q, rfl⟩ hq
  apply hq.2
  obtain ⟨n, hn⟩ : ∃ n, Denumerable.ofNat ℚ n = q := ⟨_, Denumerable.ofNat_encode q⟩
  refine mem_iUnion.mpr ⟨n, ?_⟩
  rw [OMA177165_q, hn]
  simp

theorem OMA177165_K_pos : 0 < MeasureTheory.volume OMA177165_K := by
  have h1 : MeasureTheory.volume (⋃ n : ℕ, Metric.ball (OMA177165_q n) ((1/8) * (1/2) ^ n)) ≤ 1/2 := by
    refine (MeasureTheory.measure_iUnion_le _).trans ?_
    simp only [Real.volume_ball]
    have hs : Summable (fun n : ℕ => 2 * ((1/8 : ℝ) * (1/2) ^ n)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    have : ∑' n : ℕ, 2 * ((1/8 : ℝ) * (1/2) ^ n) = 1/2 := by
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [this, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 := MeasureTheory.le_measure_sdiff (μ := MeasureTheory.volume) (s₁ := Icc (0:ℝ) 1)
    (s₂ := ⋃ n : ℕ, Metric.ball (OMA177165_q n) ((1/8) * (1/2) ^ n))
  rw [Real.volume_Icc] at h2
  refine lt_of_lt_of_le ?_ h2
  refine tsub_pos_of_lt (lt_of_le_of_lt h1 ?_)
  norm_num

theorem OMA177165_K_sub : OMA177165_K ⊆ Icc 0 1 := sdiff_subset

theorem OMA177165_K_int : MeasureTheory.Integrable (OMA177165_K.indicator (1 : ℝ → ℝ)) := by
  rw [MeasureTheory.integrable_indicator_iff OMA177165_K_closed.measurableSet]
  refine MeasureTheory.integrableOn_const ?_
  exact ((MeasureTheory.measure_mono OMA177165_K_sub).trans_lt (by simp)).ne

noncomputable def OMA177165_f (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, OMA177165_K.indicator (1 : ℝ → ℝ) t

theorem OMA177165_f_cont : Continuous OMA177165_f :=
  intervalIntegral.continuous_primitive (fun _ _ => OMA177165_K_int.intervalIntegrable) 0

theorem OMA177165_f_sub (a b : ℝ) : OMA177165_f b - OMA177165_f a = ∫ t in a..b, OMA177165_K.indicator (1 : ℝ → ℝ) t :=
  intervalIntegral.integral_interval_sub_left OMA177165_K_int.intervalIntegrable
    OMA177165_K_int.intervalIntegrable

theorem OMA177165_f_loc (x : ℝ) (hx : x ∈ OMA177165_Kᶜ) : ∀ᶠ y in 𝓝 x, OMA177165_f y = OMA177165_f x := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp OMA177165_K_closed.isOpen_compl x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  rw [← sub_eq_zero, OMA177165_f_sub]
  rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
  intro z hz
  have : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc hz) (by rw [← Real.dist_eq]; exact hy)
  simp [Set.indicator_of_notMem (hb this)]

theorem OMA177165_f_ne : OMA177165_f (-1) ≠ OMA177165_f 2 := by
  intro h
  have h1 := OMA177165_f_sub (-1) 2
  rw [h, sub_self, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_indicator_one OMA177165_K_closed.measurableSet,
    MeasureTheory.measureReal_restrict_apply OMA177165_K_closed.measurableSet] at h1
  have h2 : OMA177165_K ∩ Ioc (-1) 2 = OMA177165_K := by
    apply inter_eq_left.mpr
    intro z hz
    have := OMA177165_K_sub hz
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [h2] at h1
  have h3 : MeasureTheory.volume OMA177165_K ≠ ⊤ :=
    ((MeasureTheory.measure_mono OMA177165_K_sub).trans_lt (by simp)).ne
  have h4 := ENNReal.toReal_pos OMA177165_K_pos.ne' h3
  rw [MeasureTheory.measureReal_def] at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_177165.main := by
  intro H
  obtain ⟨c, d, -, -, hs⟩ := H ℝ ℝ ℝ ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩
    OMA177165_f OMA177165_f_cont
  have hloc := @OMA177165_key ℝ ℝ _ _ c d OMA177165_f hs OMA177165_Kᶜ OMA177165_K_dense OMA177165_f_loc
  have hlc : IsLocallyConstant OMA177165_f := (IsLocallyConstant.iff_eventually_eq OMA177165_f).mpr hloc
  exact OMA177165_f_ne (hlc.apply_eq_of_preconnectedSpace (-1) 2)
