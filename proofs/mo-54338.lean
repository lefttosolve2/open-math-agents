import OMAStatements.S_mo_54338

open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace OMA.P_mo_54338

noncomputable section

def wave (z : ℂ) : ℂ := Complex.sin (z * Real.pi)

theorem wave_contDiff : ContDiff ℂ ∞ wave :=
  Complex.contDiff_sin.comp (contDiff_id.mul contDiff_const)

theorem wave_zero (z : ℂ) : wave z = 0 ↔ ∃ n : ℤ, z = n := by
  unfold wave
  rw [Complex.sin_eq_zero_iff]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact exists_congr fun n => (mul_left_inj' hp)

def domain : TopologicalSpace.Opens ℂ :=
  ⟨{z | wave z ≠ 0}, isOpen_ne.preimage wave_contDiff.continuous⟩

theorem in_domain (z : ℂ) : z ∈ (domain : Set ℂ) ↔ wave z ≠ 0 := Iff.rfl

theorem in_domain_of_im (z : ℂ) (hz : z.im ≠ 0) : z ∈ (domain : Set ℂ) := by
  change wave z ≠ 0
  intro h
  obtain ⟨n, rfl⟩ := (wave_zero z).mp h
  exact hz (by simp)

theorem domain_connected : IsConnected (domain : Set ℂ) := by
  have he : (domain : Set ℂ) = (Set.range fun n : ℤ => (n : ℂ))ᶜ := by
    ext z
    rw [in_domain, ne_eq, wave_zero]
    simp only [mem_compl_iff, mem_range, eq_comm]
  rw [he]
  apply (countable_range _).isConnected_compl_of_one_lt_rank
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

theorem domain_nonempty : Nonempty domain :=
  nonempty_subtype.mpr domain_connected.nonempty

theorem domain_not_compact : NoncompactSpace domain := by
  constructor
  intro hc
  have hb := (hc.image (continuous_subtype_val : Continuous (Subtype.val : domain → ℂ))).isBounded
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  let z : ℂ := (r + 1 : ℝ) + Complex.I
  have hz : z ∈ (domain : Set ℂ) := in_domain_of_im _ (by simp [z])
  have hzr := hr (mem_image_of_mem Subtype.val (mem_univ (⟨z, hz⟩ : domain)))
  have hle : ‖z‖ ≤ r := by simpa [dist_zero_right] using hzr
  have hre : r + 1 ≤ ‖z‖ := by simpa only [z, Complex.add_re, Complex.ofReal_re,
    Complex.I_re, add_zero] using Complex.re_le_norm z
  linarith

theorem chart_value (e : OpenPartialHomeomorph domain ℂ) (he : e ∈ atlas ℂ domain)
    (z : domain) : e z = z := by
  obtain ⟨x, rfl⟩ := TopologicalSpace.Opens.chart_eq' domain_nonempty he
  rw [chartAt_self_eq]
  rfl

theorem chart_target (e : OpenPartialHomeomorph domain ℂ) (he : e ∈ atlas ℂ domain) :
    e.target = (domain : Set ℂ) := by
  obtain ⟨x, rfl⟩ := TopologicalSpace.Opens.chart_eq' domain_nonempty he
  rw [chartAt_self_eq]
  ext z
  simp [OpenPartialHomeomorph.subtypeRestr]

theorem chart_inverse (e : OpenPartialHomeomorph domain ℂ) (he : e ∈ atlas ℂ domain) :
    EqOn ((Subtype.val : domain → ℂ) ∘ e.symm) id (domain : Set ℂ) := by
  intro z hz
  have hzt : z ∈ e.target := by rwa [chart_target e he]
  exact (chart_value e he _).symm.trans (e.right_inv hzt)

def candidate (z : ℂ) : ℝ :=
  Complex.normSq z + Complex.normSq (wave z)⁻¹

theorem normSq_contDiff : ContDiff ℝ ∞ Complex.normSq := by
  change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem inv_wave_analyticOn : AnalyticOnNhd ℂ (fun z => (wave z)⁻¹) (domain : Set ℂ) :=
  fun _z hz => (Complex.analyticAt_sin.comp (analyticAt_id.mul analyticAt_const)).inv hz

theorem candidate_smooth : ContDiffOn ℝ ∞ candidate (domain : Set ℂ) := by
  unfold candidate
  exact normSq_contDiff.contDiffOn.add
    (normSq_contDiff.comp_contDiffOn
      ((inv_wave_analyticOn.contDiffOn domain.isOpen.uniqueDiffOn).restrict_scalars ℝ))

theorem candidate_level (a : ℝ) :
    {z | z ∈ (domain : Set ℂ) ∧ candidate z ≤ a} =
      {z | Complex.normSq z * Complex.normSq (wave z) + 1 ≤ a * Complex.normSq (wave z)} := by
  ext z
  change (wave z ≠ 0 ∧ candidate z ≤ a) ↔ _
  by_cases hz : wave z = 0
  · simp [hz, Complex.normSq_zero]
  · rw [and_iff_right hz]
    unfold candidate
    rw [map_inv₀]
    have hpos : 0 < Complex.normSq (wave z) := by
      simpa [Complex.normSq_eq_norm_sq] using (sq_pos_of_pos (norm_pos_iff.mpr hz))
    rw [← mul_le_mul_iff_of_pos_right hpos, add_mul, inv_mul_cancel₀ hpos.ne']
    rfl

theorem candidate_compact (a : ℝ) : IsCompact {z | z ∈ (domain : Set ℂ) ∧ candidate z ≤ a} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  constructor
  · rw [candidate_level]
    exact isClosed_le
      ((Complex.continuous_normSq.mul (Complex.continuous_normSq.comp wave_contDiff.continuous)).add
        continuous_const)
      (continuous_const.mul (Complex.continuous_normSq.comp wave_contDiff.continuous))
  · refine isBounded_closedBall (x := (0 : ℂ)) (r := max a 0 + 1) |>.subset ?_
    rintro z ⟨hz, hza⟩
    rw [mem_closedBall, dist_zero_right]
    have hh : ‖z‖ ^ 2 + ‖(wave z)⁻¹‖ ^ 2 ≤ a := by
      simpa [candidate, Complex.normSq_eq_norm_sq] using hza
    nlinarith [le_max_left a 0, norm_nonneg z, sq_nonneg ‖(wave z)⁻¹‖,
      sq_nonneg (‖z‖ - 1)]

theorem normSq_submean (g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) :
    Complex.normSq (g 0) ≤ Real.circleAverage (fun z => Complex.normSq (g z)) 0 r := by
  let h : ℂ → ℂ := fun z =>
    2 * star (g 0) * g z - Complex.normSq (g 0)
  have hd : DifferentiableOn ℂ h (closedBall 0 r) :=
    ((DifferentiableOn.const_mul hg _).sub_const _)
  have hi : CircleIntegrable h 0 r :=
    hd.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hr.le
  have hm : Real.circleAverage h 0 r = h 0 := by
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hr]
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hd
  have hre : (h 0).re = Complex.normSq (g 0) := by
    simp [h, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [← hre, ← hm]
  change Complex.reCLM (Real.circleAverage h 0 r) ≤ _
  rw [← Complex.reCLM.circleAverage_comp_comm hi]
  apply Real.circleAverage_mono
  · exact ((Complex.reCLM.continuous.comp_continuousOn hd.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable hr.le
  · exact ((Complex.continuous_normSq.comp_continuousOn hg.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable hr.le
  · intro z hz
    change (h z).re ≤ Complex.normSq (g z)
    simp [h, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg ((g z).re - (g 0).re), sq_nonneg ((g z).im - (g 0).im)]

theorem candidate_submean (x v : ℂ) (r : ℝ) (hr : 0 < r)
    (hx : ∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ (domain : Set ℂ)) :
    candidate x ≤ Real.circleAverage (fun z : ℂ => candidate (x + z • v)) 0 r := by
  let a : ℂ → ℂ := fun z => x + z • v
  let b : ℂ → ℂ := fun z => (wave (a z))⁻¹
  have ha : DifferentiableOn ℂ a (closedBall 0 r) := by
    exact (show Differentiable ℂ a by unfold a; fun_prop).differentiableOn
  have hb : DifferentiableOn ℂ b (closedBall 0 r) :=
    (inv_wave_analyticOn.differentiableOn).comp ha hx
  have hia : CircleIntegrable (fun z => Complex.normSq (a z)) 0 r :=
    ((Complex.continuous_normSq.comp_continuousOn ha.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable hr.le
  have hib : CircleIntegrable (fun z => Complex.normSq (b z)) 0 r :=
    ((Complex.continuous_normSq.comp_continuousOn hb.continuousOn).mono
      sphere_subset_closedBall).circleIntegrable hr.le
  change candidate x ≤ Real.circleAverage (fun z => Complex.normSq (a z) + Complex.normSq (b z)) 0 r
  rw [Real.circleAverage_fun_add hia hib]
  simpa [a, b, candidate] using add_le_add (normSq_submean a r hr ha) (normSq_submean b r hr hb)

theorem domain_exhaustion : OMA.S_mo_54338.Exhaustion (E := ℂ) (candidate ∘ Subtype.val : domain → ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [chart_target e he]
    exact candidate_smooth.congr fun z hz => congrArg candidate (chart_inverse e he hz)
  · intro e he x v r hr hx
    rw [chart_target e he] at hx
    have hx₀ := hx 0 (by simpa using hr.le)
    simp only [zero_smul, add_zero] at hx₀
    change candidate (e.symm x : ℂ) ≤ Real.circleAverage (fun z : ℂ =>
      candidate (e.symm (x + z • v) : ℂ)) 0 r
    rw [show (e.symm x : ℂ) = x from chart_inverse e he hx₀]
    refine le_trans (candidate_submean x v r hr hx) (le_of_eq ?_)
    symm
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    exact congrArg candidate (chart_inverse e he (hx z (sphere_subset_closedBall hz)))
  · intro a
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert candidate_compact a using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, hw⟩
    · rintro ⟨hz, hza⟩
      exact ⟨⟨z, hz⟩, hza, rfl⟩

/-- Closed sublevels of the function on the punctured plane, viewed in the plane. -/
def lower (f : ℂ → ℝ) (a : ℝ) : Set ℂ :=
  {z | z ∈ (domain : Set ℂ) ∧ f z ≤ a}

def upper (f : ℂ → ℝ) (B : Set ℂ) (a : ℝ) : Set ℂ :=
  {z ∈ B | z ∈ (domain : Set ℂ) → a ≤ f z}

def gradient (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 • (1 : ℂ) + fderiv ℝ f z Complex.I • Complex.I

theorem gradient_pos {f : ℂ → ℝ} {z : ℂ} (h : fderiv ℝ f z ≠ 0) :
    0 < fderiv ℝ f z (gradient f z) := by
  let d := fderiv ℝ f z
  have hne : d 1 ≠ 0 ∨ d Complex.I ≠ 0 := by
    by_contra! hh
    apply h
    ext w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
    calc d w = d (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg d hw
      _ = 0 := by simp only [map_add, map_smul, hh.1, hh.2, smul_zero, add_zero]
  change 0 < d (d 1 • (1 : ℂ) + d Complex.I • Complex.I)
  simp only [map_add, map_smul, smul_eq_mul]
  rcases hne with hne | hne
  · nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (d Complex.I)]
  · nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (d 1)]

theorem gradient_cont {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f (domain : Set ℂ)) :
    ContinuousOn (gradient f) (domain : Set ℂ) := by
  have hd := hf.continuousOn_fderiv_of_isOpen domain.isOpen (by simp)
  exact (hd.clm_apply continuousOn_const).smul continuousOn_const |>.add
    ((hd.clm_apply continuousOn_const).smul continuousOn_const)

theorem raise_compact {f : ℂ → ℝ} {R c : ℝ} {S : Set ℂ} {p q : ℂ}
    (hf : ContDiffOn ℝ ∞ f (domain : Set ℂ)) (hc : IsCompact (lower f (c + 1))) (hc₀ : IsCompact (lower f c))
    (hB : lower f (c + 1) ⊆ ball 0 R) (hS : IsCompact S)
    (hsub : S ⊆ upper f (closedBall 0 R) c)
    (hp : p ∉ (domain : Set ℂ)) (hq : q ∉ (domain : Set ℂ))
    (hreg : ∀ z ∈ (domain : Set ℂ), f z = c → fderiv ℝ f z ≠ 0) :
    ∃ T : ℂ → ℂ, Continuous T ∧ T p = p ∧ T q = q ∧
      T '' S ⊆ closedBall 0 R \ lower f c := by
  classical
  let V : ℂ → ℂ := fun z =>
    if z ∈ (domain : Set ℂ) then max 0 (c + 1 - f z) • gradient f z else 0
  have hVzero : ∀ z ∉ lower f (c + 1), V z = 0 := by
    intro z hz
    by_cases hu : z ∈ (domain : Set ℂ)
    · have hlt : c + 1 < f z := lt_of_not_ge (fun h => hz ⟨hu, h⟩)
      rw [show V z = _ from if_pos hu]
      simp [max_eq_left (show c + 1 - f z ≤ 0 by linarith)]
    · exact if_neg hu
  have hV : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ (domain : Set ℂ)
    · have hv : ContinuousOn (fun w => max 0 (c + 1 - f w) • gradient f w) (domain : Set ℂ) :=
        ((continuousOn_const (c := (0 : ℝ))).sup
          ((continuousOn_const (c := c + 1)).sub hf.continuousOn)).smul (gradient_cont hf)
      have h : ∀ᶠ w in 𝓝 z, w ∈ (domain : Set ℂ) := domain.isOpen.mem_nhds hz
      exact (hv z hz |>.continuousAt (domain.isOpen.mem_nhds hz)).congr
        (show (fun w => max 0 (c + 1 - f w) • gradient f w) =ᶠ[𝓝 z] V from
          h.mono fun _ hw => (if_pos hw).symm)
    · have h : ∀ᶠ w in 𝓝 z, w ∉ lower f (c + 1) :=
        hc.isClosed.isOpen_compl.mem_nhds (show z ∉ lower f (c + 1) from fun hz' => hz hz'.1)
      exact continuousAt_const.congr (show (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 z] V from
        h.mono fun w hw => (hVzero w hw).symm)
  let G : ℝ × ℂ → ℂ := fun tz => tz.2 + tz.1 • V tz.2
  have hG : Continuous G := continuous_snd.add (continuous_fst.smul (hV.comp continuous_snd))
  have G0 (z : ℂ) : G (0, z) = z := by simp [G]
  have hunif : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ z ∈ S, 0 < d →
      G (d, z) ∈ closedBall 0 R \ lower f c := by
    refine (hS.eventually_forall_of_forall_eventually
      (P := fun d z => z ∈ S → 0 < d → G (d, z) ∈ closedBall 0 R \ lower f c) ?_).mono
        (fun _ h z hz => h z hz hz)
    intro z hz
    by_cases hlow : z ∈ lower f (c + 1)
    · have hball : ∀ᶠ tz in 𝓝 ((0 : ℝ), z), G tz ∈ ball 0 R :=
        hG.continuousAt (isOpen_ball.mem_nhds (by rw [G0]; exact hB hlow))
      by_cases heq : f z = c
      · have hVz : V z = gradient f z := by
          rw [show V z = _ from if_pos hlow.1]
          simp [heq]
        have hpos : 0 < fderiv ℝ f z (V z) := by
          rw [hVz]
          exact gradient_pos (hreg z hlow.1 heq)
        have hin : ∀ᶠ tz in 𝓝 ((0 : ℝ), z), G tz ∈ (domain : Set ℂ) :=
          hG.continuousAt (domain.isOpen.mem_nhds (by rw [G0]; exact hlow.1))
        have hdiff : ContinuousAt (fun tz : ℝ × ℂ => fderiv ℝ f (G tz) (V tz.2)) (0, z) := by
          have hd := hf.continuousOn_fderiv_of_isOpen domain.isOpen (by simp)
          apply ContinuousAt.clm_apply _ (hV.comp continuous_snd).continuousAt
          have hAt : ContinuousAt (fderiv ℝ f) (G (0, z)) := by
            rw [G0]
            exact (hd z hlow.1).continuousAt (domain.isOpen.mem_nhds hlow.1)
          exact hAt.comp hG.continuousAt
        have hsign : ∀ᶠ tz : ℝ × ℂ in 𝓝 (0, z), G tz ∈ (domain : Set ℂ) ∧
            0 < fderiv ℝ f (G tz) (V tz.2) :=
          hin.and (hdiff.eventually (lt_mem_nhds (by simpa only [G0] using hpos)))
        obtain ⟨U, hU, W, hW, hrect⟩ := mem_nhds_prod_iff.mp hsign
        obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
        have hε' : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
        filter_upwards [hball, (show ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (-ε) ε from hε').prod_nhds
          (show ∀ᶠ w in 𝓝 z, w ∈ W from hW)] with tz htBall htW hzS htPos
        obtain ⟨t, w⟩ := tz
        have hder : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun a => f (G (a, w)))
            (fderiv ℝ f (G (s, w)) (V w)) s := by
          intro s hs
          have hsU := hεU (by simpa [Real.dist_eq, abs_lt] using hs)
          have hout : G (s, w) ∈ (domain : Set ℂ) := (hrect (show (s, w) ∈ U ×ˢ W from ⟨hsU, htW.2⟩)).1
          have hfd := (hf.differentiableOn (by simp) |>.differentiableAt
            (domain.isOpen.mem_nhds hout)).hasFDerivAt
          have hline := ((hasDerivAt_id s).smul_const (V w)).const_add w
          exact hfd.comp_hasDerivAt s (by simpa [G] using hline)
        have hm : StrictMonoOn (fun a => f (G (a, w))) (Ioo (-ε) ε) := by
          apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          · exact fun s hs => (hder s hs).continuousAt.continuousWithinAt
          · intro s hs
            rw [interior_Ioo] at hs
            rw [(hder s hs).deriv]
            have hsU := hεU (by simpa [Real.dist_eq, abs_lt] using hs)
            exact (hrect (show (s, w) ∈ U ×ˢ W from ⟨hsU, htW.2⟩)).2
        have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
        have hwDom : w ∈ (domain : Set ℂ) := by
          have hh : G (0, w) ∈ (domain : Set ℂ) :=
            (hrect (show ((0 : ℝ), w) ∈ U ×ˢ W from
              ⟨hεU (Metric.mem_ball_self hε), htW.2⟩)).1
          rwa [G0] at hh
        have hlt := hm h0 htW.1 htPos
        change f (G (0, w)) < f (G (t, w)) at hlt
        rw [G0] at hlt
        exact ⟨ball_subset_closedBall htBall, fun hl => (not_lt_of_ge hl.2) (lt_of_le_of_lt
          ((hsub hzS).2 hwDom) hlt)⟩
      · have hstrict : c < f z := lt_of_le_of_ne ((hsub hz).2 hlow.1) (Ne.symm heq)
        have hopen := hc₀.isClosed.isOpen_compl
        have hgt : ∀ᶠ tz in 𝓝 ((0 : ℝ), z), G tz ∉ lower f c :=
          hG.continuousAt (hopen.mem_nhds (by rw [G0]; exact fun h => (not_lt_of_ge h.2) hstrict))
        filter_upwards [hball, hgt] with tz ht hz' _ _
        exact ⟨ball_subset_closedBall ht, hz'⟩
    · have hnear : ∀ᶠ w in 𝓝 z, w ∉ lower f (c + 1) :=
        hc.isClosed.isOpen_compl.mem_nhds hlow
      filter_upwards [(Filter.Eventually.of_forall (fun _ : ℝ => True.intro) :
        ∀ᶠ d : ℝ in 𝓝 0, True).prod_nhds hnear] with tz htz hzS _
      have hGz : G tz = tz.2 := by simp [G, hVzero _ htz.2]
      rw [hGz]
      exact ⟨(hsub hzS).1, fun h => htz.2 ⟨h.1, by linarith [h.2]⟩⟩
  have hd : ∃ d : ℝ, 0 < d ∧ ∀ z ∈ S, G (d, z) ∈ closedBall 0 R \ lower f c := by
    have hp' : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
    exact ((hp'.and (hunif.filter_mono nhdsWithin_le_nhds)).mono
      (fun d h => ⟨h.1, fun z hz => h.2 z hz h.1⟩)).exists
  obtain ⟨d, -, hd⟩ := hd
  exact ⟨fun z => G (d, z), hG.comp (continuous_const.prodMk continuous_id),
    by simp [G, hVzero p (fun h => hp h.1)],
    by simp [G, hVzero q (fun h => hq h.1)], image_subset_iff.mpr hd⟩

theorem connected_intersection {ι : Type} [Nonempty ι] (S : ι → Set ℂ)
    (hdir : Directed (· ⊇ ·) S) (hcomp : ∀ i, IsCompact (S i))
    (hcon : ∀ i, IsConnected (S i)) : IsConnected (⋂ i, S i) := by
  let C := ⋂ i, S i
  have hcl : ∀ i, IsClosed (S i) := fun i => (hcomp i).isClosed
  refine ⟨IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir (fun i => (hcon i).nonempty) hcomp hcl, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hcl)]
  intro A B hA hB hcover hdis
  obtain ⟨U, W, hU, hW, hAU, hBW, hd⟩ := normal_separation hA hB hdis
  have hCW : C ⊆ U ∪ W := hcover.trans (union_subset_union hAU hBW)
  obtain ⟨i, hi⟩ : ∃ i, S i ⊆ U ∪ W := by
    by_contra! hh
    have hdir' : Directed (· ⊇ ·) (fun i => S i \ (U ∪ W)) := by
      intro i j
      obtain ⟨k, hki, hkj⟩ := hdir i j
      exact ⟨k, sdiff_subset_sdiff_left hki, sdiff_subset_sdiff_left hkj⟩
    have hn : ∀ i, (S i \ (U ∪ W)).Nonempty := fun i => not_subset.mp (hh i)
    have hcl' : ∀ i, IsClosed (S i \ (U ∪ W)) :=
      fun i => (hcl i).sdiff (hU.union hW)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hdir' hn (fun i => (hcomp i).of_isClosed_subset (hcl' i) sdiff_subset) hcl'
    have hzU := hCW (mem_iInter.mpr fun i => (mem_iInter.mp hz i).1)
    exact (mem_iInter.mp hz (Classical.choice ‹Nonempty ι›)).2 hzU
  have hs := (hcon i).isPreconnected.subset_or_subset hU hW hd hi
  rcases hs with hu | hw
  · left
    intro x hx
    exact (hcover hx).resolve_right fun hb => disjoint_left.mp hd (hu (mem_iInter.mp hx i)) (hBW hb)
  · right
    intro x hx
    exact (hcover hx).resolve_left fun ha => disjoint_left.mp hd (hAU ha) (hw (mem_iInter.mp hx i))

theorem upper_closed {f : ℂ → ℝ} {B : Set ℂ} (hB : IsClosed B)
    (hf : ContinuousOn f (domain : Set ℂ)) (a : ℝ) : IsClosed (upper f B a) := by
  have hOpen : IsOpen ((domain : Set ℂ) ∩ f ⁻¹' Iio a) :=
    hf.isOpen_inter_preimage domain.isOpen isOpen_Iio
  convert hB.sdiff hOpen using 1
  ext z
  simp [upper, not_lt]

theorem upper_antitone (f : ℂ → ℝ) (B : Set ℂ) : Antitone (upper f B) :=
  fun _ _ hab _ hz => ⟨hz.1, fun hu => hab.trans (hz.2 hu)⟩

theorem component_compact {B : Set ℂ} (hB : IsCompact B) {x : ℂ} (hx : x ∈ B) :
    IsCompact (connectedComponentIn B x) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem puncture (n : ℤ) : (n : ℂ) ∉ (domain : Set ℂ) :=
  fun h => (in_domain _).mp h ((wave_zero _).mpr ⟨n, rfl⟩)

theorem circle_avoids_punctures (n : ℤ) :
    sphere (n : ℂ) (1 / 2) ⊆ (domain : Set ℂ) := by
  intro z hz
  by_contra hn
  have hw : wave z = 0 := not_ne_iff.mp hn
  obtain ⟨m, rfl⟩ := (wave_zero z).mp hw
  have hh : ((|m - n| : ℤ) : ℝ) = 1 / 2 := by
    simpa only [mem_sphere, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast, Int.cast_abs]
      using hz
  have hm : (2 * |m - n| : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * ((|m - n| : ℤ) : ℝ) = 1 by linarith)
  omega

/-- A compact connected set of points strictly above a level stays above a slightly higher level. -/
theorem increase_level {f : ℂ → ℝ} {B S : Set ℂ} {c : ℝ}
    (hf : ContinuousOn f (domain : Set ℂ)) (hc : IsCompact (lower f (c + 1)))
    (hS : IsCompact S) (hsub : S ⊆ B \ lower f c) :
    ∃ t > c, S ⊆ upper f B t := by
  let A := S ∩ lower f (c + 1)
  have hA : IsCompact A := hS.inter_right hc.isClosed
  by_cases hne : A.Nonempty
  · obtain ⟨z, hz, hmin⟩ := hA.exists_isMinOn hne (hf.mono fun _ hw => hw.2.1)
    have hzc : c < f z := lt_of_not_ge fun h => (hsub hz.1).2 ⟨hz.2.1, h⟩
    refine ⟨f z, hzc, fun w hw => ⟨(hsub hw).1, fun hu => ?_⟩⟩
    by_cases h : f w ≤ c + 1
    · exact hmin ⟨hw, hu, h⟩
    · exact hz.2.2.trans (le_of_not_ge h)
  · refine ⟨c + 1, by linarith, fun w hw => ⟨(hsub hw).1, fun hu => ?_⟩⟩
    exact le_of_not_ge (fun h => hne ⟨w, hw, hu, h⟩)

/-- Every real smooth function with compact sublevels on this domain has arbitrarily high
critical values. The highest connection between two punctures cannot be regular. -/
theorem critical_above (f : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f (domain : Set ℂ))
    (hlevels : ∀ a : ℝ, IsCompact (lower f a)) (a : ℝ) :
    ∃ z ∈ (domain : Set ℂ), a ≤ f z ∧ fderiv ℝ f z = 0 := by
  by_contra! hno
  obtain ⟨r, hr, hrbound⟩ := (hlevels a).isBounded.subset_ball_lt 0 0
  obtain ⟨n, hn⟩ := exists_int_gt r
  let p : ℂ := (n : ℂ)
  let q : ℂ := ((n + 1 : ℤ) : ℂ)
  have hp : p ∉ (domain : Set ℂ) := puncture n
  have hq : q ∉ (domain : Set ℂ) := puncture (n + 1)
  let J := (fun x : ℝ => (x : ℂ)) '' Icc (n : ℝ) ((n : ℝ) + 1)
  have hconnJ : IsConnected J :=
    (isConnected_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).image _
      Complex.continuous_ofReal.continuousOn
  have hcompJ : IsCompact J := isCompact_Icc.image Complex.continuous_ofReal
  have hpJ : p ∈ J := ⟨n, ⟨le_rfl, by linarith⟩, by simp [p]⟩
  have hqJ : q ∈ J := ⟨(n : ℝ) + 1, ⟨by linarith, le_rfl⟩, by simp [q]⟩
  have hJlow : ∀ z ∈ J, z ∉ lower f a := by
    rintro _ ⟨x, hx, rfl⟩ hlow
    have hlt : ‖(x : ℂ)‖ < r := by
      simpa [dist_zero_right] using hrbound hlow
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.1])] at hlt
    linarith [hx.1]
  obtain ⟨b, hb⟩ : BddAbove (f '' sphere p (1 / 2)) :=
    ((isCompact_sphere p _).image_of_continuousOn
      (hf.continuousOn.mono (circle_avoids_punctures n))).bddAbove
  obtain ⟨R, -, hRJ⟩ := (hcompJ.union (hlevels (b + 1))).isBounded.subset_ball_lt 0 0
  let B := closedBall (0 : ℂ) R
  let F := upper f B
  have hFcompact (t : ℝ) : IsCompact (F t) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (upper_closed isClosed_closedBall hf.continuousOn t) (fun _ hz => hz.1)
  have hFp (t : ℝ) : p ∈ F t := ⟨ball_subset_closedBall (hRJ (Or.inl hpJ)), fun h => (hp h).elim⟩
  let K (t : ℝ) := connectedComponentIn (F t) p
  have hKanti : Antitone K := fun _ _ h => connectedComponentIn_mono p (upper_antitone f B h)
  have hKcomp (t : ℝ) : IsCompact (K t) := component_compact (hFcompact t) (hFp t)
  have hKconn (t : ℝ) : IsConnected (K t) := isConnected_connectedComponentIn_iff.mpr (hFp t)
  have hKp (t : ℝ) : p ∈ K t := mem_connectedComponentIn (hFp t)
  let D : Set ℝ := {t | q ∈ K t}
  have ha : a ∈ D := by
    apply hconnJ.isPreconnected.subset_connectedComponentIn hpJ _ hqJ
    intro z hz
    exact ⟨ball_subset_closedBall (hRJ (Or.inl hz)),
      fun hu => le_of_not_ge fun hl => hJlow z hz ⟨hu, hl⟩⟩
  have hdist : dist q p = 1 := by
    simp [dist_eq_norm, p, q]
  have hbelow : ∀ t ∈ D, t ≤ b := by
    intro t ht
    have hi := (hKconn t).isPreconnected.intermediate_value
      (hKp t) ht (continuous_id.dist (continuous_const (y := p))).continuousOn
    have hhalf : (1 / 2 : ℝ) ∈ Icc (dist p p) (dist q p) := by norm_num [hdist]
    obtain ⟨z, hz, heq⟩ := hi hhalf
    have hz' : z ∈ sphere p (1 / 2) := mem_sphere.mpr heq
    have htz : t ≤ f z := (connectedComponentIn_subset _ _ hz).2 (circle_avoids_punctures n hz')
    exact htz.trans (hb ⟨z, hz', rfl⟩)
  have hbound : BddAbove D := ⟨b, hbelow⟩
  let c := sSup D
  have hac : a ≤ c := le_csSup hbound ha
  have hcb : c ≤ b := csSup_le ⟨a, ha⟩ hbelow
  have hregular : ∀ z ∈ (domain : Set ℂ), f z = c → fderiv ℝ f z ≠ 0 := by
    intro z hz hzc
    exact hno z hz (hzc ▸ hac)
  let I := {t : ℝ // t < c}
  let i₀ : I := ⟨c - 1, by linarith⟩
  let : Nonempty I := ⟨i₀⟩
  let C : Set ℂ := ⋂ t : I, K t
  have hCC : IsConnected C := by
    apply connected_intersection (fun t : I => K t) _ (fun t => hKcomp t) (fun t => hKconn t)
    intro i j
    exact ⟨⟨max i.val j.val, max_lt i.2 j.2⟩,
      hKanti (le_max_left _ _), hKanti (le_max_right _ _)⟩
  have hCc : IsCompact C := (hKcomp i₀).of_isClosed_subset
    (isClosed_iInter fun t => (hKcomp t).isClosed) (iInter_subset _ i₀)
  have hCp : p ∈ C := mem_iInter.mpr (fun t => hKp t)
  have hCq : q ∈ C := by
    refine mem_iInter.mpr fun t => ?_
    obtain ⟨d, hd, htd⟩ := (lt_csSup_iff hbound ⟨a, ha⟩).mp t.2
    exact hKanti htd.le hd
  have hCF : C ⊆ F c := by
    intro z hz
    have hzF (t : I) : z ∈ F t := connectedComponentIn_subset _ _ (mem_iInter.mp hz t)
    refine ⟨(hzF i₀).1, fun hu => ?_⟩
    by_contra! hc
    let t : I := ⟨(f z + c) / 2, by linarith⟩
    have := (hzF t).2 hu
    change (f z + c) / 2 ≤ f z at this
    linarith
  have hRlow : lower f (c + 1) ⊆ ball 0 R := fun _ hz =>
    hRJ (Or.inr ⟨hz.1, by linarith [hz.2]⟩)
  obtain ⟨T, hT, hTp, hTq, hTC⟩ := raise_compact hf (hlevels (c + 1)) (hlevels c)
    hRlow hCc hCF hp hq hregular
  obtain ⟨t, hct, hTF⟩ := increase_level hf.continuousOn (hlevels (c + 1))
    (hCc.image hT) hTC
  have hpT : p ∈ T '' C := ⟨p, hCp, hTp⟩
  have hqT : q ∈ T '' C := ⟨q, hCq, hTq⟩
  have htD : t ∈ D := (hCC.image _ hT.continuousOn).isPreconnected.subset_connectedComponentIn
    hpT hTF hqT
  exact (not_lt_of_ge (le_csSup hbound htD)) hct

theorem chart_inverse_apply (e : OpenPartialHomeomorph domain ℂ) (he : e ∈ atlas ℂ domain)
    (x : domain) : e.symm (x : ℂ) = x :=
  Subtype.ext (chart_inverse e he x.property)

theorem no_compact_critical_set {f : domain → ℝ} (hf : OMA.S_mo_54338.Exhaustion (E := ℂ) f)
    {K : Set domain} (hK : IsCompact K) :
    ∃ x ∉ K, fderiv ℝ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = 0 := by
  let x₀ : domain := Classical.choice domain_nonempty
  let e := chartAt ℂ x₀
  have he : e ∈ atlas ℂ domain := chart_mem_atlas ℂ x₀
  let g : ℂ → ℝ := f ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g (domain : Set ℂ) := chart_target e he ▸ hf.1 e he
  have hgeq (x : domain) : g x = f x :=
    congrArg f (chart_inverse_apply e he x)
  have hlevels (a : ℝ) : IsCompact (lower g a) := by
    have hh := (hf.2.2 a).image (continuous_subtype_val : Continuous (Subtype.val : domain → ℂ))
    convert hh using 1
    ext z
    constructor
    · rintro ⟨hz, ha⟩
      let x : domain := ⟨z, hz⟩
      refine ⟨x, ?_, rfl⟩
      change f x ≤ a
      exact (hgeq x) ▸ ha
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, (hgeq x).trans_le hx⟩
  have hcont : Continuous f := by
    have hfg : f = g ∘ (Subtype.val : domain → ℂ) := funext fun x => (hgeq x).symm
    rw [hfg]
    exact hg.continuousOn.domRestrict
  obtain ⟨b, hb⟩ := (hK.image hcont).bddAbove
  obtain ⟨z, hz, hbz, hdz⟩ := critical_above g hg hlevels (b + 1)
  let x : domain := ⟨z, hz⟩
  have hx : x ∉ K := by
    intro hx
    have hle := hb (mem_image_of_mem f hx)
    have h' := hgeq x
    change g z = f x at h'
    linarith
  have hea := chart_mem_atlas ℂ x
  have heq : g =ᶠ[𝓝 z] f ∘ (chartAt ℂ x).symm := by
    have hw : ∀ᶠ w in 𝓝 z, w ∈ (domain : Set ℂ) := domain.isOpen.mem_nhds hz
    refine hw.mono fun w hw => ?_
    let y : domain := ⟨w, hw⟩
    change g y = f ((chartAt ℂ x).symm y)
    rw [chart_inverse_apply _ hea y]
    exact hgeq y
  refine ⟨x, hx, ?_⟩
  rw [chart_value _ hea]
  exact heq.fderiv_eq.symm.trans hdz

end
end OMA.P_mo_54338

open OMA.P_mo_54338 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54338.main) := by
  intro h
  let : NoncompactSpace domain := domain_not_compact
  obtain ⟨f, hf, K, hK, hreg⟩ := h ℂ domain ⟨_, domain_exhaustion⟩
  obtain ⟨x, hx, hzero⟩ := no_compact_critical_set hf hK
  exact hreg x hx hzero
