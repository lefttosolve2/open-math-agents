import OMAStatements.S_mse_2668341

open Filter OnePoint Set Uniformity
open scoped Topology Pointwise NNReal
open OMA.S_mse_2668341

namespace OMA.MSE2668341Proof

noncomputable local instance : UniformSpace Sphere := uniformSpaceOfCompactR1
private theorem eventually_cocompact_ne_zero : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
  exact isCompact_singleton.compl_mem_cocompact

private theorem sphereInv_at_zero :
    ContinuousAt (fun z : ℂ => sphereInv (↑z)) 0 := by
  have hlim : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := by
    exact self_mem_nhdsWithin
  rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
  constructor
  · have h := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
      (hlim.mono_right cocompact_le_coclosedCompact)
    have h' : Tendsto (fun z : ℂ => sphereInv (↑z)) (𝓝[≠] 0) (𝓝 ∞) := h.congr' (by
      filter_upwards [hne] with z hz
      simp [sphereInv, hz])
    simpa [sphereInv] using h'
  · exact tendsto_pure_nhds _ _

theorem continuous_sphereInv : Continuous sphereInv := by
  rw [OnePoint.continuous_iff]
  constructor
  · have hlim : Tendsto (Inv.inv : ℂ → ℂ) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have h := OnePoint.continuous_coe.continuousAt.tendsto.comp hlim
    apply h.congr'
    rw [coclosedCompact_eq_cocompact]
    filter_upwards [eventually_cocompact_ne_zero] with z hz
    simp [sphereInv, hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      exact sphereInv_at_zero
    · have hlim : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : Sphere)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      apply hlim.congr
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [sphereInv, hw]

theorem continuous_rationalPart (t : ℕ) (ht : 0 < t) :
    Continuous (rationalPart t) := by
  have htrans : Continuous (OnePoint.map (fun z : ℂ => z + 1)) :=
    (Homeomorph.addRight (1 : ℂ)).onePointCongr.continuous
  have hpow : Continuous (OnePoint.map (fun z : ℂ => z ^ t)) := by
    apply OnePoint.continuous_map (continuous_id.pow t)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded ht.ne'
  exact continuous_sphereInv.comp (hpow.comp htrans)

private theorem continuous_twist : Continuous (fun p : Regular × ℂ => twist p.1 p.2) := by
  change Continuous (Complex.equivRealProdCLM.symm ∘
    (fun p : Regular × ℂ => (Real.sin p.1 * p.2.im, Real.cos p.1 * p.2.re)))
  apply Complex.equivRealProdCLM.symm.continuous.comp
  apply Continuous.prodMk
  · exact (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst)).mul
      (Complex.continuous_im.comp continuous_snd)
  · exact (Real.continuous_cos.comp (continuous_subtype_val.comp continuous_fst)).mul
      (Complex.continuous_re.comp continuous_snd)

private theorem twist_lower (a : ℝ) (z : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (hs : d ≤ |Real.sin a|) (hc : d ≤ |Real.cos a|) :
    d * ‖z‖ ≤ 2 * ‖twist a z‖ := by
  have hr : d * |z.re| ≤ ‖twist a z‖ := calc
    _ ≤ |Real.cos a| * |z.re| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ = |(twist a z).im| := (abs_mul _ _).symm
    _ ≤ _ := Complex.abs_im_le_norm _
  have hi : d * |z.im| ≤ ‖twist a z‖ := calc
    _ ≤ |Real.sin a| * |z.im| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = |(twist a z).re| := (abs_mul _ _).symm
    _ ≤ _ := Complex.abs_re_le_norm _
  have h := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) hd
  rw [mul_add] at h
  linarith

theorem continuous_jointTwist :
    Continuous (fun p : Regular × Sphere => p.2.map (twist p.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, z⟩
  induction z using OnePoint.rec with
  | coe z =>
    change Tendsto (fun p : Regular × Sphere => p.2.map (twist p.1))
      (𝓝 (a, (z : Sphere))) (𝓝 (↑(twist a z) : Sphere))
    rw [nhds_prod_eq, OnePoint.nhds_coe_eq, Filter.prod_map_right, tendsto_map'_iff]
    have h : Continuous (fun p : Regular × ℂ => (↑(twist p.1 p.2) : Sphere)) :=
      OnePoint.continuous_coe.comp continuous_twist
    have ht := h.continuousAt (x := (a, z))
    rw [ContinuousAt, nhds_prod_eq] at ht
    exact ht
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, Filter.prod_sup, tendsto_sup]
    constructor
    · let d : ℝ := min |Real.sin a| |Real.cos a| / 2
      have hd : 0 < d := div_pos (lt_min (abs_pos.mpr a.property.1) (abs_pos.mpr a.property.2)) (by norm_num)
      have hs : d < |Real.sin a| := by
        dsimp [d]
        have := min_le_left |Real.sin a| |Real.cos a|
        have := abs_pos.mpr a.property.1
        linarith
      have hc : d < |Real.cos a| := by
        dsimp [d]
        have := min_le_right |Real.sin a| |Real.cos a|
        have := abs_pos.mpr a.property.2
        linarith
      have hs' : ∀ᶠ b : Regular in 𝓝 a, d < |Real.sin b| :=
        ((Real.continuous_sin.comp continuous_subtype_val).abs.continuousAt).eventually (lt_mem_nhds hs)
      have hc' : ∀ᶠ b : Regular in 𝓝 a, d < |Real.cos b| :=
        ((Real.continuous_cos.comp continuous_subtype_val).abs.continuousAt).eventually (lt_mem_nhds hc)
      have hnorm : Tendsto (fun p : Regular × ℂ => ‖p.2‖) (𝓝 a ×ˢ coclosedCompact ℂ) atTop := by
        rw [coclosedCompact_eq_cocompact]
        exact tendsto_norm_cocompact_atTop.comp tendsto_snd
      have hbound : Tendsto (fun p : Regular × ℂ => ‖twist p.1 p.2‖)
          (𝓝 a ×ˢ coclosedCompact ℂ) atTop := by
        apply tendsto_atTop_mono' _ _ (hnorm.const_mul_atTop (show 0 < d / 2 by positivity))
        filter_upwards [tendsto_fst.eventually hs', tendsto_fst.eventually hc'] with p hps hpc
        have h := twist_lower p.1 p.2 hd.le hps.le hpc.le
        linarith
      have htwist : Tendsto (fun p : Regular × ℂ => twist p.1 p.2)
          (𝓝 a ×ˢ coclosedCompact ℂ) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hbound ⊢
        exact tendsto_norm_atTop_iff_cobounded.mp hbound
      rw [Filter.prod_map_right, tendsto_map'_iff]
      exact OnePoint.tendsto_coe_infty.comp htwist
    · change Tendsto (fun p : Regular × Sphere => p.2.map (twist p.1)) (𝓝 a ×ˢ pure ∞) (𝓝 ∞)
      refine (tendsto_const_nhds (x := (∞ : Sphere))).congr' ?_
      filter_upwards [tendsto_snd.eventually (show ∀ᶠ z : Sphere in pure ∞, z = ∞ by simp)]
        with p hp
      simp [hp]

theorem continuous_lifted (t : ℕ) (ht : 0 < t) :
    Continuous (fun p : Regular × Sphere => lifted p.1 t p.2) :=
  continuous_jointTwist.comp (continuous_fst.prodMk (continuous_rationalPart t ht |>.comp continuous_snd))

private theorem continuous_finiteStep_at (t : ℕ) {a : ℝ} {z : ℂ} (hz : z ≠ -1) :
    ContinuousAt (fun p : ℝ × ℂ => finiteStep p.1 t p.2) (a, z) := by
  have hn : (z + 1) ^ t ≠ 0 := pow_ne_zero _ (by intro h; exact hz (eq_neg_of_add_eq_zero_left h))
  have hv : ContinuousAt (fun p : ℝ × ℂ => 1 / (p.2 + 1) ^ t) (a, z) := by
    exact continuousAt_const.div ((continuous_snd.continuousAt.add continuousAt_const).pow t) hn
  have hs := (Real.continuous_sin.comp continuous_fst).continuousAt (x := (a, z))
  have hc := (Real.continuous_cos.comp continuous_fst).continuousAt (x := (a, z))
  have hr := Complex.continuous_re.continuousAt.comp hv
  have hi := Complex.continuous_im.continuousAt.comp hv
  change ContinuousAt (Complex.equivRealProdCLM.symm ∘
    fun p : ℝ × ℂ =>
      (Real.sin p.1 * (1 / (p.2 + 1) ^ t : ℂ).im,
       Real.cos p.1 * (1 / (p.2 + 1) ^ t : ℂ).re)) (a, z)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((hs.mul hi).prodMk (hc.mul hr))

theorem continuous_phaseStep (a : ℝ) (t : ℕ) : Continuous (phaseStep a t) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : z.val ≠ -1 := by simpa using z.property 0
  exact (continuous_finiteStep_at t (a := a) hz).comp₂
    (g := fun _ : AvailablePhase a t => a) (h := Subtype.val)
    continuousAt_const continuous_subtype_val.continuousAt

theorem continuous_phaseOrbit (a : ℝ) (t n : ℕ) : Continuous (phaseOrbit a t n) := by
  exact OnePoint.continuous_coe.comp
    (continuous_subtype_val.comp ((continuous_phaseStep a t).iterate n))

theorem continuous_parameterOrbit (t n : ℕ) : Continuous (parameterOrbit t n) := by
  suffices ∀ n : ℕ, Continuous (fun a : AvailableParameter t => (finiteStep a.val t)^[n] 0) by
    exact OnePoint.continuous_coe.comp (this n)
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply continuous_iff_continuousAt.mpr
    intro a
    simp only [Function.iterate_succ_apply']
    exact (continuous_finiteStep_at t (a := a.val) (a.property n)).comp₂
      (g := Subtype.val) (h := fun b : AvailableParameter t => (finiteStep b.val t)^[n] 0)
      continuous_subtype_val.continuousAt ih.continuousAt

private theorem equicontinuousAt_prev {X : Type*} [TopologicalSpace X]
    {f : X → X} {c : X → Sphere} {x : X}
    (hf : Continuous f) (hc : Continuous c)
    (h : EquicontinuousAt (fun n y => c (f^[n] y)) (f x)) :
    EquicontinuousAt (fun n y => c (f^[n] y)) x := by
  intro U hU
  have h0 : ∀ᶠ y in 𝓝 x, (c x, c y) ∈ U :=
    hc.continuousAt.eventually (UniformSpace.ball_mem_nhds (c x) hU)
  have ht := hf.continuousAt (x := x) |>.eventually (h U hU)
  filter_upwards [h0, ht] with y hy hty n
  cases n with
  | zero => exact hy
  | succ n => simpa only [Function.iterate_succ_apply] using hty n

theorem phaseFatou_backward (a : ℝ) (t : ℕ) :
    (phaseStep a t) ⁻¹' fatou (phaseOrbit a t) ⊆ fatou (phaseOrbit a t) := by
  apply interior_maximal _ (isOpen_interior.preimage (continuous_phaseStep a t))
  intro z hz
  exact equicontinuousAt_prev (continuous_phaseStep a t)
    (OnePoint.continuous_coe.comp continuous_subtype_val) (interior_subset hz)

theorem supported_at_zero (t : ℕ) :
    ∀ z : ℂ, z ≠ -1 → ∀ n : ℕ, (finiteStep 0 t)^[n] z ≠ -1 := by
  intro z hz n
  cases n with
  | zero => exact hz
  | succ n =>
    rw [Function.iterate_succ_apply']
    intro h
    have bad := congrArg Complex.re h
    simp [finiteStep, twist] at bad

theorem lifted_on_finite (a : Regular) (t : ℕ) (z : ℂ) (hz : z ≠ -1) :
    lifted a t (↑z) = ↑(finiteStep a t z) := by
  have hn : (z + 1) ^ t ≠ 0 := pow_ne_zero _ (by intro h; exact hz (eq_neg_of_add_eq_zero_left h))
  simp [lifted, rationalPart, sphereInv, hn, finiteStep, one_div]

theorem positiveInteger_regular (a : ℕ) (ha : 0 < a) :
    Real.sin a ≠ 0 ∧ Real.cos a ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have hk0 : k ≠ 0 := by
      intro hk0
      subst k
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
      have hzero : (0 : ℝ) = a := by simpa only [Int.cast_zero, zero_mul] using hk
      exact (ne_of_lt ha0) hzero
    apply irrational_pi.ne_rational (a : ℤ) k
    push_cast
    apply (eq_div_iff (Int.cast_ne_zero.mpr hk0)).2
    linarith
  · intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
    have hk0 : (2 * k + 1 : ℤ) ≠ 0 := by omega
    apply irrational_pi.ne_rational (2 * (a : ℤ)) (2 * k + 1)
    push_cast
    have hne : 2 * (k : ℝ) + 1 ≠ 0 := by exact_mod_cast hk0
    apply (eq_div_iff hne).2
    linarith

noncomputable def realStep (y : ℝ) : ℝ := 1 / (1 + y ^ 2)

theorem contracting_realStep : ContractingWith (3 / 4 : ℝ≥0) realStep := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hP : 0 < (1 + x ^ 2) * (1 + y ^ 2) := mul_pos hx hy
  have h₁ : |x| + |y| ≤ (3 / 4 : ℝ) * ((1 + x ^ 2) * (1 + y ^ 2)) := by
    nlinarith only [sq_nonneg (|x| - 2 / 3), sq_nonneg (|y| - 2 / 3), sq_abs x, sq_abs y,
      mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have h₂ := mul_le_mul_of_nonneg_right ((abs_add_le x y).trans h₁) (abs_nonneg (x - y))
  have he : realStep x - realStep y = -((x + y) * (x - y)) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    unfold realStep
    field_simp; ring
  rw [Real.dist_eq, Real.dist_eq, he, abs_div, abs_neg, abs_mul, abs_of_pos hP,
    div_le_iff₀ hP]
  norm_num
  nlinarith only [h₂]

noncomputable def imaginaryPoint (y : ℝ) : ℂ := ⟨0, y⟩

theorem zero_finiteStep (z : ℂ) : finiteStep 0 1 z = imaginaryPoint (finiteStep 0 1 z).im := by
  apply Complex.ext <;> simp [finiteStep, twist, imaginaryPoint]

theorem zero_finiteStep_imaginary (y : ℝ) :
    finiteStep 0 1 (imaginaryPoint y) = imaginaryPoint (realStep y) := by
  apply Complex.ext <;> simp [finiteStep, twist, imaginaryPoint, one_div, Complex.inv_re, Complex.normSq_apply,
    realStep, pow_two]

theorem convergence_zero_depth :
    ∃ q : ℝ, q ^ 3 + q = 1 ∧
      ∀ z : ℂ, Tendsto (fun n : ℕ => (finiteStep 0 1)^[n] z) atTop (𝓝 (imaginaryPoint q)) := by
  let q := ContractingWith.fixedPoint realStep contracting_realStep
  refine ⟨q, ?_, ?_⟩
  · have hq : realStep q = q := contracting_realStep.fixedPoint_isFixedPt
    unfold realStep at hq
    have hmul := (div_eq_iff (show 1 + q ^ 2 ≠ 0 by positivity)).mp hq
    nlinarith only [hmul]
  · intro z
    have hiter (n : ℕ) : (finiteStep 0 1)^[n + 1] z =
        imaginaryPoint (realStep^[n] (finiteStep 0 1 z).im) := by
      induction n with
      | zero => simpa using zero_finiteStep z
      | succ n ih =>
        rw [show n.succ + 1 = (n + 1).succ by omega, Function.iterate_succ_apply', ih,
          zero_finiteStep_imaginary, Function.iterate_succ_apply']
    have hcontinuous : Continuous imaginaryPoint := by
      change Continuous (Complex.equivRealProdCLM.symm ∘ fun y : ℝ => ((0 : ℝ), y))
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hlim := hcontinuous.continuousAt.tendsto.comp
      (contracting_realStep.tendsto_iterate_fixedPoint (finiteStep 0 1 z).im)
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact hlim.congr (fun n => (hiter n).symm)


end OMA.MSE2668341Proof

open OMA.MSE2668341Proof

theorem OMA.solution : type_of% @OMA.S_mse_2668341.main := by
  refine ⟨fun t ht => ⟨continuous_lifted t ht, fun a z => lifted_on_finite a t z⟩,
    fun a t => ⟨continuous_phaseOrbit a t, isOpen_interior, isOpen_interior.isClosed_compl,
      phaseFatou_backward a t⟩,
    fun t => ⟨continuous_parameterOrbit t, isOpen_interior, isOpen_interior.isClosed_compl⟩,
    supported_at_zero, positiveInteger_regular, ?_⟩
  obtain ⟨q, hq, h⟩ := convergence_zero_depth
  exact ⟨q, hq, fun z _ => h z⟩
