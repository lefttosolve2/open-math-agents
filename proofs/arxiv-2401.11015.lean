import OMAStatements.S_arxiv_2401_11015

namespace OMA.S_arxiv_2401_11015
open Set Complex
open scoped InnerProductSpace ComplexConjugate

private abbrev Spinor := WithLp 2 (ℂ × ℂ)
private abbrev Source := WithLp 2 (Spinor × ℝ)
private abbrev Target := WithLp 2 (ℝ × ℂ)

private abbrev a (x : Source) : ℂ := x.fst.fst
private abbrev b (x : Source) : ℂ := x.fst.snd
private abbrev z (x : Source) : ℝ := x.snd

private def source (a b : ℂ) (z : ℝ) : Source :=
  WithLp.toLp 2 (WithLp.toLp 2 (a, b), z)

private def target (s : ℝ) (w : ℂ) : Target := WithLp.toLp 2 (s, w)

private def radiusSq (a b : ℂ) : ℝ := normSq a + normSq b

private def hopf (x : Source) : Target :=
  target (normSq (a x) - normSq (b x)) (2 * a x * conj (b x))

private theorem source_norm_sq (u v : ℂ) (t : ℝ) :
    ‖source u v t‖ ^ 2 = radiusSq u v + t ^ 2 := by
  simp [source, radiusSq, WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm, Real.norm_eq_abs, sq_abs]

private theorem target_norm_sq (s : ℝ) (w : ℂ) :
    ‖target s w‖ ^ 2 = s ^ 2 + normSq w := by
  simp [target, WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm, Real.norm_eq_abs, sq_abs]

private theorem hopf_norm (x : Source) : ‖hopf x‖ = radiusSq (a x) (b x) := by
  have h : ‖hopf x‖ ^ 2 = (radiusSq (a x) (b x)) ^ 2 := by
    rw [hopf, target_norm_sq]
    simp only [radiusSq, normSq_mul, normSq_conj]
    have h2 : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
    rw [h2]
    ring
  have hr := add_nonneg (normSq_nonneg (a x)) (normSq_nonneg (b x))
  unfold radiusSq at h ⊢
  nlinarith [norm_nonneg (hopf x)]

private theorem hopf_analytic (x : Source) : AnalyticAt ℝ hopf x := by
  let aa := (WithLp.fstL 2 ℝ ℂ ℂ).comp (WithLp.fstL 2 ℝ Spinor ℝ)
  let bb := (WithLp.sndL 2 ℝ ℂ ℂ).comp (WithLp.fstL 2 ℝ Spinor ℝ)
  let pack := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).symm
  have ar := (reCLM.comp aa).analyticAt x
  have ai := (imCLM.comp aa).analyticAt x
  have br := (reCLM.comp bb).analyticAt x
  have bi := (imCLM.comp bb).analyticAt x
  have bc := (conjCLE.toContinuousLinearMap.comp bb).analyticAt x
  exact (pack.toContinuousLinearMap.analyticAt _).comp
    (((ar.mul ar).add (ai.mul ai)).sub ((br.mul br).add (bi.mul bi)) |>.prod
      (((analyticAt_const (v := (2 : ℂ))).mul (aa.analyticAt x)).mul bc))

private theorem hopf_deriv (x v : Source) :
    fderiv ℝ hopf x v =
      target (2 * ((v.fst.fst * conj (a x)).re - (v.fst.snd * conj (b x)).re))
        (2 * (v.fst.fst * conj (b x) + a x * conj v.fst.snd)) := by
  let aa := (WithLp.fstL 2 ℝ ℂ ℂ).comp (WithLp.fstL 2 ℝ Spinor ℝ)
  let bb := (WithLp.sndL 2 ℝ ℂ ℂ).comp (WithLp.fstL 2 ℝ Spinor ℝ)
  let pack := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).symm
  have ha := aa.hasFDerivAt (x := x)
  have hb := bb.hasFDerivAt (x := x)
  have hc := (conjCLE.toContinuousLinearMap.comp bb).hasFDerivAt (x := x)
  have hf := pack.hasFDerivAt.comp x
    ((ha.norm_sq.sub hb.norm_sq).prodMk ((ha.mul hc).const_mul (2 : ℂ)))
  have heq : (fun y : Source => pack (‖aa y‖ ^ 2 - ‖bb y‖ ^ 2, 2 * (aa y * conj (bb y)))) = hopf := by
    funext y
    simp [hopf, target, aa, bb, pack, Complex.sq_norm, mul_assoc]
  change HasFDerivAt (fun y : Source => pack (‖aa y‖ ^ 2 - ‖bb y‖ ^ 2, 2 * (aa y * conj (bb y)))) _ x at hf
  rw [heq] at hf
  rw [hf.fderiv]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).injective
  apply Prod.ext
  · simp [aa, bb, pack, target, mul_comm]
    ring
  · simp [aa, bb, pack, target]
    ring

private theorem radius_deriv (x v : Source) :
    fderiv ℝ Radial x v =
      2 * ((v.fst.fst * conj (a x)).re + (v.fst.snd * conj (b x)).re + z x * v.snd) := by
  rw [show (Radial : Source → ℝ) = fun x : Source => ‖(ContinuousLinearMap.id ℝ Source) x‖ ^ 2 by rfl]
  rw [((ContinuousLinearMap.id ℝ Source).hasFDerivAt.norm_sq (x := x)).fderiv]
  simp [WithLp.prod_inner_apply,
    mul_comm, add_assoc]
  ring

private theorem source_dim : Module.finrank ℝ Source = 5 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ Spinor ℝ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

private theorem target_dim : Module.finrank ℝ Target = 3 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]


private theorem source_eta (x : Source) : source (a x) (b x) (z x) = x := rfl

private theorem target_eta (y : Target) : target y.fst y.snd = y := rfl

private theorem hopf_nonzero (x : Source) (h : hopf x ≠ 0) :
    0 < radiusSq (a x) (b x) := by
  rw [← hopf_norm]
  exact norm_pos_iff.mpr h

private theorem hopf_lift (x : Source) (hx : hopf x ≠ 0) (y : Target) :
    ∃ u v : ℂ, ∀ t : ℝ, fderiv ℝ hopf x (source u v t) = y := by
  let r := radiusSq (a x) (b x)
  have hr : r ≠ 0 := (hopf_nonzero x hx).ne'
  refine ⟨(↑y.fst * a x + y.snd * b x) * ↑(1 / (2 * r)),
    (conj y.snd * a x - ↑y.fst * b x) * ↑(1 / (2 * r)), ?_⟩
  intro t
  rw [hopf_deriv, ← target_eta y]
  congr 1
  · simp only [source, WithLp.toLp_fst, WithLp.toLp_snd, mul_re, mul_im, ofReal_re, ofReal_im,
      conj_re, conj_im, add_re, add_im, sub_re, sub_im]
    field_simp
    unfold r radiusSq
    simp only [normSq_apply, target, WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  · apply Complex.ext <;>
      simp only [source, WithLp.toLp_fst, WithLp.toLp_snd, mul_re, mul_im, ofReal_re, ofReal_im,
        conj_re, conj_im, add_re, add_im, sub_re, sub_im, re_ofNat, im_ofNat] <;>
      field_simp <;> unfold r radiusSq <;>
      simp only [normSq_apply, target, WithLp.toLp_fst, WithLp.toLp_snd] <;> ring

private theorem milnor_hopf (ε₀ : ℝ) : IsMilnorRadius hopf ε₀ := by
  constructor
  · intro x _ h y
    obtain ⟨u, v, hv⟩ := hopf_lift x h y
    exact ⟨source u v 0, hv 0⟩
  · intro x _ hx hcl
    have hsubset : {y : Source | hopf y ≠ 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun w => (hopf w, Radial w)) y)} ⊆
        {y : Source | z y = 0} := by
      intro y hy
      change z y = 0
      by_contra hz
      apply hy.2
      intro goal
      obtain ⟨u, v, hv⟩ := hopf_lift y hy.1 goal.1
      let t := (goal.2 / 2 - ((u * conj (a y)).re + (v * conj (b y)).re)) / z y
      refine ⟨source u v t, ?_⟩
      have hderiv := ((hopf_analytic y).differentiableAt.hasFDerivAt).prodMk
        (show DifferentiableAt ℝ Radial y from
          ((ContinuousLinearMap.id ℝ Source).hasFDerivAt.norm_sq (x := y)).differentiableAt).hasFDerivAt
      rw [hderiv.fderiv]
      apply Prod.ext
      · exact hv t
      · change fderiv ℝ Radial y (source u v t) = goal.2
        rw [radius_deriv]
        change 2 * ((u * conj (a y)).re + (v * conj (b y)).re + z y * t) = goal.2
        dsimp [t]
        field_simp
        ring
    have hc : IsClosed {y : Source | z y = 0} :=
      isClosed_eq (WithLp.sndL 2 ℝ Spinor ℝ).continuous continuous_const
    have hz := (closure_minimal hsubset hc) hcl
    have hn := hopf_norm x
    rw [hx, norm_zero] at hn
    have han := normSq_nonneg (a x)
    have hbn := normSq_nonneg (b x)
    unfold radiusSq at hn
    have ha : a x = 0 := normSq_eq_zero.mp (by linarith)
    have hb : b x = 0 := normSq_eq_zero.mp (by linarith)
    rw [← source_eta x, ha, hb, show z x = 0 from hz]
    rfl


private def spin (u v : ℂ) : Spinor := WithLp.toLp 2 (u, v)

private def perp (q : Spinor) : Spinor := spin (-conj q.snd) (conj q.fst)

private def project (η : ℝ) (y : Target) (q : Spinor) : Spinor :=
  spin (↑(η + y.fst) * q.fst + y.snd * q.snd)
    (conj y.snd * q.fst + ↑(η - y.fst) * q.snd)

private theorem spin_norm_sq (q : Spinor) : ‖q‖ ^ 2 = radiusSq q.fst q.snd := by
  simp [WithLp.prod_norm_sq_eq_of_L2, Complex.sq_norm, radiusSq]

private theorem sphere_eq {η : ℝ} (y : Metric.sphere (0 : Target) η) :
    y.val.fst ^ 2 + normSq y.val.snd = η ^ 2 := by
  have hy := y.property
  rw [Metric.mem_sphere, dist_zero_right] at hy
  rw [← target_norm_sq, target_eta, hy]

private theorem proj_inner (η : ℝ) (y : Metric.sphere (0 : Target) η) (q : Spinor) :
    ‖project η y.val q‖ ^ 2 = 2 * η * ⟪q, project η y.val q⟫_ℝ := by
  have h := sphere_eq y
  simp only [normSq_apply] at h
  rw [spin_norm_sq]
  simp only [project, spin, radiusSq, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Complex.inner, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    add_re, add_im, normSq_apply]
  linear_combination
    (q.fst.re * q.fst.re + q.fst.im * q.fst.im + (q.snd.re * q.snd.re + q.snd.im * q.snd.im)) * h

private theorem proj_trace (η : ℝ) (y : Target) (q : Spinor) :
    ⟪q, project η y q⟫_ℝ + ⟪perp q, project η y (perp q)⟫_ℝ = 2 * η * ‖q‖ ^ 2 := by
  rw [spin_norm_sq]
  simp only [project, perp, spin, radiusSq, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Complex.inner, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    add_re, add_im, neg_re, neg_im, normSq_apply]
  ring

private theorem perp_inner (q : Spinor) : ⟪perp q, q⟫_ℝ = 0 := by
  simp only [perp, spin, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Complex.inner, mul_re, conj_re, conj_im, neg_re, neg_im]
  ring

private theorem proj_endpoint (η : ℝ) (y : Metric.sphere (0 : Target) η) (q : Spinor) (t : ℝ) :
    η • hopf (source (project η y.val q).fst (project η y.val q).snd t) =
      ‖project η y.val q‖ ^ 2 • y.val := by
  have h := sphere_eq y
  simp only [normSq_apply] at h
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).injective
  apply Prod.ext
  · change η * (normSq (project η y.val q).fst - normSq (project η y.val q).snd) =
      ‖project η y.val q‖ ^ 2 * y.val.fst
    rw [spin_norm_sq]
    simp only [project, spin, radiusSq, WithLp.toLp_fst, WithLp.toLp_snd, mul_re, mul_im,
      conj_re, conj_im, ofReal_re, ofReal_im, add_re, add_im, normSq_apply]
    linear_combination
      -((η + y.val.fst) * (q.fst.re * q.fst.re + q.fst.im * q.fst.im) -
        (η - y.val.fst) * (q.snd.re * q.snd.re + q.snd.im * q.snd.im)) * h
  · change (η : ℂ) * (2 * (project η y.val q).fst * conj (project η y.val q).snd) =
      (↑(‖project η y.val q‖ ^ 2) : ℂ) * y.val.snd
    rw [spin_norm_sq]
    apply Complex.ext <;>
      simp only [project, spin, radiusSq, WithLp.toLp_fst, WithLp.toLp_snd, mul_re, mul_im,
        conj_re, conj_im, ofReal_re, ofReal_im, add_re, add_im, normSq_apply, re_ofNat, im_ofNat]
    · linear_combination
        -(y.val.snd.re * (q.fst.re * q.fst.re + q.fst.im * q.fst.im +
          (q.snd.re * q.snd.re + q.snd.im * q.snd.im)) +
          2 * η * (q.fst.re * q.snd.re + q.fst.im * q.snd.im)) * h
    · linear_combination
        -(y.val.snd.im * (q.fst.re * q.fst.re + q.fst.im * q.fst.im +
          (q.snd.re * q.snd.re + q.snd.im * q.snd.im)) +
          2 * η * (q.fst.im * q.snd.re - q.fst.re * q.snd.im)) * h

private def direction (i : Fin 2) (q : Spinor) := if i = 0 then q else perp q

private noncomputable def blend (q v w : Spinor) (t : ℝ) : Spinor :=
  (1 - t)^2 • q + (t * (1 - t)) • v + t^2 • w

private theorem blend_nonzero (η : ℝ) (hη : 0 < η) (i : Fin 2) (q : Spinor) (hq : q ≠ 0)
    (y : Metric.sphere (0 : Target) η) (hp : project η y.val (direction i q) ≠ 0)
    (t : unitInterval) : blend q (direction i q) (project η y.val (direction i q)) t ≠ 0 := by
  by_cases ht : (t : ℝ) = 0
  · simpa [blend, ht] using hq
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hqv : 0 ≤ ⟪direction i q, q⟫_ℝ := by
      by_cases hi : i = 0
      · rw [direction, if_pos hi]; exact real_inner_self_nonneg
      · rw [direction, if_neg hi, perp_inner]
    have hproj := proj_inner η y (direction i q)
    have hpn := norm_pos_iff.mpr hp
    have hpositive : 0 < ⟪direction i q, project η y.val (direction i q)⟫_ℝ := by
      nlinarith [sq_pos_of_pos hpn]
    have hfirst := mul_nonneg (sq_nonneg (1 - (t : ℝ))) hqv
    have hsecond := mul_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
      (real_inner_self_nonneg (x := direction i q))
    have hthird := mul_pos (sq_pos_of_pos htpos) hpositive
    intro hzero
    have hinner := congrArg (fun w : Spinor => ⟪direction i q, w⟫_ℝ) hzero
    simp only [blend, inner_add_right, real_inner_smul_right, inner_zero_right] at hinner
    linarith


private noncomputable def normalize (η : ℝ) (q : Spinor) : Spinor :=
  (Real.sqrt η / ‖q‖) • q

private theorem normalize_norm (η : ℝ) (q : Spinor) (hq : q ≠ 0) :
    ‖normalize η q‖ = Real.sqrt η := by
  have hp := norm_pos_iff.mpr hq
  simp [normalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg, Real.sqrt_nonneg,
    hp.ne']

private theorem hopf_spin_smul (s : ℝ) (q : Spinor) (t : ℝ) :
    hopf (source (s • q).fst (s • q).snd t) = s ^ 2 • hopf (source q.fst q.snd t) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).injective
  apply Prod.ext
  · change normSq ((↑s : ℂ) * q.fst) - normSq ((↑s : ℂ) * q.snd) =
      s ^ 2 * (normSq q.fst - normSq q.snd)
    simp only [normSq_mul, normSq_ofReal]
    ring
  · change 2 * ((↑s : ℂ) * q.fst) * conj ((↑s : ℂ) * q.snd) =
      (↑(s ^ 2) : ℂ) * (2 * q.fst * conj q.snd)
    push_cast
    simp only [map_mul, conj_ofReal]
    ring

private theorem normalize_endpoint (η : ℝ) (hη : 0 < η)
    (y : Metric.sphere (0 : Target) η) (q : Spinor) (t : ℝ)
    (hq : project η y.val q ≠ 0) :
    hopf (source (normalize η (project η y.val q)).fst
      (normalize η (project η y.val q)).snd t) = y.val := by
  let v := project η y.val q
  change hopf (source (normalize η v).fst (normalize η v).snd t) = y.val
  rw [normalize, hopf_spin_smul]
  have hv := (norm_pos_iff.mpr hq).ne'
  have hs : (Real.sqrt η / ‖v‖) ^ 2 = (‖v‖ ^ 2)⁻¹ * η := by
    rw [div_pow, Real.sq_sqrt hη.le, div_eq_mul_inv, mul_comm]
  rw [hs, mul_smul]
  change (‖v‖ ^ 2)⁻¹ • (η • hopf (source v.fst v.snd t)) = y.val
  rw [proj_endpoint, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hv), one_smul]

private theorem continuous_source :
    Continuous (fun x : Spinor × ℝ => source x.1.fst x.1.snd x.2) := by
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ Spinor ℝ).symm.continuous

private theorem continuous_spin :
    Continuous (fun x : ℂ × ℂ => spin x.1 x.2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous

private theorem continuous_perp : Continuous perp := by
  exact continuous_spin.comp
    (((conjCLE.continuous.comp (WithLp.sndL 2 ℝ ℂ ℂ).continuous).neg).prodMk
      (conjCLE.continuous.comp (WithLp.fstL 2 ℝ ℂ ℂ).continuous))

private theorem continuous_direction (i : Fin 2) : Continuous (direction i) := by
  by_cases h : i = 0
  · convert (continuous_id : Continuous (id : Spinor → Spinor)) using 1
    funext q
    simp [direction, h]
  · convert continuous_perp using 1
    funext q
    simp [direction, h]

private theorem continuous_project (η : ℝ) :
    Continuous (fun x : Target × Spinor => project η x.1 x.2) := by
  let sx : Target × Spinor → ℝ := fun y => y.1.fst
  let wx : Target × Spinor → ℂ := fun y => y.1.snd
  let u : Target × Spinor → ℂ := fun y => y.2.fst
  let v : Target × Spinor → ℂ := fun y => y.2.snd
  have hsx : Continuous sx := (WithLp.fstL 2 ℝ ℝ ℂ).continuous.comp continuous_fst
  have hwx : Continuous wx := (WithLp.sndL 2 ℝ ℝ ℂ).continuous.comp continuous_fst
  have hu : Continuous u := (WithLp.fstL 2 ℝ ℂ ℂ).continuous.comp continuous_snd
  have hv : Continuous v := (WithLp.sndL 2 ℝ ℂ ℂ).continuous.comp continuous_snd
  exact continuous_spin.comp
    ((((ofRealCLM.continuous.comp (continuous_const.add hsx)).mul hu).add (hwx.mul hv)).prodMk
      (((conjCLE.continuous.comp hwx).mul hu).add
        ((ofRealCLM.continuous.comp (continuous_const.sub hsx)).mul hv)))

private def PlannerDomain (ε η : ℝ) (i : Fin 2) :
    Set (Tube hopf ε η × Metric.sphere (0 : Target) η) :=
  {p | project η p.2.val (direction i p.1.val.fst) ≠ 0}

private theorem continuous_chosen_projection (ε η : ℝ) (i : Fin 2) :
    Continuous (fun p : Tube hopf ε η × Metric.sphere (0 : Target) η =>
      project η p.2.val (direction i p.1.val.fst)) := by
  have hf : Continuous (fun p : Tube hopf ε η × Metric.sphere (0 : Target) η => p.1.val.fst) :=
    (WithLp.fstL 2 ℝ Spinor ℝ).continuous.comp (continuous_subtype_val.comp continuous_fst)
  exact (continuous_project η).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk ((continuous_direction i).comp hf))

private theorem planner_cover (ε η : ℝ) (hη : 0 < η) :
    (⋃ i, PlannerDomain ε η i) = univ := by
  apply Set.eq_univ_of_forall
  intro p
  rw [mem_iUnion]
  have hr : ‖p.1.val.fst‖ ^ 2 = η := by
    rw [spin_norm_sq, ← hopf_norm p.1.val]
    exact p.1.property.2
  by_cases h : project η p.2.val p.1.val.fst = 0
  · refine ⟨1, ?_⟩
    change project η p.2.val (direction 1 p.1.val.fst) ≠ 0
    intro h'
    have h'': project η p.2.val (perp p.1.val.fst) = 0 := by
      simpa [direction] using h'
    have hh := proj_trace η p.2.val p.1.val.fst
    rw [h, h'', inner_zero_right, inner_zero_right, hr] at hh
    nlinarith
  · exact ⟨0, by simpa [PlannerDomain, direction] using h⟩

private theorem planners_hopf (ε η : ℝ) (hη : 0 < η) : HasPlanners (TubeMap hopf ε η) 2 := by
  refine ⟨PlannerDomain ε η, fun i => isOpen_ne_fun (continuous_chosen_projection ε η i)
    continuous_const, planner_cover ε η hη, ?_⟩
  intro i
  let raw (p : PlannerDomain ε η i) (t : unitInterval) : Spinor :=
    blend p.val.1.val.fst (direction i p.val.1.val.fst)
      (project η p.val.2.val (direction i p.val.1.val.fst)) t
  have hraw (p : PlannerDomain ε η i) (t : unitInterval) : raw p t ≠ 0 := by
    apply blend_nonzero η hη
    · intro hz
      have he := hopf_norm p.val.1.val
      rw [show a p.val.1.val = 0 from congrArg (fun q : Spinor => q.fst) hz,
        show b p.val.1.val = 0 from congrArg (fun q : Spinor => q.snd) hz] at he
      rw [p.val.1.property.2] at he
      simp [radiusSq] at he
      exact hη.ne' he
    · exact p.property
  have hqnorm (p : PlannerDomain ε η i) :
      ‖p.val.1.val.fst‖ = Real.sqrt η := by
    have hr : ‖p.val.1.val.fst‖ ^ 2 = η := by
      rw [spin_norm_sq, ← hopf_norm p.val.1.val]
      exact p.val.1.property.2
    nlinarith [norm_nonneg p.val.1.val.fst, Real.sqrt_nonneg η, Real.sq_sqrt hη.le]
  let path (p : PlannerDomain ε η i) (t : unitInterval) : Source :=
    let q := normalize η (raw p t)
    source q.fst q.snd p.val.1.val.snd
  have hpath (p : PlannerDomain ε η i) (t : unitInterval) :
      ‖path p t‖ ≤ ε ∧ ‖hopf (path p t)‖ = η := by
    have hn := normalize_norm η (raw p t) (hraw p t)
    have hr : radiusSq (normalize η (raw p t)).fst (normalize η (raw p t)).snd = η := by
      rw [← spin_norm_sq, hn, Real.sq_sqrt hη.le]
    constructor
    · have hp : ‖path p t‖ ^ 2 = ‖p.val.1.val‖ ^ 2 := by
        change ‖source _ _ _‖ ^ 2 = ‖p.val.1.val‖ ^ 2
        rw [source_norm_sq, hr, ← source_eta p.val.1.val, source_norm_sq]
        change η + z p.val.1.val ^ 2 = radiusSq (a p.val.1.val) (b p.val.1.val) + z p.val.1.val ^ 2
        rw [← hopf_norm, p.val.1.property.2]
      have : ‖path p t‖ = ‖p.val.1.val‖ := by
        nlinarith [norm_nonneg (path p t), norm_nonneg p.val.1.val]
      rw [this]
      exact p.val.1.property.1
    · exact (hopf_norm (path p t)).trans hr
  refine ⟨fun p t => ⟨path p t, hpath p t⟩, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hbase : Continuous (fun p : PlannerDomain ε η i × unitInterval => p.1.val.1.val.fst) :=
      (WithLp.fstL 2 ℝ Spinor ℝ).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    have hz : Continuous (fun p : PlannerDomain ε η i × unitInterval => p.1.val.1.val.snd) :=
      (WithLp.sndL 2 ℝ Spinor ℝ).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    have hd := (continuous_direction i).comp hbase
    have hp := (continuous_chosen_projection ε η i).comp (continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst : PlannerDomain ε η i × unitInterval → _)))
    have ht : Continuous (fun p : PlannerDomain ε η i × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hcont : Continuous (fun p : PlannerDomain ε η i × unitInterval => raw p.1 p.2) := by
      unfold raw blend
      fun_prop
    have hn : Continuous (fun p : PlannerDomain ε η i × unitInterval => normalize η (raw p.1 p.2)) :=
      (continuous_const.div hcont.norm fun p => (norm_pos_iff.mpr (hraw p.1 p.2)).ne').smul hcont
    exact continuous_source.comp (hn.prodMk hz)
  · intro p
    apply Subtype.ext
    change path p 0 = p.val.1.val
    have he : raw p 0 = p.val.1.val.fst := by simp [raw, blend]
    have hn : normalize η (raw p 0) = p.val.1.val.fst := by
      rw [he, normalize, hqnorm p, div_self (Real.sqrt_pos.2 hη).ne', one_smul]
    dsimp only [path]
    rw [hn]
    exact source_eta p.val.1.val
  · intro p
    apply Subtype.ext
    change hopf (path p 1) = p.val.2.val
    have he : raw p 1 = project η p.val.2.val (direction i p.val.1.val.fst) := by
      simp [raw, blend]
    dsimp only [path]
    rw [he]
    exact normalize_endpoint η hη p.val.2 (direction i p.val.1.val.fst) p.val.1.val.snd p.property


private theorem hopf_zero : hopf (0 : Source) = 0 := by
  simp [hopf, target, a, b]

private theorem nonzero_hopf : ∃ x : Source, hopf x ≠ 0 := by
  refine ⟨source 1 0 0, ?_⟩
  intro h
  have hf := congrArg (fun y : Target => y.fst) h
  norm_num [hopf, target, source, a, b] at hf

private theorem link_hopf (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Source, ‖x‖ = ε ∧ hopf x = 0 := by
  refine ⟨source 0 0 ε, ?_, ?_⟩
  · have hs := source_norm_sq 0 0 ε
    simp only [radiusSq, normSq_zero, zero_add] at hs
    nlinarith [norm_nonneg (source 0 0 ε)]
  · simp [hopf, target, source, a, b]

end OMA.S_arxiv_2401_11015

open OMA.S_arxiv_2401_11015

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2401_11015.main) := by
  intro h
  have hb : 2 ≤ Module.finrank ℝ Target := by rw [target_dim]; decide
  have hodd : Odd (Module.finrank ℝ Target) := by rw [target_dim]; exact ⟨1, by decide⟩
  have hdim : Module.finrank ℝ Target < Module.finrank ℝ Source := by
    rw [source_dim, target_dim]
    decide
  obtain ⟨η₀, hη₀, hη⟩ := h Source Target hb hodd hdim hopf hopf_zero nonzero_hopf
    1 (by norm_num) (fun x _ => hopf_analytic x) (milnor_hopf 1)
    1 (by norm_num) le_rfl (link_hopf 1 (by norm_num))
  exact (hη η₀ hη₀ le_rfl).2 (planners_hopf 1 η₀ hη₀)

