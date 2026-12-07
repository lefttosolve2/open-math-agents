import OMAStatements.S_mo_468903

open scoped Topology Manifold ContDiff
open Set Filter Function

namespace OMA.S_mo_468903

noncomputable section

private theorem rot_add (a b : C) : rot (a+b) = rot a * rot b := by simp [rot, AddCircle.toCircle_add]

private theorem rot_zero : rot 0 = 1 := by simp [rot]

private theorem rot_neg (a : C) : rot (-a) = star (rot a) := by
  rw [rot, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

private theorem phase_eq_rot (x : ℝ) : phase x = rot (x : C) := by
  simp [phase, rot, AddCircle.toCircle_apply_mk, Circle.coe_exp]

private theorem rot_mul_star (a : C) : rot a * star (rot a) = 1 := by
  rw [← rot_neg, ← rot_add, add_neg_cancel, rot_zero]

private theorem act_one (p : Torus) : act 1 p = p := by
  change (0 + p.1, 0 + p.2 + (↑((0 * star (rot (0 + p.1))).re) : C)) = p
  simp

private theorem act_mul (g h : Motion) (p : Torus) : act (g*h) p = act g (act h p) := by
  have e : rot g.a * star (rot (g.a + (h.a + p.1))) = star (rot (h.a+p.1)) := by
    rw [rot_add, star_mul', ← mul_assoc, rot_mul_star, one_mul]
  change (g.a + h.a + p.1, g.b + h.b + p.2 +
      (↑(((g.v + rot g.a * h.v) * star (rot (g.a+h.a+p.1))).re) : C)) =
    (g.a + (h.a+p.1),g.b + (h.b + p.2 + (↑((h.v * star (rot (h.a+p.1))).re) : C)) +
      (↑((g.v * star (rot (g.a+(h.a+p.1)))).re) : C))
  rw [add_assoc g.a h.a p.1, add_mul, mul_comm (rot g.a) h.v, mul_assoc h.v, e]
  simp only [Complex.add_re, AddCircle.coe_add]
  abel

private theorem transitive (p q : Torus) : ∃ g : Motion, act g p = q := by
  refine ⟨⟨q.1-p.1, q.2-p.2, 0⟩, ?_⟩
  simp [act]

private theorem constant_of_coe_constant {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    (f : α → ℝ) (hc : Continuous f) (z : C) (he : ∀ x, (f x : C) = z) :
    ∀ x y, f x = f y := by
  apply IsLocallyConstant.apply_eq_of_preconnectedSpace
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let l := circleLocal.localInverseAt (f x)
  have hn : l.target ∈ 𝓝 (f x) := l.open_target.mem_nhds (circleLocal.self_mem_localInverseAt_target)
  filter_upwards [hc.continuousAt.preimage_mem_nhds hn] with y hy
  exact circleLocal.injOn_localInverseAt_target hy
    circleLocal.self_mem_localInverseAt_target ((he y).trans (he x).symm)

private theorem test_rot : phase 0 = 1 ∧ phase (1/2) = -1 ∧ phase (1/4) = Complex.I := by
  have h1 : 2 * Real.pi * (1/2 : ℝ) = Real.pi := by ring
  have h2 : 2 * Real.pi * (1/4 : ℝ) = Real.pi / 2 := by ring
  unfold phase
  rw [h1, h2]
  simp [Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]

private theorem faithful_kernel (g : Motion) (h : ∀ x, act g x = x) : g = 1 := by
  obtain ⟨a,b,v⟩ := g
  have ha : a = 0 := by simpa [act] using congrArg Prod.fst (h (0,0))
  subst a
  have he (t : ℝ) : (↑((v * star (phase t)).re) : C) = -b := by
    have h' := congrArg Prod.snd (h ((t : C),0))
    change b + 0 + (↑((v * star (rot (0 + (t : C)))).re) : C) = 0 at h'
    rw [add_zero, zero_add, ← phase_eq_rot, add_comm] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have hc : Continuous (fun t : ℝ ↦ (v * star (phase t)).re) := by
    unfold phase
    fun_prop
  have hi := constant_of_coe_constant _ hc (-b) he
  have hr : v.re = 0 := by
    have hh := hi 0 (1/2)
    rw [test_rot.1, test_rot.2.1] at hh
    simp at hh
    linarith
  have hm : v.im = 0 := by
    have hh := hi (1/4) 0
    rw [test_rot.2.2, test_rot.1] at hh
    simpa [Complex.star_def, Complex.mul_re, hr] using hh
  have hv : v = 0 := Complex.ext hr hm
  subst v
  have hb : b = 0 := by simpa [act] using congrArg Prod.snd (h (0,0))
  subst b
  rfl

private theorem mul_lift (p q : E) : gproj (liftMul (p,q)) = gproj p * gproj q := by
  simp [gproj, liftMul, phase_eq_rot, HMul.hMul, Mul.mul]

private theorem inv_lift (p : E) : gproj (liftInv p) = (gproj p)⁻¹ := by
  simp [gproj, liftInv, phase_eq_rot, Inv.inv]

private theorem act_lift (p : E) (q : ℂ) : tproj (liftAct (p,q)) = act (gproj p) (tproj q) := by
  simp [tproj, liftAct, ccoord, act, gproj, phase_eq_rot]

private theorem local_constants {α : Type*} [TopologicalSpace α] {x : α} {f : α → ℝ}
    (hc : ContinuousAt f x) (he : ∀ᶠ y in 𝓝 x, (f y : C) = (f x : C)) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let l := circleLocal.localInverseAt (f x)
  have hn : l.target ∈ 𝓝 (f x) :=
    l.open_target.mem_nhds circleLocal.self_mem_localInverseAt_target
  filter_upwards [hc.preimage_mem_nhds hn, he] with y hy eq
  exact circleLocal.injOn_localInverseAt_target hy circleLocal.self_mem_localInverseAt_target eq

private theorem branchDifference {A : Type*} [TopologicalSpace A] {f g : A → ℂ} {x : A}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, tproj (f y) = tproj (g y)) :
    ∀ᶠ y in 𝓝 x, f y = g y + (f x - g x) := by
  have hf₁ : ContinuousAt (fun y ↦ (f y).re - (g y).re) x :=
    (Complex.continuous_re.continuousAt.comp hf).sub (Complex.continuous_re.continuousAt.comp hg)
  have hf₂ : ContinuousAt (fun y ↦ (f y).im - (g y).im) x :=
    (Complex.continuous_im.continuousAt.comp hf).sub (Complex.continuous_im.continuousAt.comp hg)
  have hr : ∀ᶠ y in 𝓝 x, (↑((f y).re - (g y).re) : C) =
      (↑((f x).re - (g x).re) : C) := by
    filter_upwards [h] with y hy
    have r (a b : ℂ) (hab : tproj a = tproj b) : (a.re : C) = (b.re : C) :=
      congrArg Prod.fst hab
    rw [AddCircle.coe_sub, AddCircle.coe_sub, r _ _ hy, r _ _ h.self_of_nhds,
      sub_self, sub_self]
  have hi : ∀ᶠ y in 𝓝 x, (↑((f y).im - (g y).im) : C) =
      (↑((f x).im - (g x).im) : C) := by
    filter_upwards [h] with y hy
    have i (a b : ℂ) (hab : tproj a = tproj b) : (a.im : C) = (b.im : C) :=
      congrArg Prod.snd hab
    rw [AddCircle.coe_sub, AddCircle.coe_sub, i _ _ hy, i _ _ h.self_of_nhds,
      sub_self, sub_self]
  filter_upwards [local_constants hf₁ hr, local_constants hf₂ hi] with y hy hy'
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re]; linarith
  · simp only [Complex.add_im, Complex.sub_im]; linarith

private theorem chartTranslation (x y z : ℂ)
    (_hz : z ∈ (torusLocal.localInverseAt x).target)
    (hy : tproj z ∈ (torusLocal.localInverseAt y).source) :
    ∀ᶠ w in 𝓝 z, torusLocal.localInverseAt y (tproj w) =
      w + (torusLocal.localInverseAt y (tproj z) - z) := by
  have hn : ∀ᶠ w in 𝓝 z, tproj w ∈ (torusLocal.localInverseAt y).source :=
    torusLocal.continuous.continuousAt.preimage_mem_nhds <|
      (torusLocal.localInverseAt y).open_source.mem_nhds hy
  have hc : ContinuousAt (torusLocal.localInverseAt y ∘ tproj) z :=
    ((torusLocal.localInverseAt y).continuousAt hy).comp torusLocal.continuous.continuousAt
  have he : ∀ᶠ w in 𝓝 z, tproj (torusLocal.localInverseAt y (tproj w)) = tproj w := by
    filter_upwards [hn] with w hw
    exact torusLocal.apply_localInverseAt_of_mem hw
  exact branchDifference hc continuousAt_id he

private theorem phase_smooth : ContDiff ℝ ∞ phase := by
  have h : ContDiff ℝ ∞ (fun a : ℝ ↦ (↑(2 * Real.pi * a) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (h.mul contDiff_const).cexp

private theorem complex_re_smooth : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff

private theorem complex_im_smooth : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff

private theorem complex_star_smooth : ContDiff ℝ ∞ (star : ℂ → ℂ) :=
  Complex.conjCLE.contDiff

private theorem mul_smooth : ContDiff ℝ ∞ liftMul := by
  have ha : ContDiff ℝ ∞ (fun p : E × E ↦ p.1.1.1+p.2.1.1) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun p : E × E ↦ p.1.1.2+p.2.1.2) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun p : E × E ↦ phase p.1.1.1) :=
    phase_smooth.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ (fun p : E × E ↦ p.1.2 + phase p.1.1.1 * p.2.2) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : E × E ↦ p.1.2).add (hr.mul (by fun_prop))
  exact (ha.prodMk hb).prodMk hv

private theorem inv_smooth : ContDiff ℝ ∞ liftInv := by
  have ha : ContDiff ℝ ∞ (fun p : E ↦ -p.1.1) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun p : E ↦ -p.1.2) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun p : E ↦ phase (-p.1.1)) := phase_smooth.comp ha
  have hv : ContDiff ℝ ∞ (fun p : E ↦ -(phase (-p.1.1) * p.2)) :=
    (hr.mul (by fun_prop)).neg
  exact (ha.prodMk hb).prodMk hv

private theorem act_smooth : ContDiff ℝ ∞ liftAct := by
  unfold liftAct
  change ContDiff ℝ ∞ ((fun p : ℝ × ℝ ↦ ccoord p.1 p.2) ∘
    fun p : E × ℂ ↦ (p.1.1.1 + p.2.re, p.1.1.2 + p.2.im +
    (p.1.2 * star (phase (p.1.1.1 + p.2.re))).re))
  have h : (fun p : ℝ × ℝ ↦ ccoord p.1 p.2) = ⇑Complex.equivRealProdCLM.symm := by
    funext p
    apply Complex.ext <;> simp [ccoord, Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im]
  rw [h]
  apply (Complex.equivRealProdCLM.symm.contDiff).comp
  have hx : ContDiff ℝ ∞ (fun p : E × ℂ ↦ p.1.1.1 + p.2.re) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : E × ℂ ↦ p.1.1.1).add
      (complex_re_smooth.comp (by fun_prop))
  have hy : ContDiff ℝ ∞ (fun p : E × ℂ ↦ p.1.1.2 + p.2.im) :=
    (by fun_prop : ContDiff ℝ ∞ fun p : E × ℂ ↦ p.1.1.2).add
      (complex_im_smooth.comp (by fun_prop))
  have hs : ContDiff ℝ ∞ (fun p : E × ℂ ↦ star (phase (p.1.1.1 + p.2.re))) :=
    complex_star_smooth.comp (phase_smooth.comp hx)
  have hv : ContDiff ℝ ∞ (fun p : E × ℂ ↦ (p.1.2 * star (phase (p.1.1.1 + p.2.re))).re) :=
    complex_re_smooth.comp ((by fun_prop : ContDiff ℝ ∞ fun p : E × ℂ ↦ p.1.2).mul hs)
  exact hx.prodMk (hy.add hv)

private theorem atlasTranslation (e e' : OpenPartialHomeomorph Torus ℂ)
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    (z : ℂ) (hz : z ∈ (e.symm.trans e').source) :
    ∀ᶠ w in 𝓝 z, (e.symm.trans e') w = w + ((e.symm.trans e') z - z) := by
  change e ∈ Set.range torusLocal.localInverseAt at he
  change e' ∈ Set.range torusLocal.localInverseAt at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hh := chartTranslation x y z hz.1 (by
    have hh := hz.2
    rw [torusLocal.localInverseAt_symm x] at hh
    exact hh)
  simpa only [OpenPartialHomeomorph.trans_apply, torusLocal.localInverseAt_symm] using hh

private theorem torusComplex : IsManifold 𝓘(ℂ, ℂ) ∞ Torus := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change ContDiffOn ℂ ∞ (e.symm.trans e' : ℂ → ℂ)
    (id ⁻¹' (e.symm.trans e').source ∩ Set.range id)
  rw [Set.preimage_id, Set.range_id, Set.inter_univ]
  intro z hz
  have h : ContDiffAt ℂ ∞ (fun w : ℂ ↦ w + ((e.symm.trans e') z - z)) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact (h.congr_of_eventuallyEq (atlasTranslation e e' he he' z hz)).contDiffWithinAt

private theorem chartDerivative (e e' : OpenPartialHomeomorph Torus ℂ)
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    (z : ℂ) (hz : z ∈ (e.symm.trans e').source) :
    fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
  have h : HasFDerivAt (fun w : ℂ ↦ w + ((e.symm.trans e') z - z))
      (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const _
  exact (h.congr_of_eventuallyEq (atlasTranslation e e' he he' z hz)).fderiv

private theorem flatArea_apply (v : Fin 2 → ℂ) : flatArea v = (v 0).re * (v 1).im - (v 1).re * (v 0).im := by
  rw [flatArea, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.succAbove, Fin.tail, sub_eq_add_neg]

private theorem area_closed (z : ℂ) : extDeriv (fun _ : ℂ ↦ flatArea) z = 0 := by
  rw [extDeriv, show fderiv ℝ (fun _ : ℂ ↦ flatArea) z = 0 from
    (hasFDerivAt_const flatArea z).fderiv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

private theorem metric_positive {u : ℂ} (hu : u ≠ 0) : 0 < flatMetric u u := by
  convert Complex.normSq_pos.mpr hu using 1
  simp [flatMetric, Complex.mul_re, Complex.normSq_apply]

private theorem metric_hermitian (u v : ℂ) : flatMetric (Complex.I*u) (Complex.I*v) = flatMetric u v := by
  simp [flatMetric, Complex.mul_re, Complex.mul_im]

private theorem fundamental_area (u v : ℂ) : flatArea ![u,v] = flatMetric (Complex.I*u) v := by
  rw [flatArea_apply]
  simp [flatMetric, Complex.mul_re, Complex.mul_im]
  ring

private theorem translation_conjugates (g : Motion) (v : ℂ) :
    g * translation v * g⁻¹ = translation (rot g.a * v) := by
  change Motion.mk (g.a + 0 + -g.a) (g.b + 0 + -g.b)
    (g.v + rot g.a * v + rot (g.a+0) * -(rot (-g.a)*g.v)) =
    Motion.mk (↑(0 : ℝ)) (↑(0 : ℝ)) (rot g.a*v)
  simp only [add_zero, add_neg_cancel, QuotientAddGroup.mk_zero, rot_neg, mul_neg]
  rw [← mul_assoc, rot_mul_star, one_mul]
  ring

private theorem translation_add (v w : ℂ) : translation (v+w) = translation v * translation w := by
  change Motion.mk 0 0 (v+w) = Motion.mk (0+0) (0+0) (v + rot 0 * w)
  simp [rot_zero]

private theorem mixed_comm (s t : ℝ) :
    comm (rotation s) (translation (↑t : ℂ)) =
      translation ((phase s - 1) * (↑t : ℂ)) := by
  rw [comm, translation_conjugates]
  change translation (rot (s : C) * ↑t) * (translation ↑t)⁻¹ = _
  rw [← phase_eq_rot]
  have h (v : ℂ) : (translation v)⁻¹ = translation (-v) := by
    change Motion.mk (-0) (-0) (-(rot (-0)*v)) = Motion.mk 0 0 (-v)
    simp [rot_zero]
  rw [h, ← translation_add]
  congr 1
  ring

private theorem phase_deriv : HasDerivAt phase ((↑(2 * Real.pi) : ℂ) * Complex.I) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (↑t : ℂ)) (1 : ℂ) 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)
    simpa [id, Complex.real_smul] using hd
  have k := ((h.const_mul ((↑(2*Real.pi) : ℂ))).mul_const Complex.I).cexp
  have he : (fun x : ℝ ↦ Complex.exp ((↑(2*Real.pi) : ℂ)*↑x*Complex.I)) = phase := by
    funext x
    simp only [phase, Complex.ofReal_mul]
  rw [he] at k
  simpa using k

private theorem mixed_nonzero :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (comm (rotation s) (translation (↑t : ℂ))).v) 0) 0 ≠ 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (↑t : ℂ)) (1 : ℂ) 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)
    simpa [id, Complex.real_smul] using hd
  have he (s : ℝ) :
      deriv (fun t : ℝ ↦ (comm (rotation s) (translation (↑t : ℂ))).v) 0 = phase s - 1 := by
    have q : (fun t : ℝ ↦ (comm (rotation s) (translation (↑t : ℂ))).v) =
        (fun t : ℝ ↦ (phase s-1)*(↑t : ℂ)) := by
      funext t
      rw [mixed_comm]
      rfl
    rw [q]
    simpa using (h.const_mul (phase s-1)).deriv
  simp_rw [he]
  rw [(phase_deriv.sub_const (1 : ℂ)).deriv]
  exact mul_ne_zero (by exact_mod_cast (show (2:ℝ)*Real.pi ≠ 0 by positivity)) Complex.I_ne_zero

private theorem area_glues (e e' : OpenPartialHomeomorph Torus ℂ)
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    (z : ℂ) (hz : z ∈ (e.symm.trans e').source) :
    flatArea.compContinuousLinearMap (fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z) = flatArea := by
  rw [chartDerivative e e' he he' z hz]
  ext a
  rfl

private theorem metric_glues (e e' : OpenPartialHomeomorph Torus ℂ)
    (he : e ∈ atlas ℂ Torus) (he' : e' ∈ atlas ℂ Torus)
    (z : ℂ) (hz : z ∈ (e.symm.trans e').source) (u v : ℂ) :
    flatMetric (fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z u)
      (fderiv ℝ (e.symm.trans e' : ℂ → ℂ) z v) = flatMetric u v := by
  rw [chartDerivative e e' he he' z hz]
  rfl

private theorem realDifference {A : Type*} [TopologicalSpace A] {f g : A → ℝ} {x : A}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, (f y : C) = (g y : C)) :
    ∀ᶠ y in 𝓝 x, f y = g y + (f x - g x) := by
  have hr : ∀ᶠ y in 𝓝 x, (↑(f y - g y) : C) = (↑(f x - g x) : C) := by
    filter_upwards [h] with y hy
    rw [AddCircle.coe_sub, AddCircle.coe_sub, hy, h.self_of_nhds, sub_self, sub_self]
  filter_upwards [local_constants (hf.sub hg) hr] with y hy
  change f y - g y = f x - g x at hy
  linarith

private theorem motionDifference {A : Type*} [TopologicalSpace A] {f g : A → E} {x : A}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, gproj (f y) = gproj (g y)) :
    ∀ᶠ y in 𝓝 x, f y = g y + (f x - g x) := by
  have ha : ∀ᶠ y in 𝓝 x, (↑(f y).1.1 : C) = (↑(g y).1.1 : C) :=
    h.mono fun _ hh ↦ congrArg Motion.a hh
  have hb : ∀ᶠ y in 𝓝 x, (↑(f y).1.2 : C) = (↑(g y).1.2 : C) :=
    h.mono fun _ hh ↦ congrArg Motion.b hh
  have hv : ∀ᶠ y in 𝓝 x, (f y).2 = (g y).2 :=
    h.mono fun _ hh ↦ congrArg Motion.v hh
  have haa := realDifference hf.fst.fst hg.fst.fst ha
  have hbb := realDifference hf.fst.snd hg.fst.snd hb
  filter_upwards [haa, hbb, hv] with y hy hy' hy''
  apply Prod.ext (Prod.ext hy hy')
  change (f y).2 = (g y).2 + ((f x).2 - (g x).2)
  rw [hv.self_of_nhds, sub_self, add_zero, hy'']

private theorem groupChartTranslation (e e' : OpenPartialHomeomorph Motion E)
    (he : e ∈ atlas E Motion) (he' : e' ∈ atlas E Motion)
    (z : E) (hz : z ∈ (e.symm.trans e').source) :
    ∀ᶠ w in 𝓝 z, (e.symm.trans e') w = w + ((e.symm.trans e') z - z) := by
  change e ∈ Set.range motionLocal.localInverseAt at he
  change e' ∈ Set.range motionLocal.localInverseAt at he'
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := he'
  rw [OpenPartialHomeomorph.trans_source] at hz
  have hy : gproj z ∈ (motionLocal.localInverseAt y).source := by
    have hh := hz.2
    rw [motionLocal.localInverseAt_symm x] at hh
    exact hh
  have hn : ∀ᶠ w in 𝓝 z, gproj w ∈ (motionLocal.localInverseAt y).source :=
    motionLocal.continuous.continuousAt.preimage_mem_nhds <|
      (motionLocal.localInverseAt y).open_source.mem_nhds hy
  have hc : ContinuousAt (motionLocal.localInverseAt y ∘ gproj) z :=
    ((motionLocal.localInverseAt y).continuousAt hy).comp motionLocal.continuous.continuousAt
  have he : ∀ᶠ w in 𝓝 z, gproj (motionLocal.localInverseAt y (gproj w)) = gproj w := by
    filter_upwards [hn] with w hw
    exact motionLocal.apply_localInverseAt_of_mem hw
  have hh := motionDifference hc continuousAt_id he
  simpa only [OpenPartialHomeomorph.trans_apply, motionLocal.localInverseAt_symm, comp_apply, id_eq] using hh

private theorem motionManifold : IsManifold 𝓘(ℝ, E) ∞ Motion := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change ContDiffOn ℝ ∞ (e.symm.trans e' : E → E)
    (id ⁻¹' (e.symm.trans e').source ∩ Set.range id)
  rw [Set.preimage_id, Set.range_id, Set.inter_univ]
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun w : E ↦ w + ((e.symm.trans e') z - z)) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact (h.congr_of_eventuallyEq (groupChartTranslation e e' he he' z hz)).contDiffWithinAt

set_option maxHeartbeats 1200000 in
private theorem smoothDescent {D F A B : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace A] [ChartedSpace D A] [TopologicalSpace B] [ChartedSpace F B]
    {p : D → A} {q : F → B} {f : A → B} {L : D → F}
    (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) (hq : IsLocalHomeomorph q)
    (hP : ∀ a, ⇑(extChartAt 𝓘(ℝ,D) a).symm = p)
    (hQ : ∀ b, ∃ z, chartAt F b = hq.localInverseAt z)
    (hL : ContDiff ℝ ∞ L) (hh : ∀ d, q (L d) = f (p d))
    (hDiff : ∀ {l r : D → F} {d : D}, ContinuousAt l d → ContinuousAt r d →
      (∀ᶠ y in 𝓝 d, q (l y) = q (r y)) → ∀ᶠ y in 𝓝 d, l y = r y + (l d - r d)) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f := by
  have hC : Continuous f := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous hs).continuous_iff.mpr
    exact (hq.continuous.comp hL.continuous).congr (fun d ↦ hh d)
  intro a
  rw [contMDiffAt_iff]
  refine ⟨hC.continuousAt, ?_⟩
  let d := extChartAt 𝓘(ℝ,D) a a
  have hd : p d = a := by
    rw [← hP a]
    exact (extChartAt 𝓘(ℝ,D) a).left_inv (mem_extChartAt_source ..)
  obtain ⟨z,hz⟩ := hQ (f a)
  let e := hq.localInverseAt z
  have hsrc : f (p d) ∈ e.source := by
    rw [hd]
    change f a ∈ (hq.localInverseAt z).source
    rw [← hz]
    exact mem_chart_source F (f a)
  have hnear : ∀ᶠ w in 𝓝 d, f (p w) ∈ e.source :=
    (hC.comp hp.continuous).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
  have hcep : ContinuousAt (f ∘ p) d := (hC.comp hp.continuous).continuousAt
  have hce : ContinuousAt (e ∘ f ∘ p) d :=
    (e.continuousAt hsrc).comp (f := f ∘ p) hcep
  have heq : ∀ᶠ w in 𝓝 d, q ((e ∘ f ∘ p) w) = q (L w) := by
    filter_upwards [hnear] with w hw
    exact (hq.apply_localInverseAt_of_mem hw).trans (hh w).symm
  have halign := hDiff hce hL.continuous.continuousAt heq
  have hclin : ContDiffAt ℝ ∞ (fun w ↦ L w + ((e ∘ f ∘ p) d - L d)) d :=
    (hL.add contDiff_const).contDiffAt
  have hfin : ContDiffWithinAt ℝ ∞ (e ∘ f ∘ p) (Set.range (𝓘(ℝ,D) : D → D)) d :=
    (hclin.congr_of_eventuallyEq halign).contDiffWithinAt
  rw [extChartAt_coe, hP a]
  change ContDiffWithinAt ℝ ∞ ((chartAt F (f a) : B → F) ∘ f ∘ p) _ d
  rw [hz]
  exact hfin

private theorem torusInvChart (a : Torus) : ⇑(extChartAt 𝓘(ℝ,ℂ) a).symm = tproj := by
  rw [extChartAt_coe_symm]
  change (torusLocal.localInverseAt _).symm ∘ id = tproj
  rw [comp_id, torusLocal.localInverseAt_symm]

private theorem motionInvChart (a : Motion) : ⇑(extChartAt 𝓘(ℝ,E) a).symm = gproj := by
  rw [extChartAt_coe_symm]
  change (motionLocal.localInverseAt _).symm ∘ id = gproj
  rw [comp_id, motionLocal.localInverseAt_symm]

private theorem motionChart (a : Motion) : ∃ z, chartAt E a = motionLocal.localInverseAt z :=
  ⟨Classical.choose (motionSurj a), rfl⟩

private theorem torusChart (a : Torus) : ∃ z, chartAt ℂ a = torusLocal.localInverseAt z :=
  ⟨Classical.choose (torusSurj a), rfl⟩

set_option maxHeartbeats 1200000 in
private theorem motionLie : LieGroup 𝓘(ℝ,E) ∞ Motion := by
  refine { toIsManifold := motionManifold, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · let : ChartedSpace (E × E) (Motion × Motion) := prodChartedSpace E Motion E Motion
    rw [← modelWithCornersSelf_prod]
    refine smoothDescent (prodLocal motionLocal motionLocal) (motionSurj.prodMap motionSurj)
      motionLocal ?_ motionChart mul_smooth (fun p ↦ mul_lift p.1 p.2)
      (fun h₁ h₂ h₃ ↦ motionDifference h₁ h₂ h₃)
    intro a
    rw [modelWithCornersSelf_prod, extChartAt_prod, PartialEquiv.prod_coe_symm,
      motionInvChart, motionInvChart]
  · exact smoothDescent motionLocal motionSurj motionLocal motionInvChart motionChart inv_smooth
      inv_lift (fun h₁ h₂ h₃ ↦ motionDifference h₁ h₂ h₃)

set_option maxHeartbeats 1200000 in
private theorem actionSmooth : ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℂ) ∞
    (fun p : Motion × Torus ↦ act p.1 p.2) := by
  let : ChartedSpace (E × ℂ) (Motion × Torus) := prodChartedSpace E Motion ℂ Torus
  rw [← modelWithCornersSelf_prod]
  refine smoothDescent (prodLocal motionLocal torusLocal) (motionSurj.prodMap torusSurj)
    torusLocal ?_ torusChart act_smooth (fun p ↦ act_lift p.1 p.2)
    (fun h₁ h₂ h₃ ↦ branchDifference h₁ h₂ h₃)
  intro a
  rw [modelWithCornersSelf_prod, extChartAt_prod, PartialEquiv.prod_coe_symm,
    motionInvChart, torusInvChart]

private theorem translation_cont : Continuous translation := by
  have h : Continuous (fun z : ℂ ↦ ((0,0),z) : ℂ → E) :=
    continuous_const.prodMk continuous_id
  exact motionLocal.continuous.comp h

private theorem translation_connected : IsConnected (Set.range translation) := by
  rw [← Set.image_univ]
  exact isConnected_univ.image translation translation_cont.continuousOn

private theorem translation_closed : IsClosed (Set.range translation) := by
  have hr : Set.range translation = {g : Motion | g.a = 0} ∩ {g : Motion | g.b = 0} := by
    ext g
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨ha,hb⟩
      cases g with
      | mk a b v =>
        change a = 0 at ha
        change b = 0 at hb
        subst a
        subst b
        exact ⟨v,rfl⟩
  have ha : Continuous Motion.a := motionHomeo.continuous.fst.fst
  have hb : Continuous Motion.b := motionHomeo.continuous.fst.snd
  rw [hr]
  exact (isClosed_eq ha continuous_const).inter (isClosed_eq hb continuous_const)

private theorem translation_injective : Function.Injective translation := fun _ _ h ↦ congrArg Motion.v h

private theorem rotation_zero : rotation 0 = 1 := rfl

private theorem translation_zero : translation 0 = 1 := rfl

set_option maxHeartbeats 1200000 in
private theorem comm_chart_mixed :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      (extChartAt 𝓘(ℝ,E) (1 : Motion) (comm (rotation s) (translation (↑t : ℂ)))).2) 0) 0 ≠ 0 := by
  let e := extChartAt 𝓘(ℝ,E) (1 : Motion)
  let c := fun p : ℝ × ℝ ↦ comm (rotation p.1) (translation (↑p.2 : ℂ))
  have hc : Continuous c := by
    have h : c = fun p ↦ translation ((phase p.1 - 1) * (↑p.2 : ℂ)) := by
      funext p
      exact mixed_comm p.1 p.2
    rw [h]
    apply translation_cont.comp
    exact (phase_smooth.continuous.comp continuous_fst).sub continuous_const |>.mul
      (Complex.continuous_ofReal.comp continuous_snd)
  have hc0 : c (0,0) = 1 := by simp [c, comm, rotation_zero, translation_zero]
  have hsrc : c (0,0) ∈ e.source := hc0 ▸ mem_extChartAt_source (I := 𝓘(ℝ,E)) (1 : Motion)
  have hn : {p : ℝ × ℝ | c p ∈ e.source} ∈ 𝓝 ((0,0) : ℝ × ℝ) :=
    hc.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source ..).mem_nhds hsrc)
  rw [nhds_prod_eq] at hn
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_prod_iff.mp hn
  have lhs : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (e (c (s,t))).2) 0) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (c (s,t)).v) 0) := by
    filter_upwards [hu] with s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hv] with t ht
    have hmem : c (s,t) ∈ e.source := hsub (a := (s,t)) ⟨hs,ht⟩
    have hh := e.left_inv hmem
    have hInv : ⇑e.symm = gproj := motionInvChart 1
    change e.symm (e (c (s,t))) = c (s,t) at hh
    rw [hInv] at hh
    exact congrArg Motion.v hh
  change deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (e (c (s,t))).2) 0) 0 ≠ 0
  rw [lhs.deriv_eq]
  exact mixed_nonzero

private theorem fibers (z w : ℂ) :
    tproj z = tproj w ↔ ∃ m n : ℤ, z - w = ccoord (m : ℝ) (n : ℝ) := by
  have realFiber (x y : ℝ) : (x : C) = (y : C) ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp [zsmul_eq_mul, eq_comm]
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (realFiber z.re w.re).mp (congrArg Prod.fst h)
    obtain ⟨n,hn⟩ := (realFiber z.im w.im).mp (congrArg Prod.snd h)
    exact ⟨m,n,Complex.ext hm hn⟩
  · rintro ⟨m,n,h⟩
    exact Prod.ext ((realFiber _ _).mpr ⟨m,congrArg Complex.re h⟩)
      ((realFiber _ _).mpr ⟨n,congrArg Complex.im h⟩)

private theorem standard_metric (u v : ℂ) : flatMetric u v = inner ℝ u v := by
  rw [Complex.inner]
  exact congrArg Complex.re (mul_comm _ _)

set_option maxHeartbeats 1200000 in
private theorem result : type_of% @main := by
  exact ⟨inferInstance, inferInstance, torusComplex, fibers, standard_metric, chartDerivative,
    fun _ h ↦ metric_positive h,
    fun u v ↦ ⟨metric_hermitian u v, fundamental_area u v⟩, area_closed,
    motionLie, translation_injective, translation_connected, translation_closed,
    translation_add, translation_conjugates, comm_chart_mixed, act_one, act_mul, actionSmooth,
    faithful_kernel, transitive⟩

end
end OMA.S_mo_468903

theorem OMA.solution : type_of% @OMA.S_mo_468903.main := OMA.S_mo_468903.result
