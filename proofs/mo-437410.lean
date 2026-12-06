import OMAStatements.S_mo_437410

/-!
The interior divergence and the signed spherical boundary integrands for
the prescribed multiplier in MO 437410.
-/

namespace OMA.Pohozaev437410

open OMA.S_mo_437410
noncomputable section

open scoped InnerProductSpace BigOperators Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

private theorem divergence_smul (basis : OrthonormalBasis ι ℝ E) {f : E → ℝ} {F : E → E}
    {x : E} (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    divergence basis (fun z => f z • F z) x =
      f x * divergence basis F x + fderiv ℝ f x (F x) := by
  unfold divergence
  have heval : fderiv ℝ f x (F x) = ∑ i, fderiv ℝ f x (basis i) * ⟪F x, basis i⟫_ℝ := by
    conv_lhs => rw [← basis.sum_repr (F x)]
    simp only [map_sum, map_smul, smul_eq_mul, basis.repr_apply_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_comm (basis i)]
    ring
  rw [heval]
  simp only [fderiv_fun_smul hf hF, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
    ← Finset.mul_sum]

private theorem divergence_sub (basis : OrthonormalBasis ι ℝ E) {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence basis (fun z => F z - G z) x =
      divergence basis F x - divergence basis G x := by
  simp only [divergence, fderiv_fun_sub hF hG, sub_apply,
    inner_sub_left, Finset.sum_sub_distrib]

private theorem derivative_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E → E →L[ℝ] F} {V : E → E} {x : E}
    (hA : DifferentiableAt ℝ A x) (hV : DifferentiableAt ℝ V x) (v : E) :
    fderiv ℝ (fun z => A z (V z)) x v =
      A x (fderiv ℝ V x v) + (fderiv ℝ A x v) (V x) := by
  rw [(hA.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv]
  rfl

private theorem derivative_inner {F G : E → E} {x : E}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (v : E) :
    fderiv ℝ (fun z => ⟪F z, G z⟫_ℝ) x v =
      ⟪F x, fderiv ℝ G x v⟫_ℝ + ⟪fderiv ℝ F x v, G x⟫_ℝ := by
  rw [(hF.hasFDerivAt.inner ℝ hG.hasFDerivAt).fderiv]
  rfl

private theorem flux_divergence_of_symm (basis : OrthonormalBasis ι ℝ E)
    (A : E → E →L[ℝ] E) (p : E → E) (x : E)
    (hA : DifferentiableAt ℝ A x) (hP : DifferentiableAt ℝ p x)
    (hAs : ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hPs : ∀ v w, ⟪fderiv ℝ p x v, w⟫_ℝ = ⟪fderiv ℝ p x w, v⟫_ℝ)
    (hPDE : divergence basis (fun z => A z (p z)) x = 0) :
    divergence basis (flux A p) x = bulk basis A p x := by
  let X : E → E := fun z => A z z
  let w : E → E := fun z => A z (p z)
  let energy : E → ℝ := fun z => ⟪p z, w z⟫_ℝ
  let multiplier : E → ℝ := fun z => ⟪X z, p z⟫_ℝ
  have hX : DifferentiableAt ℝ X x := hA.clm_apply differentiableAt_id
  have hw : DifferentiableAt ℝ w x := hA.clm_apply hP
  have he : DifferentiableAt ℝ energy x := hP.inner ℝ hw
  have hm : DifferentiableAt ℝ multiplier x := hX.inner ℝ hP
  have hm₂ : DifferentiableAt ℝ (fun z => 2 * multiplier z) x :=
    hm.const_mul 2
  have hm₂' : fderiv ℝ (fun z => 2 * multiplier z) x (w x) =
      2 * fderiv ℝ multiplier x (w x) := by
    rw [fderiv_const_mul hm]
    rfl
  have h1 : DifferentiableAt ℝ (fun z => energy z • X z) x := he.fun_smul hX
  have h2 : DifferentiableAt ℝ (fun z => (2 * multiplier z) • w z) x := hm₂.fun_smul hw
  change divergence basis (fun z => energy z • X z - (2 * multiplier z) • w z) x = _
  rw [divergence_sub basis h1 h2, divergence_smul basis he hX,
    divergence_smul basis hm₂ hw, hm₂']
  have hzero : divergence basis w x = 0 := hPDE
  rw [hzero]
  have hed : fderiv ℝ energy x (X x) =
      ⟪p x, fderiv ℝ w x (X x)⟫_ℝ + ⟪fderiv ℝ p x (X x), w x⟫_ℝ :=
    derivative_inner hP hw (X x)
  have hmd : fderiv ℝ multiplier x (w x) =
      ⟪X x, fderiv ℝ p x (w x)⟫_ℝ + ⟪fderiv ℝ X x (w x), p x⟫_ℝ :=
    derivative_inner hX hP (w x)
  rw [hed, hmd]
  have hwd : fderiv ℝ w x (X x) =
      A x (fderiv ℝ p x (X x)) + fderiv ℝ A x (X x) (p x) :=
    derivative_apply hA hP (X x)
  have hfirst : ⟪p x, A x (fderiv ℝ p x (X x))⟫_ℝ =
      ⟪fderiv ℝ p x (X x), w x⟫_ℝ :=
    (hAs (p x) _).symm.trans (real_inner_comm _ _)
  have hsecond : ⟪fderiv ℝ p x (X x), w x⟫_ℝ = ⟪X x, fderiv ℝ p x (w x)⟫_ℝ :=
    (hPs _ _).trans (real_inner_comm _ _)
  rw [hwd, inner_add_right, hfirst, hsecond]
  change energy x * divergence basis X x + _ - _ =
    divergence basis X x * energy x + ⟪p x, fderiv ℝ A x (X x) (p x)⟫_ℝ -
      2 * ⟪fderiv ℝ X x (w x), p x⟫_ℝ
  ring

variable [CompleteSpace E]

/-- The interior identity uses the actual gradient derivative and Hessian symmetry. -/
theorem flux_divergence (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E)
    (u : E → ℝ) (x : E) (hA : DifferentiableAt ℝ A x) (hu : ContDiffAt ℝ 2 u x)
    (hAs : ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hPDE : divergence basis (fun z => A z (gradient u z)) x = 0) :
    divergence basis (flux A (gradient u)) x = bulk basis A (gradient u) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : gradient u = fun z => L (fderiv ℝ u z) := by
    funext z
    rfl
  have hp : DifferentiableAt ℝ (gradient u) x := by
    rw [hg]
    exact L.differentiableAt.comp x hd
  have hs (v w : E) : ⟪fderiv ℝ (gradient u) x v, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ u) x v w := by
    have hw : DifferentiableAt ℝ (fun _ : E => w) x := differentiableAt_const w
    have he1 := derivative_inner hp hw v
    have he2 := derivative_apply hd hw v
    simp at he1 he2
    exact he1.symm.trans he2
  apply flux_divergence_of_symm basis A (gradient u) x hA hp hAs _ hPDE
  intro v w
  rw [hs, hs]
  exact hu.isSymmSndFDerivAt (by norm_num [minSmoothness]) v w

variable {A : E →L[ℝ] E}

omit [CompleteSpace E]

theorem tangent_orthogonal {ν : E} (hν : ‖ν‖ = 1) (p : E) :
    ⟪ν, tangent ν p⟫_ℝ = 0 := by
  simp [tangent, inner_sub_right, real_inner_smul_right, hν]

theorem sphere_integrand (A : E → E →L[ℝ] E) (p : E → E) (ν : E)
    (hAs : ∀ v w, ⟪A ν v, w⟫_ℝ = ⟪v, A ν w⟫_ℝ) :
    ⟪flux A p ν, ν⟫_ℝ =
      tangentialEnergy (A ν) ν (tangent ν (p ν)) - ⟪ν, A ν (p ν)⟫_ℝ ^ 2 := by
  unfold flux tangent tangentialEnergy
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, map_sub,
    map_smul]
  rw [hAs ν ν, hAs ν (p ν), ← hAs (p ν) ν, real_inner_comm (A ν (p ν)) ν]
  ring

theorem tangentialEnergy_square (ν v : E) (hAs : ∀ s t, ⟪A s, t⟫_ℝ = ⟪s, A t⟫_ℝ)
    (hν : 0 < ⟪ν, A ν⟫_ℝ) :
    tangentialEnergy A ν v =
      ⟪ν, A ν⟫_ℝ * ⟪v - (⟪ν, A v⟫_ℝ / ⟪ν, A ν⟫_ℝ) • ν,
        A (v - (⟪ν, A v⟫_ℝ / ⟪ν, A ν⟫_ℝ) • ν)⟫_ℝ := by
  let a := ⟪ν, A ν⟫_ℝ
  let b := ⟪ν, A v⟫_ℝ
  have hpos : 0 < a := hν
  unfold tangentialEnergy
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  have heq : ⟪v, A ν⟫_ℝ = ⟪ν, A v⟫_ℝ :=
    (real_inner_comm _ _).trans (hAs ν v)
  rw [heq]
  change a * ⟪v, A v⟫_ℝ - b ^ 2 =
    a * (⟪v, A v⟫_ℝ - b / a * b - (b / a * b - b / a * (b / a * a)))
  field_simp [hpos.ne']
  ring

theorem tangentialEnergy_bounds (ν v : E) (hν : ‖ν‖ = 1) (hv : ⟪ν, v⟫_ℝ = 0)
    {lower upper : ℝ} (hLower : 0 < lower)
    (hAs : ∀ s t, ⟪A s, t⟫_ℝ = ⟪s, A t⟫_ℝ)
    (hlow : ∀ w, lower * ‖w‖ ^ 2 ≤ ⟪w, A w⟫_ℝ)
    (hhigh : ∀ w, ⟪w, A w⟫_ℝ ≤ upper * ‖w‖ ^ 2) :
    lower ^ 2 * ‖v‖ ^ 2 ≤ tangentialEnergy A ν v ∧
      tangentialEnergy A ν v ≤ upper ^ 2 * ‖v‖ ^ 2 := by
  let a := ⟪ν, A ν⟫_ℝ
  let c := ⟪ν, A v⟫_ℝ / a
  have hla : lower ≤ a := by simpa [a, hν] using hlow ν
  have hau : a ≤ upper := by simpa [a, hν] using hhigh ν
  have ha : 0 < a := hLower.trans_le hla
  have hv' : ⟪v, ν⟫_ℝ = 0 := (real_inner_comm ν v).trans hv
  have hn : ‖v‖ ^ 2 ≤ ‖v - c • ν‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hv, hv', mul_zero, sub_zero]
    rw [real_inner_self_eq_norm_sq ν, hν]
    nlinarith [sq_nonneg c]
  constructor
  · rw [tangentialEnergy_square ν v hAs ha]
    change lower ^ 2 * ‖v‖ ^ 2 ≤ a * ⟪v - c • ν, A (v - c • ν)⟫_ℝ
    calc
      lower ^ 2 * ‖v‖ ^ 2 = lower * (lower * ‖v‖ ^ 2) := by ring
      _ ≤ a * (lower * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hla (by positivity)
      _ ≤ a * ⟪v - c • ν, A (v - c • ν)⟫_ℝ :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hn hLower.le).trans (hlow _)) ha.le
  · have hvp : 0 ≤ ⟪v, A v⟫_ℝ := (by positivity : 0 ≤ lower * ‖v‖ ^ 2).trans (hlow v)
    change a * ⟪v, A v⟫_ℝ - _ ≤ _
    calc
      a * ⟪v, A v⟫_ℝ - _ ≤ a * ⟪v, A v⟫_ℝ := sub_le_self _ (sq_nonneg _)
      _ ≤ upper * ⟪v, A v⟫_ℝ := mul_le_mul_of_nonneg_right hau hvp
      _ ≤ upper * (upper * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (hhigh v) (ha.le.trans hau)
      _ = upper ^ 2 * ‖v‖ ^ 2 := by ring

section Integration

open MeasureTheory

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Multiplying by a compactly supported cutoff gives the exact weak flux identity. -/
theorem integral_cutoff_divergence (basis : OrthonormalBasis ι ℝ E)
    {F : E → E} {g : E → ℝ} (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    (∫ x, g x * divergence basis F x ∂μ) =
      -(∫ x, fderiv ℝ g x (F x) ∂μ) := by
  let f (i : ι) (x : E) := ⟪F x, basis i⟫_ℝ
  have hf (i : ι) : ContDiff ℝ 1 (f i) := hF.inner ℝ contDiff_const
  have he (x : E) (i : ι) :
      fderiv ℝ (f i) x (basis i) = ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ := by
    have hd := derivative_inner (hF.differentiable one_ne_zero x)
      (differentiableAt_const (basis i)) (basis i)
    simpa [f] using hd
  have hleft (i : ι) :
      Integrable (fun x => g x * fderiv ℝ (f i) x (basis i)) μ := by
    have h : Continuous (fun x => g x * fderiv ℝ (f i) x (basis i)) :=
      hg.continuous.mul (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h.integrable_of_hasCompactSupport hc.mul_right
  have hright (i : ι) :
      Integrable (fun x => f i x * fderiv ℝ g x (basis i)) μ := by
    have h : Continuous (fun x => f i x * fderiv ℝ g x (basis i)) :=
      (hf i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  have hibp (i : ι) :
      (∫ x, g x * fderiv ℝ (f i) x (basis i) ∂μ) =
        -(∫ x, f i x * fderiv ℝ g x (basis i) ∂μ) := by
    have hr : Integrable (fun x => fderiv ℝ g x (basis i) * f i x) μ := by
      simpa only [mul_comm] using hright i
    have hp : Integrable (fun x => g x * f i x) μ :=
      (hg.continuous.mul (hf i).continuous).integrable_of_hasCompactSupport hc.mul_right
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hr (hleft i) hp
      (fun x _ => hg.differentiable one_ne_zero x)
      (fun x _ => (hf i).differentiable one_ne_zero x)
    simpa only [mul_comm] using h
  have hd (x : E) : fderiv ℝ g x (F x) =
      ∑ i, f i x * fderiv ℝ g x (basis i) := by
    conv_lhs => rw [← basis.sum_repr (F x)]
    simp only [map_sum, map_smul, smul_eq_mul, basis.repr_apply_apply, f]
    exact Finset.sum_congr rfl (fun i _ => by rw [real_inner_comm (basis i)])
  have hdiv (x : E) : g x * divergence basis F x =
      ∑ i, g x * fderiv ℝ (f i) x (basis i) := by
    simp only [divergence, he, Finset.mul_sum]
  simp only [hdiv, hd, integral_finsetSum _ (fun i _ => hleft i),
    integral_finsetSum _ (fun i _ => hright i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hibp i)

open Set Metric in
/-- Polar transport uses the canonical, unnormalised spherical measure. -/
theorem integral_polar_product [Nontrivial E] (g : E → ℝ) :
    (∫ x, g x ∂μ) =
      ∫ z : sphere (0 : E) 1 × Ioi (0 : ℝ), g ((z.2 : ℝ) • (z.1 : E))
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let H := homeomorphUnitSphereProd E
  let G : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun z => g ((z.2 : ℝ) • (z.1 : E))
  have hG (x : ({0}ᶜ : Set E)) : G (H x) = g x := by
    change g (((H x).2 : ℝ) • ((H x).1 : E)) = g x
    rw [← homeomorphUnitSphereProd_symm_apply_coe]
    change g ((H.symm (H x)).1) = g x
    rw [H.symm_apply_apply]
  calc
    (∫ x, g x ∂μ) = ∫ x : ({0}ᶜ : Set E), g x.1 ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
    _ = ∫ x : ({0}ᶜ : Set E), G (H x) ∂μ.comap Subtype.val := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hG x).symm)
    _ = _ :=
      (μ.measurePreserving_homeomorphUnitSphereProd.integral_comp H.measurableEmbedding G)

open Set Metric in
theorem integral_polar_sliced [Nontrivial E] {g : E → ℝ} (hg : Integrable g μ) :
    (∫ x, g x ∂μ) = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
      (∫ θ : sphere (0 : E) 1, g (r • (θ : E)) ∂μ.toSphere) := by
  let H := homeomorphUnitSphereProd E
  let G : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun z => g ((z.2 : ℝ) • (z.1 : E))
  let m := Module.finrank ℝ E - 1
  have hsmall : Integrable (fun x : ({0}ᶜ : Set E) => g x.1) (μ.comap Subtype.val) :=
    (measurePreserving_subtype_coe (measurableSet_singleton _).compl).integrable_comp_of_integrable
      hg.integrableOn
  have hi : Integrable G (μ.toSphere.prod (Measure.volumeIoiPow m)) := by
    have hpres := MeasurePreserving.symm H.toMeasurableEquiv
      μ.measurePreserving_homeomorphUnitSphereProd
    have hs := hpres.integrable_comp_of_integrable hsmall
    convert hs using 1
    funext z
    exact congrArg g (homeomorphUnitSphereProd_symm_apply_coe E z).symm
  rw [integral_polar_product g, show (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) =>
    g ((z.2 : ℝ) • (z.1 : E))) = G from rfl, integral_prod_symm G hi]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal]
  change (∫ r : Ioi (0 : ℝ), (fun s : ℝ => (s ^ m).toNNReal •
      ∫ θ : sphere (0 : E) 1, g (s • (θ : E)) ∂μ.toSphere) r
      ∂(volume : Measure ℝ).comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ioi (fun s : ℝ => (s ^ m).toNNReal •
    ∫ θ : sphere (0 : E) 1, g (s • (θ : E)) ∂μ.toSphere)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]

def ballCutoff (ε : ℝ) (x : E) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ ^ 2 - 1) / ε)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ballCutoff_contDiff (ε : ℝ) : ContDiff ℝ 1 (ballCutoff (E := E) ε) := by
  have h1 : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  have h2 : ContDiff ℝ 1 (fun x : E => (‖x‖ ^ 2 - 1) / ε) :=
    (h1.sub contDiff_const).div_const ε
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp h2)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ballCutoff_one {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ 1) :
    ballCutoff ε x = 1 := by
  have h : ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
  simp [ballCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hε.le)]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ballCutoff_zero {ε : ℝ} (hε : 0 < ε) {x : E} (hx : 1 + ε ≤ ‖x‖ ^ 2) :
    ballCutoff ε x = 0 := by
  have h : 1 ≤ (‖x‖ ^ 2 - 1) / ε := (le_div_iff₀ hε).2 (by linarith)
  simp [ballCutoff, Real.smoothTransition.one_of_one_le h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem ballCutoff_support {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1) :
    HasCompactSupport (ballCutoff (E := E) ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  have hx' : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact ballCutoff_zero hε (by nlinarith [norm_nonneg x])

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ballCutoff_fderiv (ε : ℝ) (x v : E) :
    fderiv ℝ (ballCutoff ε) x v =
      -(deriv Real.smoothTransition ((‖x‖ ^ 2 - 1) / ε) / ε) * (2 * ⟪x, v⟫_ℝ) := by
  have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_mul ε⁻¹
  have hs := Real.smoothTransition.contDiff.differentiable (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)
    (ε⁻¹ * (‖x‖ ^ 2 - 1))
  have hc := hs.hasDerivAt.comp_hasFDerivAt x hd
  have hdc := (hasFDerivAt_const (1 : ℝ) x).fun_sub hc
  have hfun : ballCutoff ε = (fun y : E =>
      1 - (Real.smoothTransition ∘ fun z : E => ε⁻¹ * (‖z‖ ^ 2 - 1)) y) := by
    funext y
    simp only [ballCutoff, Function.comp_apply, div_eq_inv_mul]
  rw [hfun, hdc.fderiv]
  simp [div_eq_inv_mul]
  ring

theorem integral_explicit_cutoff (basis : OrthonormalBasis ι ℝ E) {F : E → E}
    (hF : ContDiff ℝ 1 F) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1) :
    (∫ x, ballCutoff ε x * divergence basis F x ∂μ) =
      ∫ x, (deriv Real.smoothTransition ((‖x‖ ^ 2 - 1) / ε) / ε) *
        (2 * ⟪x, F x⟫_ℝ) ∂μ := by
  rw [integral_cutoff_divergence basis hF (ballCutoff_contDiff ε) (ballCutoff_support hε hle),
    ← integral_neg]
  simp only [ballCutoff_fderiv, neg_mul, neg_neg]

def radialWeight (ε r : ℝ) : ℝ :=
  (deriv Real.smoothTransition ((r ^ 2 - 1) / ε) / ε) * (2 * r)

private theorem radialWeight_hasDerivAt (ε r : ℝ) :
    HasDerivAt (fun t => Real.smoothTransition ((t ^ 2 - 1) / ε)) (radialWeight ε r) r := by
  have hs := Real.smoothTransition.contDiff.differentiable (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)
    ((r ^ 2 - 1) / ε)
  have hr : HasDerivAt (fun t : ℝ => (t ^ 2 - 1) / ε) (2 * r / ε) r := by
    simpa [id] using ((((hasDerivAt_id r).pow 2).sub_const 1).div_const ε)
  have he : deriv Real.smoothTransition ((r ^ 2 - 1) / ε) * (2 * r / ε) =
      radialWeight ε r := by
    simp only [radialWeight, div_eq_mul_inv]
    ring
  rw [← he]
  exact hs.hasDerivAt.comp r hr

theorem radialWeight_continuous (ε : ℝ) : Continuous (radialWeight ε) :=
  ((Real.smoothTransition.contDiff.continuous_deriv (n := 1) (by simp)).comp
    (by fun_prop)).div_const ε |>.mul (by fun_prop)

theorem radialWeight_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ radialWeight ε r := by
  exact mul_nonneg (div_nonneg (Real.smoothTransition.monotone.deriv_nonneg) hε.le) (by positivity)

open Filter Set in
theorem radialWeight_zero_below {ε r : ℝ} (hε : 0 < ε) (hr₀ : 0 ≤ r) (hr : r < 1) :
    radialWeight ε r = 0 := by
  have ht : (r ^ 2 - 1) / ε < 0 := div_neg_of_neg_of_pos (by nlinarith) hε
  have hv : Real.smoothTransition =ᶠ[𝓝 ((r ^ 2 - 1) / ε)] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with t ht'
    exact Real.smoothTransition.zero_of_nonpos ht'.le
  simp [radialWeight, hv.deriv_eq]

open Filter Set in
theorem radialWeight_zero_above {ε r : ℝ} (hε : 0 < ε) (hr : 1 + ε < r) :
    radialWeight ε r = 0 := by
  have ht : 1 < (r ^ 2 - 1) / ε := (lt_div_iff₀ hε).2 (by nlinarith)
  have hv : Real.smoothTransition =ᶠ[𝓝 ((r ^ 2 - 1) / ε)] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with t ht'
    exact Real.smoothTransition.one_of_one_le ht'.le
  simp [radialWeight, hv.deriv_eq]

open Set in
theorem radialWeight_interval_mass {ε : ℝ} (hε : 0 < ε) :
    (∫ r in Ioc 1 (1 + ε), radialWeight ε r) = 1 := by
  rw [← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ 1 + ε)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => radialWeight_hasDerivAt ε r)
    ((radialWeight_continuous ε).intervalIntegrable _ _)]
  have h : 1 ≤ ((1 + ε) ^ 2 - 1) / ε := (le_div_iff₀ hε).2 (by nlinarith)
  simp [Real.smoothTransition.one_of_one_le h]

def cutoffWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem cutoffWidth_pos (n : ℕ) : 0 < cutoffWidth n := by
  unfold cutoffWidth
  positivity

theorem cutoffWidth_le_one (n : ℕ) : cutoffWidth n ≤ 1 := by
  rw [cutoffWidth, div_le_iff₀ (by positivity)]
  simp

open Filter Set Metric in
theorem cutoff_integral_tendsto {f : E → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ => ∫ x, ballCutoff (cutoffWidth n) x * f x ∂μ)
      atTop (𝓝 (∫ x in closedBall (0 : E) 1, f x ∂μ)) := by
  classical
  have hs : MeasurableSet (closedBall (0 : E) 2) := measurableSet_closedBall
  rw [← integral_indicator measurableSet_closedBall]
  let bound : E → ℝ := (closedBall (0 : E) 2).indicator (fun x => ‖f x‖)
  have hi : Integrable bound μ :=
    (hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 2)).integrable_indicator hs
  refine tendsto_integral_of_dominated_convergence bound ?_ hi ?_ ?_
  · intro n
    exact ((ballCutoff_contDiff (E := E) (cutoffWidth n)).continuous.mul hf).aestronglyMeasurable
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ closedBall (0 : E) 2
    · have hg : ballCutoff (cutoffWidth n) x ≤ 1 :=
        sub_le_self _ (Real.smoothTransition.nonneg _)
      have hg' : 0 ≤ ballCutoff (cutoffWidth n) x := sub_nonneg.mpr (Real.smoothTransition.le_one _)
      rw [norm_mul, Real.norm_of_nonneg hg', show bound x = ‖f x‖ by
        exact indicator_of_mem hx _]
      exact mul_le_of_le_one_left (norm_nonneg _) hg
    · have hx' : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hz := ballCutoff_zero (cutoffWidth_pos n) (x := x)
        (by nlinarith [norm_nonneg x, cutoffWidth_le_one n])
      simp [hz, bound, hx]
  · filter_upwards with x
    by_cases hx : x ∈ closedBall (0 : E) 1
    · have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simpa only [indicator_of_mem hx, ballCutoff_one (cutoffWidth_pos _) hx', one_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
    · have hx' : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hp : 0 < ‖x‖ ^ 2 - 1 := by nlinarith [norm_nonneg x]
      have hz : ∀ᶠ n : ℕ in atTop, cutoffWidth n < ‖x‖ ^ 2 - 1 :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)
      rw [indicator_of_notMem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with n hn
      rw [ballCutoff_zero (cutoffWidth_pos n) (by linarith), zero_mul]

open Filter Set Metric in
theorem radial_average_tendsto {H : ℝ → ℝ} (hH : Continuous H) :
    Tendsto (fun n : ℕ => ∫ r in Icc 1 (1 + cutoffWidth n), radialWeight (cutoffWidth n) r * H r)
      atTop (𝓝 (H 1)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := (1 : ℝ)))
    (δ / 2) (by positivity)
  have hε : ∀ᶠ n : ℕ in atTop, cutoffWidth n < η :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)
  filter_upwards [hε] with n hn
  let ε := cutoffWidth n
  let S := Icc 1 (1 + ε)
  let w := radialWeight ε
  have hεpos : 0 < ε := cutoffWidth_pos n
  have hw : Continuous w := radialWeight_continuous ε
  have hiw : IntegrableOn w S := hw.continuousOn.integrableOn_compact isCompact_Icc
  have hmass : (∫ r in S, w r) = 1 := by
    rw [show S = Icc 1 (1 + ε) from rfl, integral_Icc_eq_integral_Ioc]
    exact radialWeight_interval_mass hεpos
  have hH1 : (∫ r in S, w r * H 1) = H 1 := by
    rw [integral_mul_const, hmass, one_mul]
  have hi1 : IntegrableOn (fun r => w r * H r) S :=
    (hw.mul hH).continuousOn.integrableOn_compact (K := S) isCompact_Icc
  have hi2 : IntegrableOn (fun r => w r * H 1) S :=
    (hw.mul continuous_const).continuousOn.integrableOn_compact (K := S) isCompact_Icc
  have e : (fun r => w r * H r - w r * H 1) = fun r => w r * (H r - H 1) := by
    funext r
    ring
  rw [Real.dist_eq, ← hH1, ← integral_sub hi1 hi2, e, ← Real.norm_eq_abs]
  calc
    ‖∫ r in S, w r * (H r - H 1)‖ ≤ ∫ r in S, ‖w r * (H r - H 1)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ r in S, w r * (δ / 2) := by
      have hf : IntegrableOn (fun r => ‖w r * (H r - H 1)‖) S :=
        (hw.mul (hH.sub continuous_const)).norm.continuousOn.integrableOn_compact (K := S) isCompact_Icc
      have hb : IntegrableOn (fun r => w r * (δ / 2)) S :=
        (hw.mul continuous_const).continuousOn.integrableOn_compact (K := S) isCompact_Icc
      refine setIntegral_mono_on hf hb measurableSet_Icc (fun r hr => ?_)
      have hr' : dist r (1 : ℝ) < η := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        linarith [hr.2]
      have hw0 := radialWeight_nonneg hεpos (show 0 ≤ r from zero_le_one.trans hr.1)
      rw [norm_mul, Real.norm_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq, Real.norm_eq_abs] using
        (hcont hr').le) hw0
    _ = δ / 2 := by rw [integral_mul_const, hmass, one_mul]
    _ < δ := by linarith

open Set Metric in
def sphereAverage (F : E → E) (r : ℝ) : ℝ :=
  r ^ (Module.finrank ℝ E - 1) *
    ∫ θ : sphere (0 : E) 1, ⟪(θ : E), F (r • (θ : E))⟫_ℝ ∂μ.toSphere

open Set Metric in
theorem sphereAverage_continuous {F : E → E} (hF : Continuous F) :
    Continuous (sphereAverage (μ := μ) F) := by
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc : Continuous (Function.uncurry (fun (r : ℝ) (θ : sphere (0 : E) 1) =>
      ⟪(θ : E), F (r • (θ : E))⟫_ℝ)) := by
    change Continuous (fun p : ℝ × sphere (0 : E) 1 =>
      ⟪(p.2 : E), F (p.1 • (p.2 : E))⟫_ℝ)
    fun_prop
  unfold sphereAverage
  refine (continuous_id.pow _).mul ?_
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := μ.toSphere)
    hc isCompact_univ

open Set Metric in
theorem integral_cutoff_sphere [Nontrivial E] (basis : OrthonormalBasis ι ℝ E) {F : E → E}
    (hF : ContDiff ℝ 1 F) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ 1) :
    (∫ x, ballCutoff ε x * divergence basis F x ∂μ) =
      ∫ r in Icc 1 (1 + ε), radialWeight ε r * sphereAverage (μ := μ) F r := by
  let g : E → ℝ := fun x => (deriv Real.smoothTransition ((‖x‖ ^ 2 - 1) / ε) / ε) *
    (2 * ⟪x, F x⟫_ℝ)
  have he (x : E) : g x * ‖x‖ = radialWeight ε ‖x‖ * ⟪x, F x⟫_ℝ := by
    unfold g radialWeight
    ring
  have hcg : Continuous g := by
    have hd : Continuous (deriv Real.smoothTransition) :=
      Real.smoothTransition.contDiff.continuous_deriv (n := 1) (by simp)
    have hf := hF.continuous
    unfold g
    fun_prop
  have hsg : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
    intro x hx
    have hr : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hz := radialWeight_zero_above hε (show 1 + ε < ‖x‖ by linarith)
    have hy := he x
    rw [hz, zero_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_right (by linarith)
  rw [integral_explicit_cutoff basis hF hε hle]
  change (∫ x, g x ∂μ) = _
  rw [integral_polar_sliced (hcg.integrable_of_hasCompactSupport hsg)]
  calc
    _ = ∫ r in Ioi (0 : ℝ), radialWeight ε r * sphereAverage (μ := μ) F r := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      have hθ (θ : sphere (0 : E) 1) : ‖(θ : E)‖ = 1 := by
        simpa [mem_sphere, dist_zero_right] using θ.property
      have eg : (fun θ : sphere (0 : E) 1 => g (r • (θ : E))) =
          fun θ : sphere (0 : E) 1 => radialWeight ε r * ⟪(θ : E), F (r • (θ : E))⟫_ℝ := by
        funext θ
        simp only [g, norm_smul, Real.norm_of_nonneg hr.out.le, hθ θ, mul_one, real_inner_smul_left,
          radialWeight]
        ring
      rw [eg, integral_const_mul, sphereAverage]
      ring
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      · intro r hr
        exact zero_lt_one.trans_le hr.1
      · intro r hr
        rcases lt_or_ge r 1 with hlt | hge
        · simp [radialWeight_zero_below hε hr.1.out.le hlt]
        · have hgt : 1 + ε < r := lt_of_not_ge (fun h => hr.2 ⟨hge, h⟩)
          simp [radialWeight_zero_above hε hgt]

open Filter Set Metric in
theorem integral_divergence_unit_ball [Nontrivial E] (basis : OrthonormalBasis ι ℝ E)
    {F : E → E} (hF : ContDiff ℝ 1 F) :
    (∫ x in closedBall (0 : E) 1, divergence basis F x ∂μ) =
      ∫ θ : sphere (0 : E) 1, ⟪(θ : E), F θ⟫_ℝ ∂μ.toSphere := by
  have hc : Continuous (divergence basis F) := by
    unfold divergence
    apply continuous_finsetSum
    intro i hi
    exact (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).inner continuous_const)
  have hv := cutoff_integral_tendsto (μ := μ) hc
  have hs := radial_average_tendsto (sphereAverage_continuous (μ := μ) hF.continuous)
  have he (n : ℕ) := integral_cutoff_sphere (μ := μ) basis hF
    (cutoffWidth_pos n) (cutoffWidth_le_one n)
  have ht := tendsto_nhds_unique hv (hs.congr (fun n => (he n).symm))
  simpa [sphereAverage] using ht

open Set Metric in
theorem pohozaev_unit_ball [Nontrivial E] [CompleteSpace E]
    (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E) (u : E → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u)
    (hAs : ∀ x ∈ closedBall (0 : E) 1, ∀ v w, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ)
    (hPDE : ∀ x ∈ closedBall (0 : E) 1, divergence basis (fun z => A z (gradient u z)) x = 0) :
    (∫ θ : sphere (0 : E) 1, tangentialEnergy (A θ) θ (tangent θ (gradient u θ)) ∂μ.toSphere) =
      (∫ θ : sphere (0 : E) 1, ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2 ∂μ.toSphere) +
        ∫ x in closedBall (0 : E) 1, bulk basis A (gradient u) x ∂μ := by
  let p := gradient u
  have hp : ContDiff ℝ 1 p := by
    let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L.contDiff.comp (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hX : ContDiff ℝ 1 (fun z => A z z) := hA.clm_apply contDiff_id
  have hw : ContDiff ℝ 1 (fun z => A z (p z)) := hA.clm_apply hp
  have hf : ContDiff ℝ 1 (flux A p) := by
    unfold flux
    exact ((hp.inner ℝ hw).fun_smul hX).sub
      ((contDiff_const.mul (hX.inner ℝ hp)).fun_smul hw)
  have hv :
      (∫ x in closedBall (0 : E) 1, divergence basis (flux A p) x ∂μ) =
        ∫ x in closedBall (0 : E) 1, bulk basis A p x ∂μ :=
    setIntegral_congr_fun measurableSet_closedBall (fun x hx =>
      flux_divergence basis A u x (hA.differentiable one_ne_zero x) hu.contDiffAt
        (hAs x hx) (hPDE x hx))
  let T : sphere (0 : E) 1 → ℝ := fun θ => tangentialEnergy (A θ) θ (tangent θ (p θ))
  let C : sphere (0 : E) 1 → ℝ := fun θ => ⟪(θ : E), A θ (p θ)⟫_ℝ ^ 2
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hpc := hp.continuous
  have hAc := hA.continuous
  have hcT : Continuous T := by unfold T tangentialEnergy tangent; fun_prop
  have hcC : Continuous C := by unfold C; fun_prop
  have hT : Integrable T μ.toSphere := hcT.integrable_of_hasCompactSupport (.of_compactSpace T)
  have hC : Integrable C μ.toSphere := hcC.integrable_of_hasCompactSupport (.of_compactSpace C)
  have hb :
      (∫ θ : sphere (0 : E) 1, ⟪(θ : E), flux A p θ⟫_ℝ ∂μ.toSphere) =
        ∫ θ, T θ - C θ ∂μ.toSphere := by
    apply integral_congr_ae
    filter_upwards with θ
    rw [real_inner_comm (flux A p θ) θ]
    exact sphere_integrand A p θ (hAs θ (sphere_subset_closedBall θ.property))
  have hid := (integral_divergence_unit_ball (μ := μ) basis hf).trans hb
  rw [hv, integral_sub hT hC] at hid
  change (∫ θ, T θ ∂μ.toSphere) = (∫ θ, C θ ∂μ.toSphere) + _
  linarith

open Set Metric in
omit [MeasurableSpace E] [BorelSpace E] in
theorem bulk_shift_nonnegative (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E)
    (hA : ContDiff ℝ 1 A) {lower : ℝ} (hlower : 0 < lower)
    (hell : ∀ x ∈ closedBall (0 : E) 1, ∀ v : E, lower * ‖v‖ ^ 2 ≤ ⟪v, A x v⟫_ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closedBall (0 : E) 1, ∀ v : E,
      0 ≤ bulk basis A (fun _ => v) x + K * ⟪v, A x v⟫_ℝ := by
  let X : E → E := fun x => A x x
  have hX : ContDiff ℝ 1 X := hA.clm_apply contDiff_id
  have hDX := hX.continuous_fderiv (by simp)
  have hDA := hA.continuous_fderiv (by simp)
  have hA' := hA.continuous
  have hX' := hX.continuous
  have hdiv : Continuous (divergence basis X) := by
    unfold divergence
    exact continuous_finsetSum _ fun i _ =>
      (hDX.clm_apply continuous_const).inner continuous_const
  let q : E × E → ℝ := fun z => |bulk basis A (fun _ => z.2) z.1|
  have hq : Continuous q := by
    change Continuous fun z : E × E =>
      |divergence basis X z.1 * ⟪z.2, A z.1 z.2⟫_ℝ +
        ⟪z.2, fderiv ℝ A z.1 (X z.1) z.2⟫_ℝ -
        2 * ⟪fderiv ℝ X z.1 (A z.1 z.2), z.2⟫_ℝ|
    fun_prop
  let D := closedBall (0 : E) 1 ×ˢ sphere (0 : E) 1
  have hD : IsCompact D := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨m, hm⟩ := hD.bddAbove_image hq.continuousOn
  let K := (max m 0) / lower
  have hK : 0 ≤ K := div_nonneg (le_max_right m 0) hlower.le
  refine ⟨K, hK, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, bulk]
  let e := ‖v‖⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hn]
  have hE : (x, e) ∈ D := ⟨hx, mem_sphere.mpr (by simpa [dist_zero_right] using hunit)⟩
  have hbound : |bulk basis A (fun _ => e) x| ≤ max m 0 :=
    (hm ⟨(x, e), hE, rfl⟩).trans (le_max_left _ _)
  have hscale : ‖v‖ • e = v := by
    rw [show e = ‖v‖⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hb : bulk basis A (fun _ => v) x = ‖v‖ ^ 2 * bulk basis A (fun _ => e) x := by
    conv_lhs => rw [← hscale]
    simp only [bulk, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hmul : K * lower = max m 0 := by
    dsimp [K]
    exact div_mul_cancel₀ _ hlower.ne'
  have hlow : -(max m 0) * ‖v‖ ^ 2 ≤ bulk basis A (fun _ => v) x := by
    rw [hb, mul_comm (-(max m 0))]
    exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le hbound) (sq_nonneg _)
  have huv := mul_le_mul_of_nonneg_left (hell x hx v) hK
  rw [← mul_assoc, hmul] at huv
  linarith

open Set Metric in
theorem signed_identity [CompleteSpace E] (basis : OrthonormalBasis ι ℝ E) (A : E → E →L[ℝ] E)
    (hA : ContDiff ℝ 1 A) {K : ℝ} {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hid :
      (∫ θ : sphere (0 : E) 1, tangentialEnergy (A θ) θ (tangent θ (gradient u θ)) ∂μ.toSphere) =
        (∫ θ : sphere (0 : E) 1, ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2 ∂μ.toSphere) +
          ∫ x in closedBall (0 : E) 1, bulk basis A (gradient u) x ∂μ) :
    (∫ θ : sphere (0 : E) 1, tangentialEnergy (A θ) θ (tangent θ (gradient u θ)) ∂μ.toSphere) +
        K * (∫ x in closedBall (0 : E) 1, ⟪gradient u x, A x (gradient u x)⟫_ℝ ∂μ) =
      (∫ θ : sphere (0 : E) 1, ⟪(θ : E), A θ (gradient u θ)⟫_ℝ ^ 2 ∂μ.toSphere) +
        ∫ x in closedBall (0 : E) 1, (bulk basis A (gradient u) x +
          K * ⟪gradient u x, A x (gradient u x)⟫_ℝ) ∂μ := by
  let X : E → E := fun x => A x x
  have hX : ContDiff ℝ 1 X := hA.clm_apply contDiff_id
  have hDX := hX.continuous_fderiv (by simp)
  have hDA := hA.continuous_fderiv (by simp)
  have hA' := hA.continuous
  have hX' := hX.continuous
  have hp : Continuous (gradient u) := by
    let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L.continuous.comp (hu.continuous_fderiv (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
  have hdiv : Continuous (divergence basis X) := by
    unfold divergence
    exact continuous_finsetSum _ fun i _ =>
      (hDX.clm_apply continuous_const).inner continuous_const
  have hc : Continuous (bulk basis A (gradient u)) := by
    unfold bulk
    change Continuous (fun x => divergence basis X x * ⟪gradient u x, A x (gradient u x)⟫_ℝ +
      ⟪gradient u x, fderiv ℝ A x (X x) (gradient u x)⟫_ℝ -
      2 * ⟪fderiv ℝ X x (A x (gradient u x)), gradient u x⟫_ℝ)
    fun_prop
  have he : Continuous (fun x => K * ⟪gradient u x, A x (gradient u x)⟫_ℝ) := by
    fun_prop
  rw [integral_add (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (he.continuousOn.integrableOn_compact (isCompact_closedBall _ _)), integral_const_mul, hid]
  ring

end Integration

end

end OMA.Pohozaev437410

open OMA.S_mo_437410 OMA.Pohozaev437410 MeasureTheory Metric in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_437410.main := by
  intro E ι _ _ _ _ _ _ _ _ μ _ basis A hA lower upper hlower hAs hEll
  obtain ⟨K, hK, hshift⟩ := bulk_shift_nonnegative basis A hA hlower
    (fun x hx v => (hEll x hx v).1)
  refine ⟨K, hK, fun u hu hPDE => ?_⟩
  have hid := pohozaev_unit_ball (μ := μ) basis A u hA hu hAs hPDE
  refine ⟨?_, ?_, ?_, hid, signed_identity (μ := μ) basis A hA hu hid⟩
  · intro x hx
    refine ⟨?_, flux_divergence basis A u x (hA.differentiable one_ne_zero x)
      hu.contDiffAt (hAs x hx) (hPDE x hx)⟩
    rw [flux, hAs x hx x (gradient u x)]
  · intro θ
    have hx := sphere_subset_closedBall θ.property
    have hn : ‖(θ : E)‖ = 1 := by
      simpa [dist_zero_right] using θ.property
    exact tangentialEnergy_bounds (θ : E) (tangent (θ : E) (gradient u θ)) hn (tangent_orthogonal hn _)
      hlower (hAs θ hx) (fun v => (hEll θ hx v).1) (fun v => (hEll θ hx v).2)
  · intro x hx
    exact ⟨(mul_nonneg hlower.le (sq_nonneg _)).trans (hEll x hx (gradient u x)).1,
      hshift x hx (gradient u x)⟩
