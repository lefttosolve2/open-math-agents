import OMAStatements.S_mo_295752

/-!
The complete flow scales two coordinates oppositely by exponential factors
depending on the third. Its divergence-free polynomial vector field gives the
quantized symbol. In the ray where the first coordinate is exp (2 * z^2),
the transported Gaussian loses even the order-one decay bound.
-/


open MeasureTheory Set Filter
open scoped SchwartzMap Nat Topology ComplexInnerProductSpace

namespace TransportAudit

abbrev E := EuclideanSpace ℝ (Fin 3)

def point (x y z : ℝ) : E := WithLp.toLp 2 ![x, y, z]

noncomputable def flow (t : ℝ) (p : E) : E :=
  point (Real.exp (t * p 2 ^ 2) * p 0) (Real.exp (-t * p 2 ^ 2) * p 1) (p 2)

@[simp] theorem point_x (x y z : ℝ) : point x y z 0 = x := rfl
@[simp] theorem point_y (x y z : ℝ) : point x y z 1 = y := rfl
@[simp] theorem point_z (x y z : ℝ) : point x y z 2 = z := rfl

theorem flow_zero (p : E) : flow 0 p = p := by
  ext i
  fin_cases i <;> simp [flow]

theorem flow_add (s t : ℝ) (p : E) : flow (s + t) p = flow s (flow t p) := by
  ext i
  fin_cases i
  · simp [flow, add_mul, Real.exp_add, mul_assoc]
  · simp [flow, add_mul, Real.exp_add, mul_assoc]
    ring
  · simp [flow]

theorem opposite_scalings (t z : ℝ) :
    Real.exp (t * z ^ 2) * Real.exp (-t * z ^ 2) = 1 := by
  rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

noncomputable def coord (i : Fin 3) : E →L[ℝ] ℝ := PiLp.proj 2 _ i

noncomputable def coordinates : E ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _

noncomputable def coordDeriv (t : ℝ) (p : E) (i : Fin 3) : E →L[ℝ] ℝ :=
  ![(p 0 * (Real.exp (t * p 2 ^ 2) * (t * (2 * p 2)))) • coord 2 +
      Real.exp (t * p 2 ^ 2) • coord 0,
    (p 1 * (Real.exp (-t * p 2 ^ 2) * (-t * (2 * p 2)))) • coord 2 +
      Real.exp (-t * p 2 ^ 2) • coord 1, coord 2] i

noncomputable def flowDeriv (t : ℝ) (p : E) : E →L[ℝ] E :=
  coordinates.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (coordDeriv t p))

theorem hasFDerivAt_flow (t : ℝ) (p : E) : HasFDerivAt (flow t) (flowDeriv t p) p := by
  have h (i : Fin 3) : HasFDerivAt (fun x : E => x i) (coord i) p :=
    (coord i).hasFDerivAt
  have hexp (s : ℝ) := ((((h 2).pow 2).const_mul s).exp)
  have hcoordDeriv (s : ℝ) (i : Fin 3) :
      HasFDerivAt (fun x : E => Real.exp (s * x 2 ^ 2) * x i)
        ((p i * (Real.exp (s * p 2 ^ 2) * (s * (2 * p 2)))) • coord 2 +
          Real.exp (s * p 2 ^ 2) • coord i) p := by
    have heq :
        (p i * (Real.exp (s * p 2 ^ 2) * (s * (2 * p 2)))) • coord 2 +
          Real.exp (s * p 2 ^ 2) • coord i =
        Real.exp (s * p 2 ^ 2) • coord i +
          p i • Real.exp (s * p 2 ^ 2) • s • (2 • p 2 ^ (2 - 1)) • coord 2 := by
      ext x
      simp
      ring
    rw [heq]
    exact (hexp s).mul (h i)
  have hcoord : HasFDerivAt (fun q : E => coordinates (flow t q))
      (ContinuousLinearMap.pi (coordDeriv t p)) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hcoordDeriv t 0
    · exact hcoordDeriv (-t) 1
    · exact h 2
  simpa only [flowDeriv, Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using
    (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp p hcoord)

theorem flow_injective (t : ℝ) : Function.Injective (flow t) := by
  intro p q h
  have hleft (p : E) : flow (-t) (flow t p) = p := by
    rw [← flow_add, neg_add_cancel, flow_zero]
  simpa only [hleft] using congrArg (flow (-t)) h

theorem flow_surjective (t : ℝ) : Function.Surjective (flow t) := by
  intro p
  exact ⟨flow (-t) p, by rw [← flow_add, add_neg_cancel, flow_zero]⟩

theorem flowDeriv_det (t : ℝ) (p : E) : (flowDeriv t p).det = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.det (flowDeriv t p).toLinearMap = 1
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply]
  change
    coordDeriv t p 0 (b 0) * coordDeriv t p 1 (b 1) * coordDeriv t p 2 (b 2) -
    coordDeriv t p 0 (b 0) * coordDeriv t p 1 (b 2) * coordDeriv t p 2 (b 1) -
    coordDeriv t p 0 (b 1) * coordDeriv t p 1 (b 0) * coordDeriv t p 2 (b 2) +
    coordDeriv t p 0 (b 1) * coordDeriv t p 1 (b 2) * coordDeriv t p 2 (b 0) +
    coordDeriv t p 0 (b 2) * coordDeriv t p 1 (b 0) * coordDeriv t p 2 (b 1) -
    coordDeriv t p 0 (b 2) * coordDeriv t p 1 (b 1) * coordDeriv t p 2 (b 0) = 1
  have hb (i j : Fin 3) : coord i (b j) = if i = j then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin 3) ℝ j) i = _
    rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simpa [coordDeriv, hb, neg_mul] using opposite_scalings t (p 2)

theorem flow_preserving (t : ℝ) : MeasurePreserving (flow t) (volume : Measure E) volume := by
  have hc : Continuous (flow t) := continuous_iff_continuousAt.mpr
    (fun p => (hasFDerivAt_flow t p).continuousAt)
  refine ⟨hc.measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure E)
    (s := univ) MeasurableSet.univ.nullMeasurableSet
    (fun p _ => (hasFDerivAt_flow t p).hasFDerivWithinAt) (flow_injective t).injOn
  simpa [flowDeriv_det, withDensity_const, (flow_surjective t).range_eq] using h

noncomputable abbrev H := Lp ℂ 2 (volume : Measure E)

noncomputable def pullback (t : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (flow (-t)) (flow_preserving (-t))

theorem pullback_zero (f : H) : pullback 0 f = f := by
  have h : flow 0 = id := funext flow_zero
  simp [pullback, neg_zero, Lp.compMeasurePreservingₗᵢ, h]

theorem pullback_add (s t : ℝ) (f : H) :
    pullback (s + t) f = pullback s (pullback t f) := by
  change Lp.compMeasurePreserving (flow (-(s + t))) (flow_preserving _) f =
    Lp.compMeasurePreserving (flow (-s)) (flow_preserving _)
      (Lp.compMeasurePreserving (flow (-t)) (flow_preserving _) f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext p
  rw [Function.comp_apply, ← flow_add]
  congr 2
  ring

noncomputable def transport (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (pullback t)
    (fun f => ⟨pullback (-t) f, by rw [← pullback_add, add_neg_cancel, pullback_zero]⟩)

theorem transport_zero (f : H) : transport 0 f = f := pullback_zero f

theorem transport_add (s t : ℝ) (f : H) :
    transport (s + t) f = transport s (transport t f) := pullback_add s t f

theorem transport_coeFn (t : ℝ) (f : H) :
    (transport t f : E → ℂ) =ᵐ[volume] f ∘ flow (-t) :=
  Lp.coeFn_compMeasurePreserving f (flow_preserving (-t))

theorem continuous_time_flow (p : E) : Continuous (fun t : ℝ => flow (-t) p) := by
  change Continuous (fun t : ℝ => coordinates.symm
    ![Real.exp (-t * p 2 ^ 2) * p 0, Real.exp (- -t * p 2 ^ 2) * p 1, p 2])
  apply coordinates.symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

private theorem transport_ae_schwartz (t : ℝ) (f : 𝓢(E, ℂ)) :
    (transport t (f.toLp 2 volume) : E → ℂ) =ᵐ[volume] fun p => f (flow (-t) p) :=
  (transport_coeFn t (f.toLp 2 volume)).trans <|
    (flow_preserving (-t)).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2 volume)

theorem transport_continuousAt_schwartz (f : 𝓢(E, ℂ)) :
    ContinuousAt (fun t : ℝ => transport t (f.toLp 2 volume)) 0 := by
  let v := f.toLp 2 volume
  let J := fun t p => inner ℂ (f p) (f (flow (-t) p))
  have hj (t : ℝ) : inner ℂ v (transport t v) = ∫ p, J t p ∂volume := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.coeFn_toLp 2 volume, transport_ae_schwartz t f] with p hp htp
    change inner ℂ (v p) (transport t v p) = _
    rw [hp, htp]
  obtain ⟨C, _, hC⟩ := f.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC
  have hcont (t : ℝ) :
      Continuous (J t) := f.continuous.inner
    (f.continuous.comp (continuous_iff_continuousAt.mpr
      (fun p => (hasFDerivAt_flow (-t) p).continuousAt)))
  have hlim : Tendsto (fun t => inner ℂ v (transport t v)) (𝓝 0)
      (𝓝 (inner ℂ v v)) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure E)) (l := 𝓝 (0 : ℝ)) (F := J) (f := J 0)
      (fun p => ‖f p‖ * C)
      (Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun p =>
        (norm_inner_le_norm (𝕜 := ℂ) _ _).trans <|
          mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
      (f.integrable.norm.mul_const C)
      (ae_of_all _ fun p => ((continuous_const.inner
        (f.continuous.comp (continuous_time_flow p))).continuousAt :
        ContinuousAt (fun t => J t p) 0))
    simpa only [← hj, transport_zero] using ht
  rw [ContinuousAt, transport_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (t : ℝ) : ‖transport t v - v‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (inner ℂ v (transport t v)).re + ‖v‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (transport t).norm_map]
    rfl
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hsq : Tendsto (fun t => ‖transport t v - v‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp only [hnorm]
    have ht : Tendsto (fun t => ‖v‖ ^ 2 - 2 * (inner ℂ v (transport t v)).re + ‖v‖ ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (‖v‖ ^ 2 - 2 * (inner ℂ v v).re + ‖v‖ ^ 2)) :=
      ((tendsto_const_nhds (x := ‖v‖ ^ 2)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hre)).add
        (tendsto_const_nhds (x := ‖v‖ ^ 2))
    convert ht using 1
    congr 1
    rw [inner_self_eq_norm_sq_to_K]
    simp [pow_two, Complex.mul_re]
    ring
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hs

theorem transport_continuousAt_zero (v : H) : ContinuousAt (fun t : ℝ => transport t v) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure E))
    (p := 2) (by norm_num)
  obtain ⟨f, hf⟩ := (Metric.denseRange_iff.mp hd) v (ε / 3) hε3
  change dist v (f.toLp 2 volume) < ε / 3 at hf
  let w := f.toLp 2 volume
  obtain ⟨δ, hδ, ht⟩ :=
    Metric.continuousAt_iff.mp (transport_continuousAt_schwartz f) (ε / 3) hε3
  refine ⟨δ, hδ, fun t hti => ?_⟩
  have ht' : dist (transport t w) w < ε / 3 := by simpa only [transport_zero] using ht hti
  rw [transport_zero]
  calc
    dist (transport t v) v ≤ dist (transport t v) (transport t w) +
        dist (transport t w) w + dist w v := by
      exact (dist_triangle _ w _).trans (add_le_add (dist_triangle _ (transport t w) _) le_rfl)
    _ < ε := by
      rw [(transport t).isometry.dist_eq, dist_comm w v]
      linarith

theorem transport_continuous (v : H) : Continuous (fun t : ℝ => transport t v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hshift : ContinuousAt (fun s : ℝ => transport (s - t) v) t := by
    have hs : ContinuousAt (fun s : ℝ => s - t) t := by fun_prop
    exact (transport_continuousAt_zero v).comp_of_eq hs (sub_self t)
  have h := (transport t).continuous.continuousAt.comp hshift
  convert h using 1
  funext s
  show transport s v = transport t (transport (s - t) v)
  rw [← transport_add, add_sub_cancel]

noncomputable def negVelocity (p : E) : E :=
  point (-(p 2 ^ 2 * p 0)) (p 2 ^ 2 * p 1) 0

theorem hasDerivAt_time_flow (t : ℝ) (p : E) :
    HasDerivAt (fun s : ℝ => flow (-s) p) (negVelocity (flow (-t) p)) t := by
  have ht (c : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (s * c))
      (Real.exp (t * c) * c) t := by
    simpa using (((hasDerivAt_id t).mul_const c).exp)
  have hcoord : HasDerivAt (fun s : ℝ => coordinates (flow (-s) p))
      (coordinates (negVelocity (flow (-t) p))) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun s : ℝ => Real.exp (-s * p 2 ^ 2) * p 0)
        (-(p 2 ^ 2 * (Real.exp (-t * p 2 ^ 2) * p 0))) t
      rw [show (fun s : ℝ => Real.exp (-s * p 2 ^ 2) * p 0) =
          (fun s => Real.exp (s * -(p 2 ^ 2)) * p 0) by
          funext s
          rw [neg_mul, mul_neg]]
      rw [show -(p 2 ^ 2 * (Real.exp (-t * p 2 ^ 2) * p 0)) =
          Real.exp (t * -(p 2 ^ 2)) * -(p 2 ^ 2) * p 0 by
          simp only [neg_mul, mul_neg]
          ring]
      exact (ht (-(p 2 ^ 2))).mul_const (p 0)
    · change HasDerivAt (fun s : ℝ => Real.exp (- -s * p 2 ^ 2) * p 1)
        (p 2 ^ 2 * (Real.exp (- -t * p 2 ^ 2) * p 1)) t
      simp only [neg_neg]
      rw [show p 2 ^ 2 * (Real.exp (t * p 2 ^ 2) * p 1) =
        Real.exp (t * p 2 ^ 2) * p 2 ^ 2 * p 1 by ring]
      exact (ht (p 2 ^ 2)).mul_const (p 1)
    · exact hasDerivAt_const t (p 2)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using
    (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hcoord)

theorem hasDerivAt_transport_pointwise (f : 𝓢(E, ℂ)) (t : ℝ) (p : E) :
    HasDerivAt (fun s : ℝ => f (flow (-s) p))
      (fderiv ℝ f (flow (-t) p) (negVelocity (flow (-t) p))) t := by
  exact (f.differentiable (flow (-t) p)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time_flow t p)

private theorem transport_inner_schwartz (f h : 𝓢(E, ℂ)) (t : ℝ) :
    inner ℂ (h.toLp 2 volume) (transport t (f.toLp 2 volume)) =
      ∫ p, inner ℂ (h p) (f (flow (-t) p)) ∂volume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp 2 volume, transport_ae_schwartz t f] with p hp htp
  rw [hp, htp]

private theorem transport_inner_deriv (f g h : 𝓢(E, ℂ))
    (hg : ∀ p, fderiv ℝ f p (negVelocity p) = g p) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (h.toLp 2 volume) (transport s (f.toLp 2 volume)))
      (inner ℂ (h.toLp 2 volume) (transport t (g.toLp 2 volume))) t := by
  simp only [transport_inner_schwartz]
  obtain ⟨C, _, hC⟩ := g.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC
  let F (s : ℝ) (p : E) := inner ℂ (h p) (f (flow (-s) p))
  let G (s : ℝ) (p : E) := inner ℂ (h p) (g (flow (-s) p))
  have hF (s : ℝ) : Continuous (F s) := h.continuous.inner (f.continuous.comp
    (continuous_iff_continuousAt.mpr (fun p => (hasFDerivAt_flow (-s) p).continuousAt)))
  have hG (s : ℝ) : Continuous (G s) := h.continuous.inner (g.continuous.comp
    (continuous_iff_continuousAt.mpr (fun p => (hasFDerivAt_flow (-s) p).continuousAt)))
  have hnorm (x : E) (s : ℝ) : ‖G s x‖ ≤ ‖h x‖ * C :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans <|
      mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hbase : Integrable (F t) volume := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (h.toLp 2 volume) (transport t (f.toLp 2 volume))
    apply hi.congr
    filter_upwards [h.coeFn_toLp 2 volume, transport_ae_schwartz t f] with p hp htp
    simp [F, hp, htp]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E)) (F := F) (F' := G)
    (s := univ) (bound := fun p => ‖h p‖ * C) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hbase
    (hG t).aestronglyMeasurable (ae_of_all _ fun p s _ => hnorm p s)
    (h.integrable.norm.mul_const C) ?_).2
  refine ae_of_all _ fun p s _ => ?_
  have hp := hasDerivAt_transport_pointwise f s p
  rw [hg] at hp
  simpa [F, G] using (hasDerivAt_const s (h p)).inner ℂ hp

theorem transport_strong_deriv (f g : 𝓢(E, ℂ))
    (hg : ∀ p, fderiv ℝ f p (negVelocity p) = g p) (t : ℝ) :
    HasDerivAt (fun s => transport s (f.toLp 2 volume))
      (transport t (g.toLp 2 volume)) t := by
  let v := f.toLp 2 volume
  let w := g.toLp 2 volume
  let I (t : ℝ) := ∫ s in 0..t, transport s w
  have hI (t : ℝ) : HasDerivAt I (transport t w) t :=
    intervalIntegral.integral_hasDerivAt_right ((transport_continuous w).intervalIntegrable _ _)
      (transport_continuous w).aestronglyMeasurable.stronglyMeasurableAtFilter
      (transport_continuous w).continuousAt
  have hEq (t : ℝ) : transport t v - I t = v := by
    have hdense := SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure E))
      (p := 2) (by norm_num)
    have hinner (u : H) : inner ℂ u (transport t v - I t) = inner ℂ u v := by
      refine hdense.induction_on u (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) ?_
      intro h
      let u := h.toLp 2 volume
      have hderiv (s : ℝ) : HasDerivAt
          (fun s => inner ℂ u (transport s v - I s)) 0 s := by
        have h₁ := transport_inner_deriv f g h hg s
        have h₂ := (hasDerivAt_const s u).inner ℂ (hI s)
        refine ((h₁.sub h₂).congr_deriv (by simp [u, w])).congr_of_eventuallyEq ?_
        exact Eventually.of_forall (fun _ => by simp [inner_sub_right, u, v])
      have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
        (fun s => (hderiv s).deriv) t 0
      simpa only [u, I, intervalIntegral.integral_same, sub_zero, transport_zero,
        SchwartzMap.toLpCLM_apply] using hconst
    have hz := hinner (transport t v - I t - v)
    have hs : inner ℂ (transport t v - I t - v) (transport t v - I t - v) = 0 := by
      rw [inner_sub_right, hz, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hs)
  have heq : (fun s => transport s v) = (fun s => v + I s) := by
    funext s
    exact (sub_eq_iff_eq_add.mp (hEq s))
  rw [heq]
  refine (((hasDerivAt_const t v).add (hI t)).congr_deriv (zero_add _)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall (fun _ => rfl)

noncomputable def gaussian (p : E) : ℂ :=
  (Real.exp (-(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) : ℝ)

private theorem pow_mul_gauss_le (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2) ≤ 2 ^ m * m ! * Real.exp 1 := by
  have hp : 1 + r ≤ 2 * (1 + r ^ 2) := by nlinarith [sq_nonneg (r - 1)]
  have hfac : 0 < (m ! : ℝ) := by positivity
  have hbound := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp
    (x := 1 + r ^ 2) (by positivity) m)
  calc
    (1 + r) ^ m * Real.exp (-r ^ 2) ≤
        (2 * (1 + r ^ 2)) ^ m * Real.exp (-r ^ 2) := by gcongr
    _ = 2 ^ m * (1 + r ^ 2) ^ m * Real.exp (-r ^ 2) := by rw [mul_pow]
    _ ≤ 2 ^ m * (Real.exp (1 + r ^ 2) * m !) * Real.exp (-r ^ 2) := by gcongr
    _ = _ := by
      rw [show 2 ^ m * (Real.exp (1 + r ^ 2) * m !) * Real.exp (-r ^ 2) =
        2 ^ m * m ! * (Real.exp (1 + r ^ 2) * Real.exp (-r ^ 2)) by ring]
      rw [← Real.exp_add, add_neg_cancel_right]

noncomputable def gaussianReal : 𝓢(E, ℝ) where
  toFun p := Real.exp (-‖p‖ ^ 2)
  smooth' := (Function.hasTemperateGrowth_norm_sq (H := E)).neg.1.exp
  decay' k n := by
    let q : E → ℝ := fun p => -‖p‖ ^ 2
    have hq : q.HasTemperateGrowth := (Function.hasTemperateGrowth_norm_sq (H := E)).neg
    obtain ⟨a, C, hC, hbound⟩ := hq.norm_iteratedFDeriv_le_uniform n
    let m := k + a * n
    refine ⟨n ! * (max 1 C) ^ n * (2 ^ m * m ! * Real.exp 1), fun p => ?_⟩
    let D : ℝ := max 1 C * (1 + ‖p‖) ^ a
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    have he (i : ℕ) (_ : i ≤ n) : ‖iteratedFDeriv ℝ i Real.exp (q p)‖ ≤ Real.exp (q p) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      exact le_of_eq (Real.norm_of_nonneg (Real.exp_nonneg _))
    have hd (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i q p‖ ≤ D ^ i := by
      exact (hbound i hin p).trans <|
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans <|
          le_self_pow₀ hD (by omega)
    have hder := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1
      (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)) p he hd
    change ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) p‖ ≤ _
    calc
      _ ≤ (1 + ‖p‖) ^ k * (n ! * Real.exp (q p) * D ^ n) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
          (le_add_of_nonneg_left zero_le_one) _) hder (norm_nonneg _) (by positivity)
      _ = n ! * (max 1 C) ^ n * ((1 + ‖p‖) ^ m * Real.exp (-‖p‖ ^ 2)) := by
        simp only [D, m, q, mul_pow, pow_mul, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_gauss_le m ‖p‖ (norm_nonneg _))
        (by positivity)

noncomputable def gaussianSchwartz : 𝓢(E, ℂ) :=
  gaussianReal.postcompCLM Complex.ofRealCLM

theorem gaussianSchwartz_apply (p : E) : gaussianSchwartz p = gaussian p := by
  change (Real.exp (-‖p‖ ^ 2) : ℂ) = gaussian p
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gaussian, Fin.sum_univ_three]

noncomputable def ray (z : ℝ) : E := point (Real.exp (2 * z ^ 2)) 0 z

theorem flow_ray (z : ℝ) : flow (-2) (ray z) = point 1 0 z := by
  ext i
  fin_cases i
  · simp only [flow, ray, point_z, point_x]
    rw [← Real.exp_add]
    exact (congrArg Real.exp (by ring)).trans Real.exp_zero
  · simp [flow, ray]
  · simp [flow, ray]

theorem ray_product (z : ℝ) :
    Real.exp (2 * z ^ 2) * ‖gaussian (flow (-2) (ray z))‖ = Real.exp (z ^ 2 - 1) := by
  rw [flow_ray]
  simp only [gaussian, point_x, point_y, point_z, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_add]
  congr 1
  ring

theorem ray_lower (z : ℝ) : Real.exp (2 * z ^ 2) ≤ ‖ray z‖ := by
  simpa only [ray, point_x, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (PiLp.norm_apply_le (ray z) (0 : Fin 3))

theorem no_schwartz_representative
    (f : 𝓢(E, ℂ)) (hf : ∀ p, f p = gaussian (flow (-2) p)) : False := by
  obtain ⟨C, hC, hbound⟩ := f.decay 1 0
  let z : ℝ := C + 2
  have hle := hbound (ray z)
  rw [pow_one, norm_iteratedFDeriv_zero, hf] at hle
  have hr := (mul_le_mul_of_nonneg_right (ray_lower z) (norm_nonneg _)).trans hle
  rw [ray_product] at hr
  have he := Real.add_one_le_exp (z ^ 2 - 1)
  dsimp [z] at hr he
  nlinarith [sq_nonneg C]

theorem transport_noSchwartz
    (f : 𝓢(E, ℂ)) (hf : ∀ p, f p = gaussian p) :
    ¬ ∃ ψ : 𝓢(E, ℂ), transport 2 (f.toLp 2 volume) = ψ.toLp 2 volume := by
  rintro ⟨ψ, hψ⟩
  have hcomp := (flow_preserving (-2)).quasiMeasurePreserving.ae_eq_comp
     (SchwartzMap.coeFn_toLp f 2 volume)
  have h := (transport_coeFn 2 (f.toLp 2 volume)).trans hcomp
  rw [hψ] at h
  have hcont : Continuous (fun p => f (flow (-2) p)) :=
    f.continuous.comp (continuous_iff_continuousAt.mpr
      (fun p => (hasFDerivAt_flow (-2) p).continuousAt))
  have hpoint := (ψ.continuous.ae_eq_iff_eq volume hcont).mp
    ((ψ.coeFn_toLp 2 volume).symm.trans h)
  exact no_schwartz_representative ψ fun p => (congrFun hpoint p).trans (hf _)

theorem transport_gaussian_noSchwartz :
    ¬ ∃ ψ : 𝓢(E, ℂ), transport 2 (gaussianSchwartz.toLp 2 volume) = ψ.toLp 2 volume :=
  transport_noSchwartz gaussianSchwartz gaussianSchwartz_apply

end TransportAudit


open Set Filter
open scoped ComplexInnerProductSpace LinearPMap

namespace TransportGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

variable (U : ℝ → H ≃ₗᵢ[ℂ] H)
variable (hzero : ∀ v, U 0 v = v)
variable (hadd : ∀ s t v, U (s + t) v = U s (U t v))

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
include hzero hadd in
theorem inner_move (t : ℝ) (v w : H) :
    inner ℂ (U (-t) v) w = inner ℂ v (U t w) := by
  rw [← (U t).toLinearIsometry.inner_map_map]
  change inner ℂ (U t (U (-t) v)) (U t w) = inner ℂ v (U t w)
  rw [← hadd, add_neg_cancel, hzero]

omit [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
include hadd in
theorem deriv_shift (v w : H) (t : ℝ)
    (h : HasDerivAt (fun s => U s (U t v)) w 0) :
    HasDerivAt (fun s => U s v) w t := by
  have hcomp := h.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  refine (hcomp.congr_deriv (one_smul _ _)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall (fun s => by simp [← hadd])

variable (A : H →ₗ.[ℂ] H)
variable (hd : Dense (A.domain : Set H))
variable (hA : ∀ v : A.domain, HasDerivAt (fun s => U s v) (Complex.I • A v) 0)

omit [IsScalarTower ℝ ℂ H] in
include hzero hd hA in
theorem derivative_mem_adjoint (v w : H)
    (hw : HasDerivAt (fun s => U s v) (Complex.I • w) 0) :
    (v, w) ∈ A†.graph := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  intro a b hab
  obtain ⟨a, rfl, rfl⟩ := (A.mem_graph_iff).mp hab
  have hder := (hA a).inner ℂ hw
  have hinner : (fun s => inner ℂ (U s a) (U s v)) = fun _ => inner ℂ (a : H) v :=
    funext fun s => (U s).toLinearIsometry.inner_map_map _ _
  change HasDerivAt (fun s => inner ℂ (U s a) (U s v)) _ 0 at hder
  rw [hinner] at hder
  have he := hder.unique (hasDerivAt_const 0 (inner ℂ (a : H) v))
  simp only [hzero, inner_smul_right, inner_smul_left, Complex.conj_I, neg_mul] at he
  change inner ℂ (A a) v - inner ℂ (a : H) w = 0
  apply (mul_eq_zero.mp (show Complex.I * (inner ℂ (A a) v - inner ℂ (a : H) w) = 0 by
    rw [mul_sub]
    linear_combination -he)).resolve_left Complex.I_ne_zero

variable (hcontinuous : ∀ v, Continuous (fun s => U s v))

include hzero hadd hd hA hcontinuous in
theorem adjoint_has_derivative (S : Set H) (hS : Dense S)
    (hdom : ∀ v ∈ S, ∀ t, U t v ∈ A.domain)
    (z : A†.domain) :
    HasDerivAt (fun s => U s z) (Complex.I • A† z) 0 := by
  let w := A† z
  let J (t : ℝ) := ∫ s in 0..t, U (-s) w
  have hcont : Continuous (fun s : ℝ => U (-s) w) :=
    (hcontinuous w).comp continuous_neg
  have hJ (t : ℝ) : HasDerivAt J (U (-t) w) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hz (t : ℝ) : U (-t) z = (z : H) - Complex.I • J t := by
    have hiOn (v : H) (hv : v ∈ S) :
        inner ℂ (U (-t) z) v = inner ℂ ((z : H) - Complex.I • J t) v := by
      have hD (s : ℝ) : HasDerivAt (fun r => inner ℂ (z : H) (U r v))
          (Complex.I * inner ℂ w (U s v)) s := by
        let vs : A.domain := ⟨U s v, hdom v hv s⟩
        have hr := deriv_shift U hadd v (Complex.I • A vs) s (hA vs)
        have hi := (hasDerivAt_const s (z : H)).inner ℂ hr
        have h := (A.adjoint_isFormalAdjoint hd) z vs
        simpa only [inner_smul_right, inner_zero_left, add_zero, ← h, vs, w] using hi
      have hE (s : ℝ) : HasDerivAt (fun r => inner ℂ ((z : H) - Complex.I • J r) v)
          (Complex.I * inner ℂ w (U s v)) s := by
        have hD' := (hasDerivAt_const s (z : H)).sub ((hJ s).const_smul Complex.I)
        have hr := hD'.inner ℂ (hasDerivAt_const s v)
        simpa only [Pi.sub_apply, Pi.smul_apply, zero_sub, inner_zero_right, zero_add,
          inner_neg_left, inner_smul_left, Complex.conj_I, neg_mul, neg_neg,
          inner_move U hzero hadd] using hr
      have hf (s : ℝ) : HasDerivAt
          (fun r => inner ℂ (z : H) (U r v) -
            inner ℂ ((z : H) - Complex.I • J r) v) 0 s := by
        refine (((hD s).sub (hE s)).congr_deriv (sub_self _)).congr_of_eventuallyEq ?_
        exact Eventually.of_forall (fun _ => rfl)
      have hc := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
        (fun s => (hf s).deriv) t 0
      simp only [hzero, J, intervalIntegral.integral_same, smul_zero, sub_zero, sub_self] at hc
      rw [inner_move U hzero hadd]
      exact sub_eq_zero.mp hc
    have hi := Continuous.ext_on hS (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) hiOn
    let d := U (-t) z - ((z : H) - Complex.I • J t)
    have he := congrFun hi d
    change inner ℂ (U (-t) z) d = inner ℂ ((z : H) - Complex.I • J t) d at he
    have hinner : inner ℂ d d = 0 := by
      change inner ℂ (U (-t) z - ((z : H) - Complex.I • J t)) d = 0
      rw [inner_sub_left, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  have heq : (fun s : ℝ => U s z) = fun s => (z : H) - Complex.I • J (-s) := by
    funext s
    simpa only [neg_neg] using hz (-s)
  rw [heq]
  have hc := (hJ 0).scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) neg_zero.symm
  have hs := (hasDerivAt_const 0 (z : H)).sub (hc.const_smul Complex.I)
  refine (hs.congr_deriv (by simp [hzero, w])).congr_of_eventuallyEq ?_
  exact Eventually.of_forall (fun _ => rfl)

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
theorem double_adjoint_submodule (g : Submodule ℂ (H × H)) :
    g.adjoint.adjoint = g.topologicalClosure := by
  let L : WithLp 2 (H × H) ≃L[ℂ] H × H := WithLp.prodContinuousLinearEquiv 2 ℂ _ _
  let K := g.map L.symm.toLinearMap
  have horth (a b : H) :
      (a, b) ∈ g.adjoint ↔ WithLp.toLp 2 (-b, a) ∈ K.orthogonal := by
    rw [Submodule.mem_adjoint_iff, Submodule.mem_orthogonal]
    constructor
    · intro h x hx
      obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Submodule.mem_map.mp hx
      change inner ℂ (WithLp.toLp 2 (c, d)) (WithLp.toLp 2 (-b, a)) = 0
      simp only [WithLp.prod_inner_apply, inner_neg_right]
      linear_combination h c d hcd
    · intro h c d hcd
      have hx := h (WithLp.toLp 2 (c, d)) (Submodule.mem_map.mpr ⟨(c, d), hcd, rfl⟩)
      simp only [WithLp.prod_inner_apply, inner_neg_right] at hx
      linear_combination hx
  have hclosure (x : H × H) : L.symm x ∈ K.topologicalClosure ↔ x ∈ g.topologicalClosure := by
    change L.symm x ∈ closure (L.symm '' (g : Set (H × H))) ↔
      x ∈ closure (g : Set (H × H))
    rw [← L.symm.image_closure]
    exact L.symm.injective.mem_set_image
  ext ⟨x, y⟩
  rw [← hclosure, ← K.orthogonal_orthogonal_eq_closure, Submodule.mem_adjoint_iff,
    Submodule.mem_orthogonal]
  constructor
  · intro h z hz
    let a := z.ofLp.2
    let b := -z.ofLp.1
    have hrep : WithLp.toLp 2 (-b, a) = z := by
      dsimp [a, b]
      rw [neg_neg]
      change WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z
      rw [Prod.eta, WithLp.toLp_ofLp]
    have hab := (horth a b).mpr (hrep ▸ hz)
    have he := h a b hab
    rw [← hrep]
    change inner ℂ (WithLp.toLp 2 (-b, a)) (WithLp.toLp 2 (x, y)) = 0
    simp only [WithLp.prod_inner_apply, inner_neg_left]
    linear_combination -he
  · intro h a b hab
    have he := h (WithLp.toLp 2 (-b, a)) ((horth a b).mp hab)
    change inner ℂ (WithLp.toLp 2 (-b, a)) (WithLp.toLp 2 (x, y)) = 0 at he
    simp only [WithLp.prod_inner_apply, inner_neg_left] at he
    change inner ℂ b x - inner ℂ a y = 0
    linear_combination -he

include hzero hadd hd hA hcontinuous in
theorem closure_has_generator (S : Set H) (hS : Dense S)
    (hdom : ∀ v ∈ S, ∀ t, U t v ∈ A.domain) :
    A.IsClosable ∧ IsSelfAdjoint A.closure ∧
      ∀ v w, HasDerivAt (fun t => U t v) (Complex.I • w) 0 ↔
        ∃ h : v ∈ A.closure.domain, A.closure ⟨v, h⟩ = w := by
  let B := A†
  have hAB : A ≤ B := LinearPMap.le_of_le_graph (fun x hx => by
    obtain ⟨a, rfl⟩ := (A.mem_graph_iff').mp hx
    exact derivative_mem_adjoint U hzero A hd hA a (A a) (hA a))
  have hdB : Dense (B.domain : Set H) := hd.mono hAB.1
  have hBcl : B.IsClosed := A.adjoint_isClosed hd
  have hclos : A.IsClosable := hBcl.isClosable.leIsClosable hAB
  have hder (z : B.domain) : HasDerivAt (fun s => U s z) (Complex.I • B z) 0 :=
    adjoint_has_derivative U hzero hadd A hd hA hcontinuous S hS hdom z
  have hdouble : B† = A.closure := by
    apply LinearPMap.eq_of_eq_graph
    rw [B.adjoint_graph_eq_graph_adjoint hdB]
    change (A†.graph).adjoint = A.closure.graph
    rw [A.adjoint_graph_eq_graph_adjoint hd, double_adjoint_submodule,
      hclos.graph_closure_eq_closure_graph]
  have hBC : B ≤ A.closure := by
    rw [← hdouble]
    apply LinearPMap.le_of_le_graph
    intro x hx
    obtain ⟨b, rfl⟩ := (B.mem_graph_iff').mp hx
    exact derivative_mem_adjoint U hzero B hdB hder b (B b) (hder b)
  have hCB : A.closure ≤ B := by
    apply LinearPMap.le_of_le_graph
    rw [← hclos.graph_closure_eq_closure_graph]
    exact closure_minimal (LinearPMap.le_graph_of_le hAB) hBcl
  have heq : A.closure = B := le_antisymm hCB hBC
  refine ⟨hclos, LinearPMap.isSelfAdjoint_def.mpr ?_, fun v w => ?_⟩
  · rw [heq, hdouble, heq]
  · rw [heq]
    constructor
    · intro h
      have hm := derivative_mem_adjoint U hzero A hd hA v w h
      obtain ⟨z, hz, hw⟩ := (B.mem_graph_iff).mp hm
      change (z : H) = v at hz
      subst v
      exact ⟨z.property, hw⟩
    · rintro ⟨hz, rfl⟩
      exact hder ⟨v, hz⟩

end TransportGenerator


namespace TransportSymbol

open OMA.S_mo_295752
open MeasureTheory
open scoped SchwartzMap FourierTransform LineDeriv InnerProductSpace

abbrev V := E 3

noncomputable def velocity (p : V) : V :=
  WithLp.toLp 2 ![p 2 ^ 2 * p 0, -(p 2 ^ 2 * p 1), 0]

noncomputable def symbol (p : V × V) : ℂ :=
  (-2 * Real.pi * ⟪p.2, velocity p.1⟫_ℝ : ℝ)

theorem quantize_symbol (f : 𝓢(V, ℂ)) (p : V) :
    quantize symbol f p = Complex.I * (∂_{velocity p} f) p := by
  let v := velocity p
  let g := Complex.I • (∂_{v} f)
  have htemp : (fun ξ : V => ⟪ξ, v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hfr (ξ : V) : (𝓕 g) ξ = symbol (p, ξ) * (𝓕 f) ξ := by
    simp [g, SchwartzMap.fourier_lineDerivOp_eq, htemp, symbol, v, mul_assoc]
    ring_nf
    simp [← mul_assoc, mul_comm]
  have hinv : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have heval := congrArg (fun h : 𝓢(V, ℂ) => h p) hinv
  change quantize symbol f p = g p
  rw [← heval, SchwartzMap.fourierInv_coe]
  simp only [Real.fourierInv_eq, quantize, Circle.smul_def,
    Real.fourierChar_apply, real_inner_comm p, hfr]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul]
  push_cast
  ring

noncomputable def qcoord (i : Fin 3) : V →L[ℝ] ℝ := PiLp.proj 2 _ i

noncomputable def cx (p : V) : ℝ := p 2 ^ 2 * p 0

noncomputable def cy (p : V) : ℝ := -(p 2 ^ 2 * p 1)

theorem cx_temperate : cx.HasTemperateGrowth :=
  ((qcoord 2).hasTemperateGrowth.pow 2).mul (qcoord 0).hasTemperateGrowth

theorem cy_temperate : cy.HasTemperateGrowth :=
  (((qcoord 2).hasTemperateGrowth.pow 2).mul (qcoord 1).hasTemperateGrowth).neg

noncomputable def ex : V := EuclideanSpace.single 0 1
noncomputable def ey : V := EuclideanSpace.single 1 1

theorem velocity_eq (p : V) : velocity p = cx p • ex + cy p • ey := by
  ext i
  fin_cases i <;> simp [velocity, cx, cy, ex, ey]

noncomputable def schwartzAction : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  Complex.I • (SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ cx) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) ex +
    SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ cy) ∘L
      LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) ey)

theorem schwartzAction_apply (f : 𝓢(V, ℂ)) (p : V) :
    schwartzAction f p = quantize symbol f p := by
  rw [quantize_symbol, velocity_eq]
  have hx : (Complex.ofReal ∘ cx).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp cx_temperate
  have hy : (Complex.ofReal ∘ cy).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp cy_temperate
  simp [schwartzAction, hx, hy, SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_add]

noncomputable def embedding : 𝓢(V, ℂ) →ₗ[ℂ] H 3 :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem embedding_apply (f : 𝓢(V, ℂ)) : embedding f = f.toLp 2 volume := rfl

theorem embedding_injective : Function.Injective embedding :=
  SchwartzMap.injective_toLp 2 volume

noncomputable def embeddingEquiv : 𝓢(V, ℂ) ≃ₗ[ℂ] embedding.range :=
  LinearEquiv.ofInjective embedding embedding_injective

noncomputable def transportOperator : H 3 →ₗ.[ℂ] H 3 :=
  ⟨embedding.range, embedding.comp (schwartzAction.toLinearMap.comp embeddingEquiv.symm.toLinearMap)⟩

theorem transportOperator_action : HasSchwartzAction transportOperator symbol := by
  constructor
  · intro v
    exact Iff.rfl
  · intro f hf
    refine ⟨schwartzAction f, schwartzAction_apply f, ?_⟩
    change embedding (schwartzAction (embeddingEquiv.symm ⟨embedding f, hf⟩)) =
      embedding (schwartzAction f)
    rw [show (⟨embedding f, hf⟩ : embedding.range) = embeddingEquiv f by rfl]
    rw [embeddingEquiv.symm_apply_apply]

end TransportSymbol


namespace TransportConnection

open MeasureTheory Set TransportAudit TransportSymbol
open scoped SchwartzMap ComplexInnerProductSpace LineDeriv

theorem smooth_flow (t : ℝ) (n : ℕ∞) : ContDiff ℝ n (flow t) := by
  change ContDiff ℝ n (fun p : E => coordinates.symm
    ![Real.exp (t * coord 2 p ^ 2) * coord 0 p,
      Real.exp (-t * coord 2 p ^ 2) * coord 1 p, coord 2 p])
  apply coordinates.symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

def compactSchwartzLp : Set H :=
  {v | ∃ f : 𝓢(E, ℂ), HasCompactSupport (f : E → ℂ) ∧ f.toLp 2 volume = v}

theorem compactSchwartz_dense : Dense compactSchwartzLp := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := MemLp.exist_eLpNorm_sub_le (p := 2)
    (by norm_num) (by norm_num) (Lp.memLp f) hε
  let gs := hg₁.toSchwartzMap hg₂
  use gs.toLp 2 volume
  refine ⟨⟨gs, hg₁, rfl⟩, ?_⟩
  have heq : (f : E → ℂ) - (gs.toLp 2 volume : E → ℂ) =ᵐ[volume] (f : E → ℂ) - g := by
    filter_upwards [gs.coeFn_toLp 2 volume]
    simp [gs]
  simp only [Metric.mem_closedBall', Lp.dist_def, eLpNorm_congr_ae heq]
  grw [hg₃, ENNReal.toReal_ofReal hε.le]
  simp

theorem compactSchwartz_invariant (v : H) (hv : v ∈ compactSchwartzLp) (t : ℝ) :
    transport t v ∈ compactSchwartzLp := by
  obtain ⟨f, hf, rfl⟩ := hv
  let g := fun p => f (flow (-t) p)
  have hgc := (f.smooth ⊤).comp (smooth_flow (-t) ⊤)
  have hK := hf.image (smooth_flow t ⊤).continuous
  have hsub : Function.support g ⊆ flow t '' tsupport f := by
    intro x hx
    refine ⟨flow (-t) x, subset_closure hx, ?_⟩
    rw [← flow_add, add_neg_cancel, flow_zero]
  have hg : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure
    (closure_minimal hsub hK.isClosed)
  let gs := hg.toSchwartzMap hgc
  refine ⟨gs, hg, ?_⟩
  apply Lp.ext
  exact (gs.coeFn_toLp 2 volume).trans (transport_ae_schwartz t f).symm

theorem negVelocity_eq (p : E) : negVelocity p = -velocity p := by
  ext i
  fin_cases i <;> simp [negVelocity, velocity]

theorem generator_on_domain (v : transportOperator.domain) :
    HasDerivAt (fun t : ℝ => transport t v) (Complex.I • transportOperator v) 0 := by
  let f := embeddingEquiv.symm v
  let g := Complex.I • schwartzAction f
  have hg (p : E) : fderiv ℝ f p (negVelocity p) = g p := by
    rw [negVelocity_eq, map_neg]
    change -(fderiv ℝ f p (velocity p)) = Complex.I * schwartzAction f p
    rw [schwartzAction_apply, quantize_symbol,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have h := transport_strong_deriv f g hg 0
  have hf : f.toLp 2 volume = v := by
    change embedding f = v
    exact congrArg Subtype.val (embeddingEquiv.apply_symm_apply v)
  have hg' : g.toLp 2 volume = Complex.I • transportOperator v := embedding.map_smul _ _
  simpa only [hf, transport_zero, hg'] using h

theorem operator_domain_dense : Dense (transportOperator.domain : Set H) :=
  SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := (volume : Measure E)) (p := 2) (by norm_num)

theorem operator_closure_data :
    transportOperator.IsClosable ∧ IsSelfAdjoint transportOperator.closure ∧
      OMA.S_mo_295752.GeneratedBy transport transportOperator.closure := by
  have hdom (v : H) (hv : v ∈ compactSchwartzLp) (t : ℝ) :
      transport t v ∈ transportOperator.domain := by
    obtain ⟨f, _, hf⟩ := compactSchwartz_invariant v hv t
    exact ⟨f, hf⟩
  obtain ⟨hc, hs, hg⟩ :=
    TransportGenerator.closure_has_generator transport transport_zero transport_add
      transportOperator operator_domain_dense generator_on_domain transport_continuous
      compactSchwartzLp compactSchwartz_dense hdom
  exact ⟨hc, hs, transport_zero, transport_add, transport_continuous, hg⟩

end TransportConnection


namespace TransportEstimates

open OMA.S_mo_295752 TransportSymbol
open scoped InnerProductSpace

def PolyBound (m : ℕ) (f : V → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p, ‖iteratedFDeriv ℝ n f p‖ ≤ C * (1 + ‖p‖) ^ m

theorem linear_deriv_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V →L[ℝ] F) (n : ℕ) (p : V) :
    iteratedFDeriv ℝ (n + 2) L p = 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, L.fderiv, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ (n + 1) V F).symm.toLinearEquiv.map_zero

theorem PolyBound.linear (L : V →L[ℝ] ℝ) : PolyBound 1 L := by
  refine ⟨L.contDiff, fun n => ⟨‖L‖, norm_nonneg _, fun p => ?_⟩⟩
  match n with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, pow_one]
    exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  | 1 =>
    rw [norm_iteratedFDeriv_one, L.fderiv, pow_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  | n + 2 =>
    rw [linear_deriv_zero, norm_zero]
    positivity

theorem PolyBound.mul {m n : ℕ} {f g : V → ℝ} (hf : PolyBound m f) (hg : PolyBound n g) :
    PolyBound (m + n) (fun p => f p * g p) := by
  choose C hnC hC using hf.2
  choose D hnD hD using hg.2
  refine ⟨hf.1.mul hg.1, fun j =>
    ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i * D (j - i), ?_, fun p => ?_⟩⟩
  · exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnC i)) (hnD (j - i)))
  · calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i f p‖ * ‖iteratedFDeriv ℝ (j - i) g p‖ :=
        norm_iteratedFDeriv_mul_le hf.1 hg.1 p (by exact le_top)
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C i * D (j - i) *
          (1 + ‖p‖) ^ (m + n) := by
        apply Finset.sum_le_sum
        intro i _
        rw [pow_add]
        calc
          _ ≤ (j.choose i : ℝ) * (C i * (1 + ‖p‖) ^ m) *
              (D (j - i) * (1 + ‖p‖) ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hC i p) (Nat.cast_nonneg _))
              (hD (j - i) p) (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hnC i) (by positivity)))
          _ = _ := by ring
      _ = _ := (Finset.sum_mul _ _ _).symm

theorem cx_bound : PolyBound 3 cx := by
  change PolyBound (1 + 1 + 1) (fun p =>
    qcoord 2 p ^ 2 * qcoord 0 p)
  simpa only [pow_two] using (((PolyBound.linear (qcoord 2)).mul
    (PolyBound.linear (qcoord 2))).mul (PolyBound.linear (qcoord 0)))

theorem cy_bound : PolyBound 3 cy := by
  have h : PolyBound 3 (fun p => p 2 ^ 2 * p 1) := by
    change PolyBound (1 + 1 + 1) (fun p => qcoord 2 p ^ 2 * qcoord 1 p)
    simpa only [pow_two] using
      (((PolyBound.linear (qcoord 2)).mul (PolyBound.linear (qcoord 2))).mul
        (PolyBound.linear (qcoord 1)))
  refine ⟨h.1.neg, fun j => ?_⟩
  obtain ⟨C, hC, hb⟩ := h.2 j
  refine ⟨C, hC, fun p => ?_⟩
  change ‖iteratedFDeriv ℝ j (-(fun p : V => p 2 ^ 2 * p 1)) p‖ ≤ _
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hb p

noncomputable def frequency (i : Fin 3) : V →L[ℝ] ℂ :=
  (-2 * Real.pi) • (Complex.ofRealCLM.comp (qcoord i))

theorem symbol_split (p : V × V) :
    symbol p = cx p.1 • frequency 0 p.2 + cy p.1 • frequency 1 p.2 := by
  rw [symbol, velocity_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp [frequency, qcoord, ex, ey, EuclideanSpace.inner_single_right]
  ring

theorem norm_le_bracket (p : V) : ‖p‖ ≤ bracket p := by
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith [sq_nonneg ‖p‖])

theorem one_le_bracket (p : V) : 1 ≤ bracket p := by
  exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg ‖p‖])

theorem frequency_bound (i : Fin 3) (k : ℕ) (ξ : V) :
    ‖iteratedFDeriv ℝ k (frequency i) ξ‖ ≤ ‖frequency i‖ * bracket ξ ^ (1 - (k : ℝ)) := by
  match k with
  | 0 =>
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Real.rpow_one]
    exact ((frequency i).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_left (norm_le_bracket ξ) (norm_nonneg _))
  | 1 => simp [norm_iteratedFDeriv_one, (frequency i).fderiv]
  | k + 2 =>
    rw [linear_deriv_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans
      (one_le_bracket ξ)) _)

theorem symbol_estimates : HasSymbolEstimates symbol := by
  refine ⟨?_, 3, 1, ?_⟩
  · rw [show symbol = fun p => cx p.1 • frequency 0 p.2 + cy p.1 • frequency 1 p.2
      from funext symbol_split]
    exact ((cx_bound.1.comp contDiff_fst).smul ((frequency 0).contDiff.comp contDiff_snd)).add
      ((cy_bound.1.comp contDiff_fst).smul ((frequency 1).contDiff.comp contDiff_snd))
  · intro j k
    obtain ⟨Cx, hCx, hx⟩ := cx_bound.2 j
    obtain ⟨Cy, hCy, hy⟩ := cy_bound.2 j
    let C : ℝ := Cx * ‖frequency 0‖ + Cy * ‖frequency 1‖
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨8 * C + 1, by linarith, fun p ξ => ?_⟩
    let M (i : Fin 3) := iteratedFDeriv ℝ k (frequency i) ξ
    have hinner (p : V) :
        iteratedFDeriv ℝ k (fun η => symbol (p, η)) ξ = cx p • M 0 + cy p • M 1 := by
      simp_rw [symbol_split]
      rw [fun_iteratedFDeriv_add_apply (by fun_prop) (by fun_prop),
        iteratedFDeriv_const_smul_apply' (frequency 0).contDiff.contDiffAt,
        iteratedFDeriv_const_smul_apply' (frequency 1).contDiff.contDiffAt]
    let W := bracket ξ ^ (1 - (k : ℝ))
    have hW : 0 ≤ W := Real.rpow_nonneg (le_trans zero_le_one (one_le_bracket ξ)) _
    have hterm (a : V → ℝ) (ha : ContDiff ℝ ⊤ a) (i : Fin 3) :
        ‖iteratedFDeriv ℝ j (fun q => a q • M i) p‖ ≤
          ‖M i‖ * ‖iteratedFDeriv ℝ j a p‖ := by
      let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (M i)
      have hL : ‖L‖ ≤ ‖M i‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        (fun r => by simp [L, norm_smul, mul_comm])
      exact (L.norm_iteratedFDeriv_comp_left ha.contDiffAt (by exact le_top)).trans
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hbound (a : V → ℝ) (ha : ContDiff ℝ ⊤ a) (i : Fin 3) (D : ℝ)
        (hD : 0 ≤ D) (haD : ‖iteratedFDeriv ℝ j a p‖ ≤ D * (1 + ‖p‖) ^ 3) :
        ‖iteratedFDeriv ℝ j (fun q => a q • M i) p‖ ≤
          (D * ‖frequency i‖) * (1 + ‖p‖) ^ 3 * W := by
      calc
        _ ≤ ‖M i‖ * ‖iteratedFDeriv ℝ j a p‖ := hterm a ha i
        _ ≤ (‖frequency i‖ * W) * (D * (1 + ‖p‖) ^ 3) :=
          mul_le_mul (frequency_bound i k ξ) haD (norm_nonneg _) (mul_nonneg (norm_nonneg _) hW)
        _ = _ := by ring
    have hx' : ContDiff ℝ j (fun q => cx q • M 0) := cx_bound.1.of_le le_top |>.smul contDiff_const
    have hy' : ContDiff ℝ j (fun q => cy q • M 1) := cy_bound.1.of_le le_top |>.smul contDiff_const
    have hbr : (1 + ‖p‖) ^ 3 ≤ 8 * bracket p ^ (3 : ℕ) := by
      have hbase : 1 + ‖p‖ ≤ 2 * bracket p := by linarith [norm_le_bracket p, one_le_bracket p]
      calc
        _ ≤ (2 * bracket p) ^ 3 := pow_le_pow_left₀ (by positivity) hbase _
        _ = _ := by ring
    simp_rw [hinner]
    rw [fun_iteratedFDeriv_add_apply hx'.contDiffAt hy'.contDiffAt]
    change _ ≤ (8 * C + 1) * bracket p ^ (3 : ℝ) * W
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (fun q => cx q • M 0) p‖ +
          ‖iteratedFDeriv ℝ j (fun q => cy q • M 1) p‖ := norm_add_le _ _
      _ ≤ (Cx * ‖frequency 0‖) * (1 + ‖p‖) ^ 3 * W +
          (Cy * ‖frequency 1‖) * (1 + ‖p‖) ^ 3 * W :=
        add_le_add (hbound cx cx_bound.1 0 Cx hCx (hx p)) (hbound cy cy_bound.1 1 Cy hCy (hy p))
      _ = C * (1 + ‖p‖) ^ 3 * W := by dsimp [C]; ring
      _ ≤ (8 * C + 1) * bracket p ^ (3 : ℕ) * W := by
        apply mul_le_mul_of_nonneg_right _ hW
        calc
          _ ≤ C * (8 * bracket p ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hbr hC
          _ = (8 * C) * bracket p ^ (3 : ℕ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_bracket p)) _)

end TransportEstimates


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295752.main) := by
  intro h
  obtain ⟨hc, hs, hg⟩ := TransportConnection.operator_closure_data
  exact TransportAudit.transport_gaussian_noSchwartz
    (h 3 TransportSymbol.symbol TransportSymbol.transportOperator
      TransportEstimates.symbol_estimates TransportSymbol.transportOperator_action
      hc hs TransportAudit.transport hg 2 TransportAudit.gaussianSchwartz)
