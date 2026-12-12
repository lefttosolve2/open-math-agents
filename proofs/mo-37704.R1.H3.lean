import OMAReductions.R_mo_37704_R1

-- Credit: @dywsy21
-- Step mo-37704.R1.H3
-- The chart chain rule also appears in the parent proof at
-- https://github.com/lefttosolve2/open-math-agents/blob/0564b0fbcc6a751df5456c60f9007dc6c2063112/proofs/mo-37704.lean#L88-L147
-- Here we keep the azimuthal factor separate and integrate in both coordinates.

open MeasureTheory Real Set OMA.S_mo_37704
open scoped ComplexConjugate Topology

namespace TransverseMomentum

/-- The azimuthal derivative has a factor of sin θ. Its remaining factor
is continuous even at the two poles. -/
structure Profile where
  val : ℝ × ℝ → ℂ
  mer : ℝ × ℝ → ℂ
  azi : ℝ × ℝ → ℂ
  cv : Continuous val
  cm : Continuous mer
  ca : Continuous azi
  seam : ∀ t, val (t, π) = val (t, -π)
  dt : ∀ t s, HasDerivAt (fun x => val (x, s)) (mer (t, s)) t
  ds : ∀ t s, HasDerivAt (fun y => val (t, y)) ((sin t : ℂ) * azi (t, s)) s

lemma extend {f : ℝ × ℝ → ℂ} (hf : SmoothOnSphere f) :
    ∃ F : Profile, EqOn f F.val sphereChart := by
  obtain ⟨F, hF, he⟩ := hf
  let X := fun p : ℝ × ℝ => sphereParam p.1 p.2
  have hX : Continuous X := by unfold X sphereParam; fun_prop
  let D := fun p => fderiv ℝ F (X p)
  have hD : Continuous D := (hF.continuous_fderiv (by simp)).comp hX
  refine ⟨⟨F ∘ X, fun p => D p (cos p.1 * cos p.2, cos p.1 * sin p.2, -sin p.1),
    fun p => D p (-sin p.2, cos p.2, 0), hF.continuous.comp hX,
    hD.clm_apply (by fun_prop), hD.clm_apply (by fun_prop), ?_, ?_, ?_⟩, fun p hp => he p hp⟩
  · intro t
    simp [X, sphereParam]
  · intro t s
    have ht : HasDerivAt (fun x => sphereParam x s)
        (cos t * cos s, cos t * sin s, -sin t) t :=
      ((hasDerivAt_sin t).mul_const (cos s)).prodMk
        (((hasDerivAt_sin t).mul_const (sin s)).prodMk (hasDerivAt_cos t))
    exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  · intro t s
    have hs : HasDerivAt (fun y => sphereParam t y)
        (sin t • (-sin s, cos s, (0 : ℝ))) s := by
      simpa only [sphereParam, Prod.smul_mk, smul_eq_mul, mul_zero] using
        ((hasDerivAt_cos s).const_mul (sin t)).prodMk
          (((hasDerivAt_sin s).const_mul (sin t)).prodMk (hasDerivAt_const s (cos t)))
    have h := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hs
    rw [map_smul, Complex.real_smul] at h
    exact h

lemma Profile.derivs {f : ℝ × ℝ → ℂ} (F : Profile) (hf : EqOn f F.val sphereChart)
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun x => f (x, p.2)) p.1 = F.mer p ∧
    ∀ a : ℝ, ((a / sin p.1 : ℝ) : ℂ) * deriv (fun y => f (p.1, y)) p.2 =
      (a : ℂ) * F.azi p := by
  have ht : (fun x => f (x, p.2)) =ᶠ[𝓝 p.1] fun x => F.val (x, p.2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x hx using hf ⟨hx, hp.2⟩
  have hs : (fun y => f (p.1, y)) =ᶠ[𝓝 p.2] fun y => F.val (p.1, y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with y hy using hf ⟨hp.1, hy⟩
  refine ⟨ht.deriv_eq.trans (F.dt p.1 p.2).deriv, fun a => ?_⟩
  have hn := (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  rw [hs.deriv_eq, (F.ds p.1 p.2).deriv, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)]

/-- The two choices of (u,v) are (cos, -sin) and (sin, cos). -/
noncomputable def Profile.act (F : Profile) (c : ℂ) (u v : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  c * (((cos p.1 * u p.2 : ℝ) : ℂ) * F.mer p + (v p.2 : ℂ) * F.azi p -
       ((sin p.1 * u p.2 : ℝ) : ℂ) * F.val p)

lemma Profile.continuous_act (F : Profile) (c : ℂ) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (F.act c u v) := by
  have hf := F.cv
  have hm := F.cm
  have ha := F.ca
  unfold act
  fun_prop

lemma coefficients (ħ r : ℝ) (P : (ℝ × ℝ → ℂ) → ℝ × ℝ → ℂ)
    (hP : P = pX ħ r ∨ P = pY ħ r) :
    ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ (∀ s, HasDerivAt v (-u s) s) ∧
      v π = v (-π) ∧ ∀ (f : ℝ × ℝ → ℂ) (F : Profile), EqOn f F.val sphereChart →
        EqOn (P f) (F.act (-(Complex.I * ħ / r)) u v) sphereChart := by
  rcases hP with rfl | rfl
  · refine ⟨cos, fun s => -sin s, continuous_cos, continuous_sin.neg,
      fun s => (hasDerivAt_sin s).neg, by simp, ?_⟩
    intro f F hf p hp
    obtain ⟨ht, hs⟩ := F.derivs hf hp
    simp only [pX, ht, hs, hf hp, Profile.act, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  · refine ⟨sin, cos, continuous_sin, continuous_cos, hasDerivAt_cos, (cos_neg π).symm, ?_⟩
    intro f F hf p hp
    obtain ⟨ht, hs⟩ := F.derivs hf hp
    rw [pY, ht, hs, hf hp, Profile.act, neg_mul]

lemma chart_measurable : MeasurableSet sphereChart :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma chart_integrable {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) : IntegrableOn f sphereChart := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

lemma chart_memLp {f F : ℝ × ℝ → ℂ} (he : EqOn f F sphereChart) (hF : Continuous F) :
    MemLp f 2 sphereMeasure := by
  have hle : sphereMeasure ≤ volume.restrict sphereChart := by
    refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
    exact Filter.Eventually.of_forall fun p => ENNReal.ofReal_le_one.mpr (sin_le_one p.1)
  apply MemLp.mono_measure hle
  rw [memLp_congr_ae (he.aeEq_restrict chart_measurable)]
  exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    (chart_integrable (hF.norm.pow 2))

lemma pairing {f F g G : ℝ × ℝ → ℂ} (hf : EqOn f F sphereChart) (hg : EqOn g G sphereChart) :
    (∫ p, conj (f p) * g p ∂sphereMeasure) =
      ∫ p in sphereChart, (sin p.1 : ℂ) * (conj (F p) * G p) := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (sin p.1)) :=
    ENNReal.measurable_ofReal.comp (continuous_sin.measurable.comp measurable_fst)
  rw [sphereMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun chart_measurable fun p hp => ?_
  rw [ENNReal.toReal_ofReal (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).le,
    Complex.real_smul, hf hp, hg hp]

/-- Integrate the two derivative terms along their respective coordinate lines. -/
lemma integral_of_endpoint_eq {a b : ℝ} (hab : a ≤ b) {w W : ℝ → ℂ}
    (hw : Continuous w) (hd : ∀ x, HasDerivAt W (w x) x) (he : W b = W a) :
    (∫ x in Ioo a b, w x) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hw.intervalIntegrable a b), he, sub_self]

lemma integral_divergence {A B : ℝ × ℝ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (ht : ∀ s, ∃ W : ℝ → ℂ, W π = W 0 ∧ ∀ t, HasDerivAt W (A (t, s)) t)
    (hs : ∀ t, ∃ W : ℝ → ℂ, W π = W (-π) ∧ ∀ s, HasDerivAt W (B (t, s)) s) :
    (∫ p in sphereChart, A p + B p) = 0 := by
  have h₁ (s : ℝ) : (∫ t in Ioo 0 π, A (t, s)) = 0 := by
    obtain ⟨W, he, hd⟩ := ht s
    exact integral_of_endpoint_eq pi_pos.le
      (hA.comp (continuous_id.prodMk continuous_const)) hd he
  have h₂ (t : ℝ) : (∫ s in Ioo (-π) π, B (t, s)) = 0 := by
    obtain ⟨W, he, hd⟩ := hs t
    exact integral_of_endpoint_eq (neg_le_self pi_pos.le)
      (hB.comp (continuous_const.prodMk continuous_id)) hd he
  have ia := chart_integrable hA
  have ib := chart_integrable hB
  rw [integral_add ia ib]
  simp only [sphereChart, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at ia ib ⊢
  rw [integral_prod_symm _ ia, integral_prod _ ib]
  simp only [h₁, h₂, integral_zero, add_zero]

/-- Derivatives of the meridian and azimuthal fluxes of conj f times g. -/
noncomputable def merTerm (F G : Profile) (u : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (((1 - 2 * sin p.1 ^ 2) * u p.2 : ℝ) : ℂ) * (conj (F.val p) * G.val p) +
  ((sin p.1 * cos p.1 * u p.2 : ℝ) : ℂ) *
    (conj (F.mer p) * G.val p + conj (F.val p) * G.mer p)

noncomputable def aziTerm (F G : Profile) (u v : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  ((-u p.2 : ℝ) : ℂ) * (conj (F.val p) * G.val p) + (v p.2 : ℂ) *
    (conj ((sin p.1 : ℂ) * F.azi p) * G.val p + conj (F.val p) * ((sin p.1 : ℂ) * G.azi p))

lemma flux_zero (F G : Profile) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ s, HasDerivAt v (-u s) s) (he : v π = v (-π)) :
    (∫ p in sphereChart, merTerm F G u p + aziTerm F G u v p) = 0 := by
  have hf := F.cv
  have hg := G.cv
  refine integral_divergence ?_ ?_ ?_ ?_
  · have hfm := F.cm
    have hgm := G.cm
    unfold merTerm
    fun_prop
  · have hfa := F.ca
    have hga := G.ca
    unfold aziTerm
    fun_prop
  · intro s
    refine ⟨fun t => ((sin t * cos t * u s : ℝ) : ℂ) * (conj (F.val (t, s)) * G.val (t, s)),
      by simp, fun t => ?_⟩
    have h : HasDerivAt (fun x => sin x * cos x * u s) ((1 - 2 * sin t ^ 2) * u s) t := by
      have htrig : 1 - 2 * sin t ^ 2 = cos t * cos t + sin t * -sin t := by
        linear_combination -(sin_sq_add_cos_sq t)
      rw [htrig]
      exact ((hasDerivAt_sin t).mul (hasDerivAt_cos t)).mul_const (u s)
    exact h.ofReal_comp.mul ((F.dt t s).star.mul (G.dt t s))
  · intro t
    refine ⟨fun s => (v s : ℂ) * (conj (F.val (t, s)) * G.val (t, s)), ?_, fun s => ?_⟩
    · simp only [he, F.seam, G.seam]
    · exact (hd s).ofReal_comp.mul ((F.ds t s).star.mul (G.ds t s))

lemma flux_identity (F G : Profile) (c : ℂ) (hc : conj c = -c) (u v : ℝ → ℝ) (p : ℝ × ℝ) :
    (sin p.1 : ℂ) * (conj (F.val p) * G.act c u v p) -
      (sin p.1 : ℂ) * (conj (F.act c u v p) * G.val p) =
    c * (merTerm F G u p + aziTerm F G u v p) := by
  simp only [Profile.act, merTerm, aziTerm, map_mul, map_sub, map_add, hc, Complex.conj_ofReal,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

lemma symmetry (F G : Profile) (c : ℂ) (hc : conj c = -c) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hd : ∀ s, HasDerivAt v (-u s) s)
    (he : v π = v (-π)) :
    (∫ p in sphereChart, (sin p.1 : ℂ) * (conj (F.val p) * G.act c u v p)) =
      ∫ p in sphereChart, (sin p.1 : ℂ) * (conj (F.act c u v p) * G.val p) := by
  have hw : Continuous (fun p : ℝ × ℝ => (sin p.1 : ℂ)) := by fun_prop
  have ha : IntegrableOn (fun p => (sin p.1 : ℂ) * (conj (F.val p) * G.act c u v p))
      sphereChart := chart_integrable
    (hw.mul ((Complex.continuous_conj.comp F.cv).mul (G.continuous_act c hu hv)))
  have hb : IntegrableOn (fun p => (sin p.1 : ℂ) * (conj (F.act c u v p) * G.val p))
      sphereChart := chart_integrable
    (hw.mul ((Complex.continuous_conj.comp (F.continuous_act c hu hv)).mul G.cv))
  apply sub_eq_zero.mp
  rw [← integral_sub ha hb]
  simp_rw [flux_identity F G c hc u v]
  rw [integral_const_mul, flux_zero F G hu hv hd he, mul_zero]

end TransverseMomentum

open TransverseMomentum

theorem OMA.solution : OMA.R_mo_37704_R1.H3 := by
  intro ħ r _ _ P hP f g hf hg
  obtain ⟨u, v, hu, hv, hd, he, hact⟩ := coefficients ħ r P hP
  obtain ⟨F, hF⟩ := TransverseMomentum.extend hf
  obtain ⟨G, hG⟩ := TransverseMomentum.extend hg
  refine ⟨chart_memLp (hact f F hF) (F.continuous_act _ hu hv), ?_⟩
  rw [pairing hF (hact g G hG), pairing (hact f F hF) hG]
  refine TransverseMomentum.symmetry F G _ ?_ hu hv hd he
  simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_div]
