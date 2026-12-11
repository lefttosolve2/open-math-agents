import OMAStatements.S_mo_475824

open OMA.S_mo_475824

namespace OMA.P_mo_475824

open scoped Manifold ContDiff ComplexConjugate InnerProductSpace Topology Matrix
open MeasureTheory Set Filter Function IsManifold

universe u

section HaarCompact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

noncomputable def normHaar : Measure G :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

lemma normHaar_univ : (normHaar (G := G)) Set.univ = 1 :=
  Measure.haarMeasure_self

instance : IsProbabilityMeasure (normHaar (G := G)) :=
  ⟨normHaar_univ⟩

instance : Measure.IsHaarMeasure (normHaar (G := G)) :=
  Measure.isHaarMeasure_haarMeasure _

instance : (normHaar (G := G)).Regular :=
  Measure.regular_haarMeasure

instance : Measure.IsMulRightInvariant (normHaar (G := G)) := by
  constructor
  intro g
  set μ : Measure G := normHaar
  have hcont : Continuous (fun x : G => x * g) := continuous_mul_const g
  have hleft : Measure.IsMulLeftInvariant (μ.map (fun x => x * g)) := by
    constructor
    intro a
    rw [Measure.map_map (continuous_const_mul a).measurable hcont.measurable]
    have hcomp : (fun x : G => a * x) ∘ (fun x : G => x * g) =
        (fun x : G => x * g) ∘ (fun x : G => a * x) := by
      ext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hcont.measurable (continuous_const_mul a).measurable,
      map_mul_left_eq_self]
  have hreg : (μ.map (fun x => x * g)).Regular :=
    Measure.Regular.map (Homeomorph.mulRight g)
  have hhaar : Measure.IsHaarMeasure (μ.map (fun x => x * g)) := by
    haveI : Measure.IsMulLeftInvariant (μ.map (fun x => x * g)) := hleft
    haveI : IsFiniteMeasure (μ.map (fun x => x * g)) :=
      Measure.isFiniteMeasure_map μ (fun x => x * g)
    haveI : Measure.IsOpenPosMeasure (μ.map (fun x => x * g)) := by
      constructor
      intro U hU hne
      rw [Measure.map_apply hcont.measurable hU.measurableSet]
      exact (hU.preimage hcont).measure_ne_zero μ
        (by rcases hne with ⟨y, hy⟩; exact ⟨y * g⁻¹, by simpa⟩)
    exact {}
  have hsmul : μ.map (fun x => x * g) =
      (Measure.haarScalarFactor (μ.map (fun x => x * g)) μ : ENNReal) • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular _ _
  have huniv : (μ.map (fun x => x * g)) Set.univ = 1 := by
    rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, normHaar_univ]
  have hc : (Measure.haarScalarFactor (μ.map (fun x => x * g)) μ : ENNReal) = 1 := by
    have := congr_arg (fun m : Measure G => m Set.univ) hsmul
    simpa [huniv, normHaar_univ] using this.symm
  rw [hsmul, hc, one_smul]

end HaarCompact

section WeightOne

lemma circle_eq_exp_arg (z : Circle) : z = Circle.exp (Complex.arg (z : ℂ)) := by
  apply Subtype.ext
  have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h.symm

noncomputable def weightOneFunc
    {G : Type u} [Group G] [TopologicalSpace G]
    (i : Circle →* G) (φ : G → ℝ) (g : G) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi),
    ((Circle.exp (-t) : Circle) : ℂ) * (φ (i (Circle.exp t) * g) : ℂ)

lemma continuous_weightOneFunc
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (i : Circle →* G) (hi : Continuous i) (φ : G → ℝ) (hφ : Continuous φ) :
    Continuous (weightOneFunc i φ) := by
  have hF : Continuous (fun p : G × ℝ =>
      ((Circle.exp (-p.2) : Circle) : ℂ) * (φ (i (Circle.exp p.2) * p.1) : ℂ)) := by
    refine Continuous.mul ?_ ?_
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_neg.comp continuous_snd))
    · exact Complex.continuous_ofReal.comp
        (hφ.comp ((hi.comp (Circle.exp.continuous.comp continuous_snd)).mul continuous_fst))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * Real.pi)

lemma weightOneFunc_mul_left
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (i : Circle →* G) (hi : Continuous i) (φ : G → ℝ) (hφ : Continuous φ)
    (z : Circle) (g : G) :
    weightOneFunc i φ (i z * g) = (z : ℂ) * weightOneFunc i φ g := by
  rw [circle_eq_exp_arg z]
  set s : ℝ := Complex.arg (z : ℂ)
  unfold weightOneFunc
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun u =>
    ((Circle.exp (-u) : Circle) : ℂ) * (φ (i (Circle.exp u) * g) : ℂ)
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro u
    simp only [F]
    have h1 : Circle.exp (-(u + 2 * Real.pi)) = Circle.exp (-u) := by
      simp [neg_add, Circle.exp_add, Circle.exp_neg, Circle.exp_two_pi]
    have h2 : Circle.exp (u + 2 * Real.pi) = Circle.exp u := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [h1, h2]
  have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), F (t + s) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), F t := by
    rw [intervalIntegral.integral_comp_add_right F s, zero_add]
    have := hper.intervalIntegral_add_eq s 0
    simpa [add_comm] using this
  calc ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Circle.exp (-t) : Circle) : ℂ) * (φ (i (Circle.exp t) * (i (Circle.exp s) * g)) : ℂ)
      = ∫ t in (0 : ℝ)..(2 * Real.pi), ((Circle.exp s : Circle) : ℂ) * F (t + s) := by
        congr 1
        ext t
        simp only [F]
        rw [← mul_assoc, ← map_mul, ← Circle.exp_add, ← mul_assoc]
        congr 1
        rw [← Circle.coe_mul, ← Circle.exp_add]
        congr 2
        ring
    _ = ((Circle.exp s : Circle) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), F (t + s) :=
        intervalIntegral.integral_const_mul _ _
    _ = ((Circle.exp s : Circle) : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), F t := by
        rw [hshift]
    _ = ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Circle.exp s : Circle) : ℂ) *
          (((Circle.exp (-t) : Circle) : ℂ) * (φ (i (Circle.exp t) * g) : ℂ)) :=
        (intervalIntegral.integral_const_mul _ _).symm

lemma exists_continuous_weightOne
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G]
    (i : Circle →* G) (hi : Continuous i) (hi_inj : Function.Injective i) :
    ∃ f₀ : C(G, ℂ), (∀ z g, f₀ (i z * g) = (z : ℂ) * f₀ g) ∧ f₀ 1 ≠ 0 := by
  have hemb : Topology.IsClosedEmbedding i := hi.isClosedEmbedding hi_inj
  let U₀ : Set Circle := {z : Circle | (1 / 2 : ℝ) < (z : ℂ).re}
  have hU₀_open : IsOpen U₀ :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have h1U₀ : (1 : Circle) ∈ U₀ := by
    show (1 / 2 : ℝ) < ((1 : Circle) : ℂ).re
    norm_num
  rcases hemb.isInducing.isOpen_iff.mp hU₀_open with ⟨U, hU_open, hU_pre⟩
  have h1U : (1 : G) ∈ U := by
    have : (1 : Circle) ∈ i ⁻¹' U := hU_pre.symm ▸ h1U₀
    simpa using this
  have hclosed1 : IsClosed ({(1 : G)} : Set G) := isClosed_singleton
  have hclosedU : IsClosed Uᶜ := hU_open.isClosed_compl
  have hdisj : Disjoint ({(1 : G)} : Set G) Uᶜ := by
    simp [Set.disjoint_singleton_left, h1U]
  obtain ⟨φ, hφ0, hφ1, hφrange⟩ :=
    exists_continuous_zero_one_of_isClosed hclosedU hclosed1 hdisj.symm
  let f₀ : C(G, ℂ) := ⟨weightOneFunc i φ, continuous_weightOneFunc i hi φ φ.continuous⟩
  refine ⟨f₀, fun z g => weightOneFunc_mul_left i hi φ φ.continuous z g, ?_⟩
  intro hzero
  have hre : (weightOneFunc i φ 1).re = 0 := by
    change (f₀ 1).re = 0
    rw [hzero, Complex.zero_re]
  unfold weightOneFunc at hre
  have hint : IntervalIntegrable (fun t : ℝ =>
      ((Circle.exp (-t) : Circle) : ℂ) * (φ (i (Circle.exp t) * 1) : ℂ)) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.mul ?_ ?_
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_neg)
    · exact Complex.continuous_ofReal.comp
        (φ.continuous.comp ((hi.comp Circle.exp.continuous).mul continuous_const))
  have hre_eq : (∫ t in (0 : ℝ)..(2 * Real.pi),
      ((Circle.exp (-t) : Circle) : ℂ) * (φ (i (Circle.exp t) * 1) : ℂ)).re =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * φ (i (Circle.exp t)) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    congr 1
    ext t
    simp only [Complex.reCLM_apply, mul_one, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    change (Complex.exp ((-t : ℝ) * Complex.I)).re = Real.cos t
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre_eq] at hre
  have hpos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos t * φ (i (Circle.exp t)) := by
    have hcont : Continuous (fun t : ℝ => Real.cos t * φ (i (Circle.exp t))) :=
      Real.continuous_cos.mul (φ.continuous.comp (hi.comp Circle.exp.continuous))
    have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ Real.cos t * φ (i (Circle.exp t)) := by
      intro t _
      by_cases ht : i (Circle.exp t) ∈ U
      · have ht₀ : Circle.exp t ∈ U₀ := hU_pre ▸ ht
        have hcos : (1 / 2 : ℝ) < Real.cos t := by
          simpa [U₀, Complex.exp_ofReal_mul_I_re] using ht₀
        have hφnn : 0 ≤ φ (i (Circle.exp t)) := (hφrange (i (Circle.exp t))).1
        exact mul_nonneg (by linarith) hφnn
      · have hφz : φ (i (Circle.exp t)) = 0 := hφ0 ht
        simp [hφz]
    have h0pos : 0 < Real.cos 0 * φ (i (Circle.exp 0)) := by
      have hφ1' : φ 1 = 1 := hφ1 (Set.mem_singleton 1)
      simp [hφ1']
    exact intervalIntegral.integral_pos (by positivity) hcont.continuousOn
      (fun t ht => hnonneg t (Set.Ioc_subset_Icc_self ht))
      ⟨0, ⟨le_rfl, by positivity⟩, h0pos⟩
  linarith

end WeightOne

section SmoothBumpKernel

lemma exists_smooth_symm_kernel
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    (V : Set G) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ k : G → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ g, 0 ≤ k g) ∧
      (∀ g, k g⁻¹ = k g) ∧
      0 < k 1 ∧
      ∀ g, k g ≠ 0 → g ∈ V := by
  have : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (I := 𝓡 n) (n := ∞) (G := G)).continuous
      continuous_inv := (contMDiff_inv (I := 𝓡 n) (n := ∞) (G := G)).continuous }
  let Vsym : Set G := V ∩ (Inv.inv ⁻¹' V)
  have hVsym : Vsym ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hV
      (by simpa using continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hV))
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
  have h1src : (1 : G) ∈ e.source := mem_chart_source _ 1
  have h1tgt : e 1 ∈ e.target := e.map_source h1src
  have hW : e.target ∩ e.symm ⁻¹' Vsym ∈ 𝓝 (e 1) := by
    refine Filter.inter_mem (e.open_target.mem_nhds h1tgt) ?_
    have hcont : ContinuousAt e.symm (e 1) := e.continuousAt_symm h1tgt
    exact hcont.preimage_mem_nhds (by simpa [e.left_inv h1src] using hVsym)
  obtain ⟨R, hRpos, hball⟩ := Metric.mem_nhds_iff.mp hW
  let b : ContDiffBump (e 1) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let : DecidablePred (· ∈ e.source) := Classical.decPred _
  let k₀ : G → ℝ := fun g => if g ∈ e.source then b (e g) else 0
  have hcb_sub : Metric.closedBall (e 1) (R / 2) ⊆ e.target := by
    intro y hy
    exact (hball (Metric.closedBall_subset_ball (by linarith) hy)).1
  have hk₀_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k₀ := by
    intro x
    by_cases hx : x ∈ e.source
    · have hloc : k₀ =ᶠ[𝓝 x] fun g => b (e g) := by
        filter_upwards [e.open_source.mem_nhds hx] with g hg
        simp [k₀, hg]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
      have hb : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ b (e x) :=
        b.contDiff.contDiffAt.contMDiffAt
      have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e x :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hx
      exact hb.comp x he
    · have hclosed : IsClosed (e.symm '' Metric.closedBall (e 1) (R / 2)) :=
        ((isCompact_closedBall (e 1) (R / 2)).image_of_continuousOn
          (e.continuousOn_symm.mono hcb_sub)).isClosed
      have hxnot : x ∉ e.symm '' Metric.closedBall (e 1) (R / 2) := by
        rintro ⟨y, hy, rfl⟩
        exact hx (e.map_target (hcb_sub hy))
      have hloc : k₀ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hxnot] with g hg
        by_cases hgsrc : g ∈ e.source
        · simp only [k₀, hgsrc, ↓reduceIte]
          by_contra hne
          have hmem : e g ∈ Metric.ball (e 1) (R / 2) := by
            have := b.support_eq ▸ Function.mem_support.mpr hne
            exact this
          exact hg ⟨e g, Metric.ball_subset_closedBall hmem, e.left_inv hgsrc⟩
        · simp [k₀, hgsrc]
      exact contMDiffAt_const.congr_of_eventuallyEq hloc
  have hk₀_nonneg : ∀ g, 0 ≤ k₀ g := by
    intro g
    by_cases hg : g ∈ e.source
    · simp only [k₀, hg, ↓reduceIte]; exact b.nonneg
    · simp [k₀, hg]
  have hk₀_supp : ∀ g, k₀ g ≠ 0 → g ∈ Vsym := by
    intro g hg
    by_cases hgsrc : g ∈ e.source
    · simp only [k₀, hgsrc, ↓reduceIte] at hg
      have hmem : e g ∈ Metric.ball (e 1) (R / 2) := b.support_eq ▸ Function.mem_support.mpr hg
      have hmemR : e g ∈ Metric.ball (e 1) R := Metric.ball_subset_ball (by linarith) hmem
      have hgv : e.symm (e g) ∈ Vsym := (hball hmemR).2
      rwa [e.left_inv hgsrc] at hgv
    · simp [k₀, hgsrc] at hg
  let k : G → ℝ := fun g => k₀ g + k₀ g⁻¹
  refine ⟨k, hk₀_smooth.add (hk₀_smooth.comp (contMDiff_inv (I := 𝓡 n) (n := ∞))), ?_, ?_, ?_, ?_⟩
  · intro g; exact add_nonneg (hk₀_nonneg g) (hk₀_nonneg g⁻¹)
  · intro g; simp [k, add_comm]
  · simp only [k, inv_one, k₀, h1src, ↓reduceIte]
    have hb1 : b (e 1) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    linarith
  · intro g hg
    by_cases h1 : k₀ g ≠ 0
    · exact (hk₀_supp g h1).1
    · push_neg at h1
      have h2 : k₀ g⁻¹ ≠ 0 := by intro h; exact hg (by simp [k, h1, h])
      have hv : g⁻¹ ∈ Vsym := hk₀_supp g⁻¹ h2
      simpa using hv.2

end SmoothBumpKernel

section ParametricSmooth

lemma contDiffAt_integral_of_smooth
    {n : ℕ} {α : Type*} [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (r : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      (F : EuclideanSpace ℝ (Fin n) → α → W) {x₀ : EuclideanSpace ℝ (Fin n)}
      {U : Set (EuclideanSpace ℝ (Fin n))},
      IsOpen U → x₀ ∈ U →
      (∀ y, ContDiffOn ℝ r (fun x => F x y) U) →
      (∀ j ≤ r, ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × α =>
        iteratedFDeriv ℝ j (fun x => F x p.2) p.1) (U ×ˢ Set.univ)) →
      ContDiffAt ℝ r (fun x => ∫ y, F x y ∂μ) x₀ := by
  induction r with
  | zero =>
    intro W _ _ _ F x₀ U hU hx₀ _ hcont
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨δ, hδpos, hcb⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hcb' : Metric.closedBall x₀ (δ / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hcb
    have hFcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × α => F p.1 p.2)
        (U ×ˢ Set.univ) := by
      have h0 := hcont 0 le_rfl
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × α => F p.1 p.2) =
          (fun p => (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) W)
            (iteratedFDeriv ℝ 0 (fun x => F x p.2) p.1)) := by
        ext p; simp
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) W).continuous.comp_continuousOn h0
    have hcontOn : ContinuousOn (fun x => ∫ y, F x y ∂μ) U := by
      intro x hx
      obtain ⟨δx, hδxpos, hcbx⟩ := Metric.isOpen_iff.mp hU x hx
      have hcbx' : Metric.closedBall x (δx / 2) ⊆ U :=
        (Metric.closedBall_subset_ball (by linarith)).trans hcbx
      have hcompx : IsCompact (Metric.closedBall x (δx / 2) ×ˢ (Set.univ : Set α)) :=
        (isCompact_closedBall x (δx / 2)).prod isCompact_univ
      obtain ⟨Cx, hCx⟩ := hcompx.exists_bound_of_continuousOn
        (hFcont.mono (Set.prod_mono hcbx' Subset.rfl))
      have hcontAt : ContinuousAt (fun z => ∫ y, F z y ∂μ) x := by
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => Cx) ?_ ?_
          (integrable_const Cx) ?_
        · filter_upwards [hU.mem_nhds hx] with z hz
          have hc : Continuous (fun y => F z y) :=
            continuousOn_univ.mp (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn
              (fun y _ => ⟨hz, trivial⟩))
          exact hc.aestronglyMeasurable
        · filter_upwards [Metric.closedBall_mem_nhds x (by linarith : 0 < δx / 2)] with z hz
          exact Filter.Eventually.of_forall fun y => hCx (z, y) ⟨hz, trivial⟩
        · exact Filter.Eventually.of_forall fun y =>
            (hFcont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).comp
              (continuousAt_id.prodMk continuousAt_const)
      exact hcontAt.continuousWithinAt
    exact ⟨U, hU.mem_nhds hx₀, hcontOn⟩
  | succ r ih =>
    intro W _ _ _ F x₀ U hU hx₀ hdiff hcont
    obtain ⟨δ, hδpos, hcb⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let ε := δ / 2
    have hεpos : 0 < ε := by positivity
    have hcb' : Metric.closedBall x₀ ε ⊆ U :=
      (Metric.closedBall_subset_ball (by dsimp only [ε]; linarith)).trans hcb
    let F' : EuclideanSpace ℝ (Fin n) → α → (EuclideanSpace ℝ (Fin n) →L[ℝ] W) :=
      fun x y => fderiv ℝ (fun z => F z y) x
    have hFcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × α => F p.1 p.2)
        (U ×ˢ Set.univ) := by
      have h0 := hcont 0 (Nat.zero_le _)
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × α => F p.1 p.2) =
          (fun p => (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) W)
            (iteratedFDeriv ℝ 0 (fun x => F x p.2) p.1)) := by
        ext p; simp
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) W).continuous.comp_continuousOn h0
    have hF'cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × α => F' p.1 p.2)
        (U ×ˢ Set.univ) := by
      have h1 := hcont 1 (Nat.succ_le_succ (Nat.zero_le _))
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × α => F' p.1 p.2) =
          (fun p => (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) W)
            (iteratedFDeriv ℝ 1 (fun x => F x p.2) p.1)) := by
        ext p v; simp [F']
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) W).continuous.comp_continuousOn h1
    have hcomp : IsCompact (Metric.closedBall x₀ ε ×ˢ (Set.univ : Set α)) :=
      (isCompact_closedBall x₀ ε).prod isCompact_univ
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (hF'cont.mono (Set.prod_mono hcb' Subset.rfl))
    have hderiv : ∀ x ∈ Metric.ball x₀ ε,
        HasFDerivAt (fun z => ∫ y, F z y ∂μ) (∫ y, F' x y ∂μ) x := by
      intro x hx
      have hxU : x ∈ U := hcb' (Metric.ball_subset_closedBall hx)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (Metric.isOpen_ball.mem_nhds hx) ?_ ?_ ?_ ?_ (integrable_const C) ?_
      · filter_upwards [hU.mem_nhds hxU] with z hz
        have hc : Continuous (fun y => F z y) :=
          continuousOn_univ.mp (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y _ => ⟨hz, trivial⟩))
        exact hc.aestronglyMeasurable
      · have hc : Continuous (fun y => F x y) :=
          continuousOn_univ.mp (hFcont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y _ => ⟨hxU, trivial⟩))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · have hc : Continuous (fun y => F' x y) :=
          continuousOn_univ.mp (hF'cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y _ => ⟨hxU, trivial⟩))
        exact hc.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y z hz =>
          hC (z, y) ⟨Metric.ball_subset_closedBall hz, trivial⟩
      · exact Filter.Eventually.of_forall fun y z hz => by
          have hzU : z ∈ U := hcb' (Metric.ball_subset_closedBall hz)
          have hd : ContDiffAt ℝ (r + 1 : ℕ) (fun w => F w y) z :=
            (hdiff y).contDiffAt (hU.mem_nhds hzU)
          exact (hd.differentiableAt (by simp)).hasFDerivAt
    have hF'diff : ∀ y, ContDiffOn ℝ r (fun x => F' x y) U := by
      intro y
      exact (hdiff y).fderiv_of_isOpen hU (by norm_cast)
    have hF'cont_iter : ∀ j ≤ r, ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × α => iteratedFDeriv ℝ j (fun x => F' x p.2) p.1)
        (U ×ˢ Set.univ) := by
      intro j hj
      have hj1 := hcont (j + 1) (Nat.succ_le_succ hj)
      have heq : (fun p : EuclideanSpace ℝ (Fin n) × α => iteratedFDeriv ℝ j (fun x => F' x p.2) p.1) =
          (fun p => (continuousMultilinearCurryRightEquiv' ℝ j (EuclideanSpace ℝ (Fin n)) W)
            (iteratedFDeriv ℝ (j + 1) (fun x => F x p.2) p.1)) := by
        ext p
        simp [F', iteratedFDeriv_succ_eq_comp_right]
      rw [heq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j (EuclideanSpace ℝ (Fin n)) W).continuous.comp_continuousOn hj1
    have hF'int_diff : ContDiffAt ℝ r (fun x => ∫ y, F' x y ∂μ) x₀ :=
      ih F' hU hx₀ hF'diff hF'cont_iter
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun x => ∫ y, F' x y ∂μ,
      ⟨Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hεpos, hderiv⟩,
      hF'int_diff⟩

end ParametricSmooth

section SpectralCharacter

set_option maxHeartbeats 800000 in
lemma exists_smooth_nontrivial_char
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    [CompactSpace G]
    (i : Circle →* G) (hi_smooth : ContMDiff (𝓡 1) (𝓡 n) ∞ i)
    (_hi_inj : Function.Injective i) (hi_cent : i.range ≤ Subgroup.center G) :
    ∃ (χ : G →* Circle) (d : ℕ),
      0 < d ∧ ContMDiff (𝓡 n) (𝓡 1) ∞ χ ∧ ∀ z : Circle, χ (i z) = z ^ d := by
  haveI : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := EuclideanSpace ℝ (Fin n)) G
  haveI : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (I := 𝓡 n) (n := ∞) (G := G)).continuous
      continuous_inv := (contMDiff_inv (I := 𝓡 n) (n := ∞) (G := G)).continuous }
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := normHaar
  have hμ_univ : μ Set.univ = 1 := normHaar_univ
  -- Step 1: continuous weight-1 function f₀
  obtain ⟨f₀, hf₀_wt, hf₀_ne⟩ := exists_continuous_weightOne i hi_smooth.continuous _hi_inj
  -- Step 2: smooth symmetric kernel k localized where f₀ is close to f₀ 1
  let V : Set G := {y : G | ‖f₀ y - f₀ 1‖ < ‖f₀ 1‖ / 2}
  have hV_open : IsOpen V :=
    isOpen_lt ((f₀.continuous.sub continuous_const).norm) continuous_const
  have h1V : (1 : G) ∈ V := by
    show ‖f₀ 1 - f₀ 1‖ < ‖f₀ 1‖ / 2
    simp [norm_pos_iff.mpr hf₀_ne]
  obtain ⟨k, hk_smooth, hk_nonneg, hk_symm, hk_pos, hk_supp⟩ :=
    exists_smooth_symm_kernel (n := n) V (hV_open.mem_nhds h1V)
  have hk_cont : Continuous k := hk_smooth.continuous
  -- Step 3: convolution operator T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ
  let L2 := Lp ℂ 2 μ
  have h2ge1 : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  -- T_C maps u ∈ L2 to C(G, ℂ)
  have hbound_k : ∃ M : ℝ, 0 ≤ M ∧ ∀ g : G, ‖(k g : ℂ)‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp hk_cont).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun g => (hM g trivial).trans (le_max_left _ _)⟩
  obtain ⟨M, hMnn, hMk⟩ := hbound_k
  have hu_int : ∀ u : L2, Integrable u μ := fun u =>
    (Lp.memLp u).integrable (by norm_num)
  have hku_int : ∀ (u : L2) (x : G), Integrable (fun y => (k (x * y⁻¹) : ℂ) * u y) μ := by
    intro u x
    refine (hu_int u).bdd_mul (c := M) ?_ ?_
    · exact (Complex.continuous_ofReal.comp
        (hk_cont.comp (continuous_const.mul continuous_inv))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => hMk (x * y⁻¹)
  have hTC_cont : ∀ u : L2, Continuous (fun x : G => ∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ) := by
    intro u
    rw [continuous_iff_continuousAt]
    intro x₀
    refine MeasureTheory.continuousAt_of_dominated (bound := fun y => M * ‖u y‖) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x => (hku_int u x).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMk _) (norm_nonneg _)
    · exact (hu_int u).norm.const_mul M
    · exact Filter.Eventually.of_forall fun y =>
        ((Complex.continuous_ofReal.comp
          (hk_cont.comp (continuous_id.mul continuous_const))).continuousAt).mul continuousAt_const
  let T_fun : L2 → C(G, ℂ) := fun u =>
    ⟨fun x => ∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ, hTC_cont u⟩
  have hL1_le_L2 : ∀ u : L2, ∫ y, ‖u y‖ ∂μ ≤ ‖u‖ := by
    intro u
    have h1 : (∫ y, ‖u y‖ ∂μ) = (∫⁻ y, ‖u y‖ₑ ∂μ).toReal :=
      integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable u)
    have hle : eLpNorm u 1 μ ≤ eLpNorm u 2 μ := by
      have := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
        (Lp.aestronglyMeasurable u)
      simpa [hμ_univ] using this
    rw [eLpNorm_one_eq_lintegral_enorm] at hle
    have hfin : eLpNorm u 2 μ ≠ ⊤ := (Lp.memLp u).eLpNorm_ne_top
    rw [h1, Lp.norm_def]
    exact ENNReal.toReal_mono hfin hle
  have hT_fun_norm : ∀ u : L2, ‖T_fun u‖ ≤ M * ‖u‖ := by
    intro u
    rw [ContinuousMap.norm_le _ (mul_nonneg hMnn (norm_nonneg u))]
    intro x
    calc ‖∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ‖
        ≤ ∫ y, ‖(k (x * y⁻¹) : ℂ) * u y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * ‖u y‖ ∂μ := by
          refine integral_mono_of_nonneg ?_ ((hu_int u).norm.const_mul M) ?_
          · exact Filter.Eventually.of_forall fun y => norm_nonneg _
          · exact Filter.Eventually.of_forall fun y => by
              dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMk _) (norm_nonneg _)
      _ = M * ∫ y, ‖u y‖ ∂μ := integral_const_mul _ _
      _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_left (hL1_le_L2 u) hMnn
  let T_C : L2 →L[ℂ] C(G, ℂ) :=
    LinearMap.mkContinuous
      { toFun := T_fun
        map_add' := fun u v => by
          ext x
          change ∫ y, (k (x * y⁻¹) : ℂ) * (u + v) y ∂μ =
            (∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ) + ∫ y, (k (x * y⁻¹) : ℂ) * v y ∂μ
          rw [← integral_add (hku_int u x) (hku_int v x)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply, mul_add]
        map_smul' := fun c u => by
          ext x
          change ∫ y, (k (x * y⁻¹) : ℂ) * (c • u) y ∂μ =
            c * ∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
      M hT_fun_norm
  let ι : C(G, ℂ) →L[ℂ] L2 := ContinuousMap.toLp (𝕜 := ℂ) (p := 2) μ
  let T : L2 →L[ℂ] L2 := ι.comp T_C
  -- Compactness of T_C via Arzela-Ascoli
  have hTC_compact : IsCompactOperator T_C := by
    refine ⟨closure (T_C '' Metric.closedBall 0 1), ?_,
      Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 zero_lt_one)
        (fun u hu => subset_closure ⟨u, hu, rfl⟩)⟩
    let eBC : C(G, ℂ) ≃ₜ BoundedContinuousFunction G ℂ :=
      { toFun := BoundedContinuousFunction.mkOfCompact
        invFun := BoundedContinuousFunction.toContinuousMap
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun _ hg => hg⟩
        continuous_invFun := Metric.continuous_iff.mpr fun _ ε hε => ⟨ε, hε, fun _ hg => hg⟩ }
    suffices IsCompact (closure (eBC '' (T_C '' Metric.closedBall 0 1))) by
      have h1 : eBC.symm '' closure (eBC '' (T_C '' Metric.closedBall 0 1)) =
          closure (T_C '' Metric.closedBall 0 1) := by
        rw [eBC.symm.image_closure, ← Set.image_comp]
        simp
      rw [← h1]
      exact this.image eBC.symm.continuous
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) M)
      (isCompact_closedBall 0 M) _ ?_ ?_
    · intro f x hf
      rcases hf with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hu1 : ‖u‖ ≤ 1 := by simpa using hu
      calc ‖T_C u x‖ ≤ ‖T_C u‖ := ContinuousMap.norm_coe_le_norm _ _
        _ ≤ M * ‖u‖ := hT_fun_norm u
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hu1 hMnn
        _ = M := mul_one M
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hK_unif : Continuous (fun p : G × G => (k (p.1 * p.2⁻¹) : ℂ)) :=
        Complex.continuous_ofReal.comp (hk_cont.comp (continuous_fst.mul continuous_inv.snd))
      have htube : ∀ y : G, ∃ W ∈ 𝓝 x₀, ∃ V_y ∈ 𝓝 y,
          ∀ x ∈ W, ∀ z ∈ V_y, ‖(k (x * z⁻¹) : ℂ) - (k (x₀ * z⁻¹) : ℂ)‖ < ε / 2 := by
        intro y
        have hnhds : {p : G × G | dist (k (p.1 * p.2⁻¹) : ℂ) (k (x₀ * y⁻¹) : ℂ) < ε / 4} ∈
            𝓝 (x₀, y) :=
          hK_unif.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        rcases hnhds with ⟨W, hW, Vy, hVy, hsub⟩
        refine ⟨W, hW, Vy, hVy, fun x hx z hz => ?_⟩
        have h1 : dist (k (x * z⁻¹) : ℂ) (k (x₀ * y⁻¹) : ℂ) < ε / 4 :=
          hsub (show (x, z) ∈ W ×ˢ Vy from ⟨hx, hz⟩)
        have h2 : dist (k (x₀ * z⁻¹) : ℂ) (k (x₀ * y⁻¹) : ℂ) < ε / 4 :=
          hsub (show (x₀, z) ∈ W ×ˢ Vy from ⟨mem_of_mem_nhds hW, hz⟩)
        rw [← dist_eq_norm]
        calc dist (k (x * z⁻¹) : ℂ) (k (x₀ * z⁻¹) : ℂ)
            ≤ dist (k (x * z⁻¹) : ℂ) (k (x₀ * y⁻¹) : ℂ) +
              dist (k (x₀ * y⁻¹) : ℂ) (k (x₀ * z⁻¹) : ℂ) := dist_triangle _ _ _
          _ < ε / 4 + ε / 4 := by rw [dist_comm (k (x₀ * y⁻¹) : ℂ)]; linarith
          _ = ε / 2 := by ring
      choose W hW Vy hVy hbound using htube
      obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover Vy (fun y _ => hVy y)
      refine Filter.mem_of_superset ((Filter.biInter_finset_mem s).mpr (fun y _ => hW y)) ?_
      intro x hx f
      rcases f.2 with ⟨_, ⟨u, hu, rfl⟩, hfeq⟩
      have hu1 : ‖u‖ ≤ 1 := by simpa using hu
      have hdiff_le : ∀ y : G, ‖(k (x * y⁻¹) : ℂ) - (k (x₀ * y⁻¹) : ℂ)‖ ≤ ε / 2 := by
        intro y
        obtain ⟨y₀, hy₀s, hyV⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
        have hxW : x ∈ W y₀ := Set.mem_iInter₂.mp hx y₀ hy₀s
        exact le_of_lt (hbound y₀ x hxW y hyV)
      rw [← hfeq, dist_comm]
      change dist (T_fun u x) (T_fun u x₀) < ε
      rw [dist_eq_norm]
      change ‖(∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ) - (∫ y, (k (x₀ * y⁻¹) : ℂ) * u y ∂μ)‖ < ε
      rw [← integral_sub (hku_int u x) (hku_int u x₀)]
      calc ‖∫ y, ((k (x * y⁻¹) : ℂ) * u y - (k (x₀ * y⁻¹) : ℂ) * u y) ∂μ‖
          ≤ ∫ y, ‖(k (x * y⁻¹) : ℂ) * u y - (k (x₀ * y⁻¹) : ℂ) * u y‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (ε / 2) * ‖u y‖ ∂μ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((hu_int u).norm.const_mul (ε / 2)) (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [← sub_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right (hdiff_le y) (norm_nonneg _)
        _ = (ε / 2) * ∫ y, ‖u y‖ ∂μ := integral_const_mul _ _
        _ ≤ (ε / 2) * ‖u‖ := mul_le_mul_of_nonneg_left (hL1_le_L2 u) (by positivity)
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ < ε := by linarith
  have hT_compact : IsCompactOperator T :=
    hTC_compact.continuous_comp ι.continuous
  -- Symmetry of T
  have hT_symm : T.toLinearMap.IsSymmetric := by
    intro u v
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hTu : (T u : G → ℂ) =ᵐ[μ] fun x => ∫ y, (k (x * y⁻¹) : ℂ) * u y ∂μ :=
      ContinuousMap.coeFn_toLp μ (T_C u)
    have hTv : (T v : G → ℂ) =ᵐ[μ] fun x => ∫ y, (k (x * y⁻¹) : ℂ) * v y ∂μ :=
      ContinuousMap.coeFn_toLp μ (T_C v)
    have hlhs : ∫ x, ⟪(T u) x, v x⟫_ℂ ∂μ =
        ∫ x, ∫ y, (k (x * y⁻¹) : ℂ) * (conj (u y) * v x) ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hTu] with x hx
      rw [hx, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
      congr 1; ext y
      simp only [map_mul, Complex.conj_ofReal]; ring
    have hrhs : ∫ x, ⟪u x, (T v) x⟫_ℂ ∂μ =
        ∫ x, ∫ y, (k (x * y⁻¹) : ℂ) * (conj (u x) * v y) ∂μ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hTv] with x hx
      rw [hx, RCLike.inner_apply, ← integral_mul_const]
      congr 1; ext y; ring
    change ∫ x, ⟪(T u) x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, (T v) x⟫_ℂ ∂μ
    rw [hlhs, hrhs]
    have hint_prod : Integrable (fun p : G × G => (k (p.1 * p.2⁻¹) : ℂ) * (conj (u p.2) * v p.1))
        (μ.prod μ) := by
      have huv : Integrable (fun p : G × G => conj (u p.2) * v p.1) (μ.prod μ) := by
        have h1 : Integrable (fun y => conj (u y)) μ :=
          Complex.conjCLE.toContinuousLinearMap.integrable_comp (hu_int u)
        have h2 : Integrable (fun x => v x) μ := hu_int v
        simpa [mul_comm] using h2.mul_prod h1
      refine huv.bdd_mul (c := M) ?_ (Filter.Eventually.of_forall fun p => hMk (p.1 * p.2⁻¹))
      exact (Complex.continuous_ofReal.comp
        (hk_cont.comp (continuous_fst.mul continuous_inv.snd))).aestronglyMeasurable
    rw [integral_integral_swap hint_prod]
    congr 1; ext x; congr 1; ext y
    have hks : k (y * x⁻¹) = k (x * y⁻¹) := by
      rw [← hk_symm (x * y⁻¹), mul_inv_rev, inv_inv]
    rw [hks]
  -- Right translation R g on L2
  have hmp_right : ∀ g : G, MeasurePreserving (fun x : G => x * g) μ μ := fun g =>
    measurePreserving_mul_right μ g
  let R : G → (L2 →L[ℂ] L2) := fun g =>
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : G => x * g) (hmp_right g)).toContinuousLinearMap
  have hR_coe : ∀ (g : G) (u : L2), (R g u : G → ℂ) =ᵐ[μ] fun x => u (x * g) := fun g u =>
    Lp.coeFn_compMeasurePreserving u (hmp_right g)
  have hR_comp : ∀ (g₁ g₂ : G) (u : L2), R g₁ (R g₂ u) = R (g₁ * g₂) u := by
    intro g₁ g₂ u
    apply Lp.ext
    have h1 := hR_coe g₁ (R g₂ u)
    have h2 := (hmp_right g₁).quasiMeasurePreserving.ae_eq_comp (hR_coe g₂ u)
    have h3 := hR_coe (g₁ * g₂) u
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3, mul_assoc]
  have hR_one : ∀ u : L2, R 1 u = u := by
    intro u
    apply Lp.ext
    filter_upwards [hR_coe 1 u] with x hx
    rw [hx, mul_one]
  have hTR_comm : ∀ (g : G) (u : L2), T (R g u) = R g (T u) := by
    intro g u
    apply Lp.ext
    have h1 : (T (R g u) : G → ℂ) =ᵐ[μ] fun x => ∫ y, (k (x * y⁻¹) : ℂ) * (R g u) y ∂μ :=
      ContinuousMap.coeFn_toLp μ (T_C (R g u))
    have h2 := hR_coe g (T u)
    have h3 := (hmp_right g).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (T_C u))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [Function.comp_apply] at hx3
    change (T u : G → ℂ) (x * g) = (T_C u) (x * g) at hx3
    rw [hx1, hx2, hx3]
    have heq : ∫ y, (k (x * y⁻¹) : ℂ) * (R g u) y ∂μ =
        ∫ y, (k (x * y⁻¹) : ℂ) * u (y * g) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hR_coe g u] with y hy
      rw [hy]
    rw [heq]
    have hsubst := MeasureTheory.integral_mul_right_eq_self (μ := μ)
      (fun w : G => (k (x * g * w⁻¹) : ℂ) * u w) g
    change _ = ∫ y, (k (x * g * y⁻¹) : ℂ) * u y ∂μ
    rw [← hsubst]
    congr 1; ext y
    simp [mul_inv_rev, mul_assoc]
  -- Closed subspace H₁ = {u ∈ L2 | ∀ z : Circle, R (i z) u = (z : ℂ) • u}
  let H₁ : Submodule ℂ L2 :=
    ⨅ z : Circle, LinearMap.ker (R (i z) - (z : ℂ) • ContinuousLinearMap.id ℂ L2).toLinearMap
  have hH₁_closed : IsClosed (H₁ : Set L2) := by
    have heq : (H₁ : Set L2) = ⋂ z : Circle,
        ((R (i z) - (z : ℂ) • ContinuousLinearMap.id ℂ L2) ⁻¹' {0}) := by
      ext u; simp [H₁, LinearMap.mem_ker]
    rw [heq]
    exact isClosed_iInter fun z =>
      isClosed_singleton.preimage (R (i z) - (z : ℂ) • ContinuousLinearMap.id ℂ L2).continuous
  haveI : CompleteSpace H₁ := hH₁_closed.completeSpace_coe
  have hT_H₁ : ∀ u ∈ H₁, T u ∈ H₁ := by
    intro u hu
    rw [Submodule.mem_iInf] at hu ⊢
    intro z
    have huz : R (i z) u = (z : ℂ) • u := sub_eq_zero.mp (hu z)
    change R (i z) (T u) - (z : ℂ) • T u = 0
    rw [sub_eq_zero, ← hTR_comm, huz, map_smul]
  let T₁ : H₁ →L[ℂ] H₁ := T.restrict hT_H₁
  have hT₁_compact : IsCompactOperator T₁ := hT_compact.restrict' hT_H₁
  have hT₁_symm : T₁.toLinearMap.IsSymmetric := hT_symm.restrict_invariant hT_H₁
  -- Show f₀ ∈ H₁ and T₁ f₀ ≠ 0
  let f₀_L2 : L2 := ι f₀
  have hf₀_mem : f₀_L2 ∈ H₁ := by
    rw [Submodule.mem_iInf]
    intro z
    change R (i z) f₀_L2 - (z : ℂ) • f₀_L2 = 0
    rw [sub_eq_zero]
    apply Lp.ext
    have h1 := hR_coe (i z) f₀_L2
    have h2 := (hmp_right (i z)).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f₀)
    have h3 := Lp.coeFn_smul (z : ℂ) f₀_L2
    have h4 := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f₀
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    simp only [Function.comp_apply] at hx2
    change (f₀_L2 : G → ℂ) (x * i z) = f₀ (x * i z) at hx2
    change (f₀_L2 : G → ℂ) x = f₀ x at hx4
    rw [hx1, hx2, hx3, Pi.smul_apply, hx4, smul_eq_mul]
    have hcomm : x * i z = i z * x :=
      (Subgroup.mem_center_iff.mp (hi_cent ⟨z, rfl⟩)) x
    rw [hcomm, hf₀_wt z x]
  have hT₁_ne_zero : T₁ ≠ 0 := by
    intro hzero
    have hTf₀ : T f₀_L2 = 0 := by
      have h0 : T₁ ⟨f₀_L2, hf₀_mem⟩ = 0 := by rw [hzero]; rfl
      exact congr_arg Subtype.val h0
    have hTC_zero : T_C f₀_L2 = 0 := by
      have hae : (T_C f₀_L2 : G → ℂ) =ᵐ[μ] (0 : G → ℂ) := by
        have h1 := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (T_C f₀_L2)
        have h2 : (T f₀_L2 : G → ℂ) =ᵐ[μ] (0 : G → ℂ) := by
          rw [hTf₀]; exact Lp.coeFn_zero ℂ 2 μ
        exact h1.symm.trans h2
      ext x
      exact Continuous.ae_eq_iff_eq μ (T_C f₀_L2).continuous continuous_const |>.mp hae |>
        fun h => congr_fun h x
    have hval1 : (T_C f₀_L2) 1 = 0 := by rw [hTC_zero]; rfl
    change ∫ y, (k (1 * y⁻¹) : ℂ) * f₀_L2 y ∂μ = 0 at hval1
    have hval1' : ∫ y, (k y : ℂ) * f₀ y ∂μ = 0 := by
      rw [← hval1]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ f₀] with y hy
      change (f₀_L2 : G → ℂ) y = f₀ y at hy
      rw [one_mul, hk_symm, hy]
    -- Show ∫ k > 0
    have hk_int_pos : 0 < ∫ y, k y ∂μ := by
      have hopen : IsOpen {y : G | 0 < k y} := isOpen_lt continuous_const hk_cont
      have hne : ({y : G | 0 < k y}).Nonempty := ⟨1, hk_pos⟩
      have hpos_meas : 0 < μ {y : G | 0 < k y} := hopen.measure_pos μ hne
      have hk_int : Integrable k μ :=
        hk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact MeasureTheory.integral_pos_iff_support_of_nonneg hk_nonneg hk_int |>.mpr (by
        have hsub : {y : G | 0 < k y} ⊆ Function.support k := fun y hy => ne_of_gt hy
        exact lt_of_lt_of_le hpos_meas (measure_mono hsub))
    -- Estimate ‖∫ k y * (f₀ y - f₀ 1)‖
    have hsub_eq : ∫ y, (k y : ℂ) * (f₀ y - f₀ 1) ∂μ = -((∫ y, k y ∂μ : ℝ) : ℂ) * f₀ 1 := by
      have h1 : Integrable (fun y => (k y : ℂ) * f₀ y) μ :=
        ((Complex.continuous_ofReal.comp hk_cont).mul f₀.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable (fun y => (k y : ℂ) * f₀ 1) μ :=
        ((Complex.continuous_ofReal.comp hk_cont).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hofR : ∫ y, (k y : ℂ) ∂μ = ((∫ y, k y ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm
          (hk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      simp_rw [mul_sub]
      rw [integral_sub h1 h2, hval1', zero_sub, integral_mul_const, hofR]
      ring
    have hnorm_lhs : ‖∫ y, (k y : ℂ) * (f₀ y - f₀ 1) ∂μ‖ = (∫ y, k y ∂μ) * ‖f₀ 1‖ := by
      rw [hsub_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hk_int_pos.le]
    have hnorm_le : ‖∫ y, (k y : ℂ) * (f₀ y - f₀ 1) ∂μ‖ ≤ (∫ y, k y ∂μ) * (‖f₀ 1‖ / 2) := by
      calc ‖∫ y, (k y : ℂ) * (f₀ y - f₀ 1) ∂μ‖
          ≤ ∫ y, ‖(k y : ℂ) * (f₀ y - f₀ 1)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, k y * (‖f₀ 1‖ / 2) ∂μ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((hk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)
              (Filter.Eventually.of_forall fun y => ?_)
            by_cases hky : k y = 0
            · simp [hky]
            · dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk_nonneg y)]
              exact mul_le_mul_of_nonneg_left (le_of_lt (hk_supp y hky)) (hk_nonneg y)
        _ = (∫ y, k y ∂μ) * (‖f₀ 1‖ / 2) := integral_mul_const _ _
    have hf₀_pos : 0 < ‖f₀ 1‖ := norm_pos_iff.mpr hf₀_ne
    nlinarith
  -- Step 4: Spectral theorem gives a nonzero eigenvalue lam and finite-dim eigenspace V
  have hex_eig : ∃ lam : ℂ, Module.End.HasEigenvalue T₁.toLinearMap lam ∧ lam ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hT₁_ne_zero ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero
      hT₁_compact hT₁_symm).mp hall)
  obtain ⟨lam, hlam_eig, hlam_ne⟩ := hex_eig
  let V : Submodule ℂ H₁ := Module.End.eigenspace T₁.toLinearMap lam
  haveI : FiniteDimensional ℂ V :=
    ContinuousLinearMap.finite_dimensional_eigenspace hT₁_compact lam hlam_ne
  have hV_ne_bot : V ≠ ⊥ := hlam_eig
  let d : ℕ := Module.finrank ℂ V
  have hd_pos : 0 < d := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hV_ne_bot)
  -- R g preserves H₁ and V
  have hR_H₁ : ∀ (g : G) (u : L2), u ∈ H₁ → R g u ∈ H₁ := by
    intro g u hu
    rw [Submodule.mem_iInf] at hu ⊢
    intro z
    have huz : R (i z) u = (z : ℂ) • u := sub_eq_zero.mp (hu z)
    change R (i z) (R g u) - (z : ℂ) • (R g u) = 0
    rw [sub_eq_zero, hR_comp]
    have hcomm : i z * g = g * i z := ((Subgroup.mem_center_iff.mp (hi_cent ⟨z, rfl⟩)) g).symm
    rw [hcomm, ← hR_comp, huz, map_smul]
  have hR_V : ∀ (g : G) (v : H₁), v ∈ V → (⟨R g v.1, hR_H₁ g v.1 v.2⟩ : H₁) ∈ V := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    apply Subtype.ext
    have hv' : T v.1 = lam • v.1 := congr_arg Subtype.val hv
    change T (R g v.1) = lam • R g v.1
    rw [hTR_comm, hv', map_smul]
  let ρ : G → (V →ₗᵢ[ℂ] V) := fun g =>
    { toFun := fun v => ⟨⟨R g v.1.1, hR_H₁ g v.1.1 v.1.2⟩, hR_V g v.1 v.2⟩
      map_add' := fun v w => by apply Subtype.ext; apply Subtype.ext; exact map_add (R g) _ _
      map_smul' := fun c v => by apply Subtype.ext; apply Subtype.ext; exact map_smul (R g) _ _
      norm_map' := fun v => by
        exact (Lp.compMeasurePreservingₗᵢ ℂ (fun x : G => x * g) (hmp_right g)).norm_map v.1.1 }
  let b : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let M_mat : G → Matrix (Fin d) (Fin d) ℂ := fun g =>
    LinearMap.toMatrix b.toBasis b.toBasis (ρ g).toLinearMap
  have hM_mul : ∀ g₁ g₂ : G, M_mat (g₁ * g₂) = M_mat g₁ * M_mat g₂ := by
    intro g₁ g₂
    simp only [M_mat, ← LinearMap.toMatrix_mul]
    congr 1
    apply LinearMap.ext; intro v
    apply Subtype.ext; apply Subtype.ext
    exact (hR_comp g₁ g₂ v.1.1).symm
  have hM_one : M_mat 1 = 1 := by
    simp only [M_mat]
    have hρ1 : (ρ 1).toLinearMap = LinearMap.id := by
      apply LinearMap.ext; intro v; apply Subtype.ext; apply Subtype.ext; exact hR_one v.1.1
    rw [hρ1, LinearMap.toMatrix_id]
  have hM_unitary : ∀ g : G, M_mat g * (M_mat g)ᴴ = 1 := by
    intro g
    have hconj : (M_mat g)ᴴ = M_mat g⁻¹ := by
      ext j l
      simp only [Matrix.conjTranspose_apply, M_mat, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      change conj ⟪(b l).1.1, R g (b j).1.1⟫_ℂ = ⟪(b j).1.1, R g⁻¹ (b l).1.1⟫_ℂ
      rw [inner_conj_symm, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      have h1 : ∫ x, ⟪(R g (b j).1.1) x, (b l).1.1 x⟫_ℂ ∂μ =
          ∫ x, ⟪(b j).1.1 (x * g), (b l).1.1 x⟫_ℂ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hR_coe g (b j).1.1] with x hx
        rw [hx]
      have h2 : ∫ x, ⟪(b j).1.1 x, (R g⁻¹ (b l).1.1) x⟫_ℂ ∂μ =
          ∫ x, ⟪(b j).1.1 x, (b l).1.1 (x * g⁻¹)⟫_ℂ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hR_coe g⁻¹ (b l).1.1] with x hx
        rw [hx]
      rw [h1, h2]
      have hsubst := MeasureTheory.integral_mul_right_eq_self (μ := μ)
        (fun x : G => ⟪(b j).1.1 x, (b l).1.1 (x * g⁻¹)⟫_ℂ) g
      rw [← hsubst]
      congr 1; ext x; simp
    rw [hconj, ← hM_mul, mul_inv_cancel, hM_one]
  have hdet_norm : ∀ g : G, ‖(M_mat g).det‖ = 1 := by
    intro g
    have h1 : (M_mat g).det * conj (M_mat g).det = 1 := by
      change (M_mat g).det * star (M_mat g).det = 1
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hM_unitary g, Matrix.det_one]
    have h2 : ‖(M_mat g).det‖ ^ 2 = 1 := by
      have h3 : ‖(M_mat g).det * conj (M_mat g).det‖ = 1 := by rw [h1, norm_one]
      simpa [norm_mul, Complex.norm_conj, sq] using h3
    nlinarith [norm_nonneg (M_mat g).det]
  let χ : G →* Circle :=
    { toFun := fun g => ⟨(M_mat g).det, mem_sphere_zero_iff_norm.mpr (hdet_norm g)⟩
      map_one' := by apply Subtype.ext; simp [hM_one]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        change (M_mat (g₁ * g₂)).det = (M_mat g₁).det * (M_mat g₂).det
        rw [hM_mul, Matrix.det_mul] }
  have hχ_i : ∀ z : Circle, χ (i z) = z ^ d := by
    intro z
    apply Subtype.ext
    have hMi : M_mat (i z) = z.val • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext j l
      simp only [M_mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      let c : ℂ := z.val
      have hρz : ρ (i z) (b l) = c • b l := by
        apply Subtype.ext; apply Subtype.ext
        have hmem := (b l).1.2
        rw [Submodule.mem_iInf] at hmem
        exact sub_eq_zero.mp (hmem z)
      change ⟪b j, ρ (i z) (b l)⟫_ℂ = c * if j = l then 1 else 0
      rw [hρz]
      have h1 : ⟪b j, c • b l⟫_ℂ = c * ⟪b j, b l⟫_ℂ := inner_smul_right (b j) (b l) c
      rw [h1, orthonormal_iff_ite.mp b.orthonormal]
    change (M_mat (i z)).det = ((z ^ d : Circle) : ℂ)
    rw [hMi, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    simp
  -- Step 5: Smoothness of χ at 1 (and hence everywhere)
  have hM_entry_smooth : ∀ j l : Fin d, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun g => M_mat g j l) 1 := by
    intro j l
    let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
    have h1src : (1 : G) ∈ e.source := mem_chart_source _ 1
    have h1tgt : e 1 ∈ e.target := e.map_source h1src
    -- Express M_mat g j l as a double integral against k
    let u : L2 := (b j).1.1
    let v : L2 := (b l).1.1
    have hv_eig : T v = lam • v := congr_arg Subtype.val ((Module.End.mem_eigenspace_iff).mp (b l).2)
    have hformula : ∀ g : G, M_mat g j l =
        lam⁻¹ * ∫ p : G × G, (k (p.1 * g * p.2⁻¹) : ℂ) * (conj (u p.1) * v p.2) ∂(μ.prod μ) := by
      intro g
      have h1 : M_mat g j l = ⟪b j, ρ g (b l)⟫_ℂ := by
        simp [M_mat, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
      rw [h1]
      change ⟪u, R g v⟫_ℂ = _
      have hv_eq : v = lam⁻¹ • T v := by rw [hv_eig, inv_smul_smul₀ hlam_ne]
      conv_lhs => rw [hv_eq, map_smul, inner_smul_right]
      congr 1
      rw [MeasureTheory.L2.inner_def]
      have hRTv1 := hR_coe g (T v)
      have hRTv2 := (hmp_right g).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) μ (T_C v))
      have hstep : ∫ x, ⟪u x, (R g (T v)) x⟫_ℂ ∂μ =
          ∫ x, ∫ y, (k (x * g * y⁻¹) : ℂ) * (conj (u x) * v y) ∂μ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hRTv1, hRTv2] with x hx1 hx2
        simp only [Function.comp_apply] at hx2
        change (T v : G → ℂ) (x * g) = ∫ y, (k (x * g * y⁻¹) : ℂ) * v y ∂μ at hx2
        rw [hx1, hx2, RCLike.inner_apply, ← integral_mul_const]
        congr 1; ext y; ring
      rw [hstep]
      have hint_prod : Integrable (fun p : G × G => (k (p.1 * g * p.2⁻¹) : ℂ) * (conj (u p.1) * v p.2))
          (μ.prod μ) := by
        have huv : Integrable (fun p : G × G => conj (u p.1) * v p.2) (μ.prod μ) :=
          (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hu_int u)).mul_prod (hu_int v)
        refine huv.bdd_mul (c := M) ?_ (Filter.Eventually.of_forall fun p => hMk (p.1 * g * p.2⁻¹))
        exact (Complex.continuous_ofReal.comp
          (hk_cont.comp ((continuous_fst.mul continuous_const).mul continuous_inv.snd))).aestronglyMeasurable
      exact (MeasureTheory.integral_prod _ hint_prod).symm
    -- Replace u, v by continuous representatives uC = lam⁻¹ • T_C u, vC = lam⁻¹ • T_C v
    let uC : C(G, ℂ) := lam⁻¹ • T_C u
    let vC : C(G, ℂ) := lam⁻¹ • T_C v
    have hu_ae : (u : G → ℂ) =ᵐ[μ] (uC : G → ℂ) := by
      have hu_eig : T u = lam • u := congr_arg Subtype.val ((Module.End.mem_eigenspace_iff).mp (b j).2)
      have hu_eq : u = ι uC := by
        change u = ι (lam⁻¹ • T_C u)
        rw [map_smul]
        change u = lam⁻¹ • T u
        rw [hu_eig, inv_smul_smul₀ hlam_ne]
      rw [hu_eq]
      exact ContinuousMap.coeFn_toLp μ uC
    have hv_ae : (v : G → ℂ) =ᵐ[μ] (vC : G → ℂ) := by
      have hv_eq : v = ι vC := by
        change v = ι (lam⁻¹ • T_C v)
        rw [map_smul]
        change v = lam⁻¹ • T v
        rw [hv_eig, inv_smul_smul₀ hlam_ne]
      rw [hv_eq]
      exact ContinuousMap.coeFn_toLp μ vC
    let hC : C(G × G, ℂ) :=
      ⟨fun p => conj (uC p.1) * vC p.2,
        (Complex.continuous_conj.comp (uC.continuous.comp continuous_fst)).mul
          (vC.continuous.comp continuous_snd)⟩
    have hformulaC : ∀ g : G, M_mat g j l =
        lam⁻¹ * ∫ p : G × G, (k (p.1 * g * p.2⁻¹) : ℂ) * hC p ∂(μ.prod μ) := by
      intro g
      rw [hformula g]
      congr 1
      refine integral_congr_ae ?_
      have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp hu_ae
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hv_ae
      filter_upwards [h1, h2] with p hp1 hp2
      simp only [Function.comp_apply] at hp1 hp2
      simp only [hC, ContinuousMap.coe_mk, hp1, hp2]
    -- Show ContDiffAt ℝ ∞ in chart e at e 1
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · -- ContinuousAt at 1
      have hcont_int : Continuous (fun g : G =>
          lam⁻¹ * ∫ p : G × G, (k (p.1 * g * p.2⁻¹) : ℂ) * hC p ∂(μ.prod μ)) := by
        refine continuous_const.mul ?_
        obtain ⟨Ch, hCh⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuous.continuousOn
        rw [continuous_iff_continuousAt]
        intro g₀
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M * Ch) ?_ ?_
          (integrable_const _) ?_
        · exact Filter.Eventually.of_forall fun g =>
            ((Complex.continuous_ofReal.comp
              (hk_cont.comp ((continuous_fst.mul continuous_const).mul continuous_inv.snd))).mul
              hC.continuous).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun g => Filter.Eventually.of_forall fun p => by
            rw [norm_mul]
            exact mul_le_mul (hMk _) (hCh p trivial) (norm_nonneg _) hMnn
        · exact Filter.Eventually.of_forall fun p =>
            ((Complex.continuous_ofReal.comp
              (hk_cont.comp ((continuous_const.mul continuous_id).mul continuous_const))).continuousAt).mul
              continuousAt_const
      exact (hcont_int.congr (fun g => (hformulaC g).symm)).continuousAt
    · -- ContDiffWithinAt ℝ ∞ at e 1
      refine ContDiffAt.contDiffWithinAt ?_
      change ContDiffAt ℝ ∞ (fun x => M_mat (e.symm x) j l) (e 1)
      let F : EuclideanSpace ℝ (Fin n) → G × G → ℂ :=
        fun x p => (k (p.1 * e.symm x * p.2⁻¹) : ℂ) * hC p
      have hloc : (fun x => M_mat (e.symm x) j l) =ᶠ[𝓝 (e 1)]
          (fun x => lam⁻¹ * ∫ p : G × G, F x p ∂(μ.prod μ)) :=
        Filter.Eventually.of_forall fun x => hformulaC (e.symm x)
      refine (contDiffAt_const.mul ?_).congr_of_eventuallyEq hloc
      rw [contDiffAt_infty]
      intro r
      -- Verify hypotheses of contDiffAt_integral_of_smooth on U = e.target
      have hF_smooth_joint : ∀ (p₀ : G × G) (x₀ : EuclideanSpace ℝ (Fin n))
          (u₁ u₂ : EuclideanSpace ℝ (Fin n)),
          let e₁ := chartAt (EuclideanSpace ℝ (Fin n)) p₀.1
          let e₂ := chartAt (EuclideanSpace ℝ (Fin n)) p₀.2
          x₀ ∈ e.target → u₁ ∈ e₁.target → u₂ ∈ e₂.target →
          ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
            (k (e₁.symm q.2.1 * e.symm q.1 * (e₂.symm q.2.2)⁻¹) : ℂ))
            (x₀, (u₁, u₂)) := by
        intro p₀ x₀ u₁ u₂ e₁ e₂ hx₀ hu₁ hu₂
        have hm : ContMDiffAt
            𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
            𝓘(ℝ, ℂ) ∞
            (fun q : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
              (k (e₁.symm q.2.1 * e.symm q.1 * (e₂.symm q.2.2)⁻¹) : ℂ))
            (x₀, (u₁, u₂)) := by
          have he0 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ e.symm x₀ :=
            contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hx₀
          have he1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ e₁.symm u₁ :=
            contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) p₀.1) hu₁
          have he2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ e₂.symm u₂ :=
            contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) p₀.2) hu₂
          have hq1 : ContMDiffAt
              𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞
              (fun q : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => e₁.symm q.2.1)
              (x₀, (u₁, u₂)) :=
            he1.comp _ (contDiffAt_fst.contMDiffAt.comp _ contDiffAt_snd.contMDiffAt)
          have hq0 : ContMDiffAt
              𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞
              (fun q : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => e.symm q.1)
              (x₀, (u₁, u₂)) :=
            he0.comp _ contDiffAt_fst.contMDiffAt
          have hq2 : ContMDiffAt
              𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) (𝓡 n) ∞
              (fun q : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => (e₂.symm q.2.2)⁻¹)
              (x₀, (u₁, u₂)) :=
            (he2.comp _ (contDiffAt_snd.contMDiffAt.comp _ contDiffAt_snd.contMDiffAt)).inv
          have hkC : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun g => (k g : ℂ)) :=
            Complex.ofRealCLM.contDiff.contMDiff.comp hk_smooth
          exact (hkC _).comp _ ((hq1.mul hq0).mul hq2)
        exact hm.contDiffAt
      have hF_diff : ∀ p : G × G, ContDiffOn ℝ r (fun x => F x p) e.target := by
        intro p x₀ hx₀
        let e₁ := chartAt (EuclideanSpace ℝ (Fin n)) p.1
        let e₂ := chartAt (EuclideanSpace ℝ (Fin n)) p.2
        have hj := hF_smooth_joint p x₀ (e₁ p.1) (e₂ p.2) hx₀
          (e₁.map_source (mem_chart_source _ p.1)) (e₂.map_source (mem_chart_source _ p.2))
        have hcomp : ContDiffAt ℝ ∞ (fun x => (k (p.1 * e.symm x * p.2⁻¹) : ℂ)) x₀ := by
          have heq : (fun x => (k (p.1 * e.symm x * p.2⁻¹) : ℂ)) =
              (fun q : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
                (k (e₁.symm q.2.1 * e.symm q.1 * (e₂.symm q.2.2)⁻¹) : ℂ)) ∘
              (fun x => (x, (e₁ p.1, e₂ p.2))) := by
            ext x
            simp [e₁.left_inv (mem_chart_source _ p.1), e₂.left_inv (mem_chart_source _ p.2)]
          rw [heq]
          exact hj.comp x₀ (contDiffAt_id.prodMk contDiffAt_const)
        exact ((hcomp.mul contDiffAt_const).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      have hF_cont : ∀ s ≤ r, ContinuousOn
          (fun q : EuclideanSpace ℝ (Fin n) × (G × G) =>
            iteratedFDeriv ℝ s (fun x => F x q.2) q.1)
          (e.target ×ˢ Set.univ) := by
        intro s _
        rintro ⟨x₀, p₀⟩ ⟨hx₀, _⟩
        let e₁ := chartAt (EuclideanSpace ℝ (Fin n)) p₀.1
        let e₂ := chartAt (EuclideanSpace ℝ (Fin n)) p₀.2
        let Φ : EuclideanSpace ℝ (Fin n) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ :=
          fun q => (k (e₁.symm q.2.1 * e.symm q.1 * (e₂.symm q.2.2)⁻¹) : ℂ)
        have hΦ : ContDiffAt ℝ ∞ Φ (x₀, (e₁ p₀.1, e₂ p₀.2)) :=
          hF_smooth_joint p₀ x₀ (e₁ p₀.1) (e₂ p₀.2) hx₀
            (e₁.map_source (mem_chart_source _ p₀.1)) (e₂.map_source (mem_chart_source _ p₀.2))
        have hΦs : ContinuousAt (iteratedFDeriv ℝ s Φ) (x₀, (e₁ p₀.1, e₂ p₀.2)) :=
          (hΦ.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_iteratedFDeriv le_rfl
        let L := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        have hmap_cont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (G × G) =>
            hC q.2 • ((iteratedFDeriv ℝ s Φ (q.1, (e₁ q.2.1, e₂ q.2.2))).compContinuousLinearMap
              (fun _ => L))) (x₀, p₀) := by
          have hcomp_clm : Continuous (fun m : ContinuousMultilinearMap ℝ
              (fun _ : Fin s => EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ℂ =>
              m.compContinuousLinearMap (fun _ => L)) :=
            (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)).continuous
          have hcoord : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (G × G) =>
              (q.1, (e₁ q.2.1, e₂ q.2.2))) (x₀, p₀) := by
            refine continuousAt_fst.prodMk ?_
            have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (G × G) => e₁ q.2.1) (x₀, p₀) :=
              ContinuousAt.comp (x := (x₀, p₀)) (e₁.continuousAt (mem_chart_source _ p₀.1))
                (continuous_fst.comp continuous_snd).continuousAt
            have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (G × G) => e₂ q.2.2) (x₀, p₀) :=
              ContinuousAt.comp (x := (x₀, p₀)) (e₂.continuousAt (mem_chart_source _ p₀.2))
                (continuous_snd.comp continuous_snd).continuousAt
            exact h1.prodMk h2
          have hcomp2 : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
              (iteratedFDeriv ℝ s Φ y).compContinuousLinearMap (fun _ => L))
              (x₀, (e₁ p₀.1, e₂ p₀.2)) :=
            hcomp_clm.continuousAt.comp hΦs
          have hcomp3 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (G × G) =>
              (iteratedFDeriv ℝ s Φ (q.1, (e₁ q.2.1, e₂ q.2.2))).compContinuousLinearMap
                (fun _ => L)) (x₀, p₀) :=
            ContinuousAt.comp (g := fun y : EuclideanSpace ℝ (Fin n) ×
              (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
              (iteratedFDeriv ℝ s Φ y).compContinuousLinearMap (fun _ => L))
              (f := fun q : EuclideanSpace ℝ (Fin n) × (G × G) => (q.1, (e₁ q.2.1, e₂ q.2.2)))
              hcomp2 hcoord
          exact (hC.continuous.comp continuous_snd).continuousAt.smul hcomp3
        have hloc_eq : (fun q : EuclideanSpace ℝ (Fin n) × (G × G) =>
            iteratedFDeriv ℝ s (fun x => F x q.2) q.1) =ᶠ[𝓝 (x₀, p₀)]
            (fun q => hC q.2 • ((iteratedFDeriv ℝ s Φ (q.1, (e₁ q.2.1, e₂ q.2.2))).compContinuousLinearMap
              (fun _ => L))) := by
          have hnhds : (e.target ×ˢ (e₁.source ×ˢ e₂.source)) ∈ 𝓝 (x₀, p₀) :=
            (e.open_target.prod (e₁.open_source.prod e₂.open_source)).mem_nhds
              ⟨hx₀, mem_chart_source _ p₀.1, mem_chart_source _ p₀.2⟩
          filter_upwards [hnhds] with q hq
          have hΦq : ContDiffAt ℝ ∞ Φ (q.1, (e₁ q.2.1, e₂ q.2.2)) :=
            hF_smooth_joint p₀ q.1 (e₁ q.2.1) (e₂ q.2.2) hq.1
              (e₁.map_source hq.2.1) (e₂.map_source hq.2.2)
          have hF_eq : (fun x => F x q.2) =
              fun x => hC q.2 • (Φ (L x + (0, (e₁ q.2.1, e₂ q.2.2)))) := by
            ext x
            simp only [F, Φ, L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
              e₁.left_inv hq.2.1, e₂.left_inv hq.2.2, smul_eq_mul]
            exact mul_comm _ _
          have hadd_sm : ContDiffAt ℝ s (fun y => Φ (y + (0, (e₁ q.2.1, e₂ q.2.2)))) (L q.1) := by
            have hpt : L q.1 + (0, (e₁ q.2.1, e₂ q.2.2)) = (q.1, (e₁ q.2.1, e₂ q.2.2)) := by
              simp [L]
            exact (hpt ▸ hΦq.of_le (WithTop.coe_le_coe.mpr le_top)).comp (L q.1)
              (contDiffAt_id.add contDiffAt_const)
          rw [hF_eq, iteratedFDeriv_const_smul_apply']
          · congr 1
            let g_shift : EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ :=
              fun y => Φ (y + (0, (e₁ q.2.1, e₂ q.2.2)))
            let t_open : Set (EuclideanSpace ℝ (Fin n) ×
                (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
              (fun y => y + (0, (e₁ q.2.1, e₂ q.2.2))) ⁻¹' (e.target ×ˢ (e₁.target ×ˢ e₂.target))
            have ht_open : IsOpen t_open :=
              (e.open_target.prod (e₁.open_target.prod e₂.open_target)).preimage
                (continuous_id.add continuous_const)
            have ht_mem : L q.1 ∈ t_open := by
              show L q.1 + (0, (e₁ q.2.1, e₂ q.2.2)) ∈ e.target ×ˢ (e₁.target ×ˢ e₂.target)
              simpa [L] using ⟨hq.1, e₁.map_source hq.2.1, e₂.map_source hq.2.2⟩
            have hg_on : ContDiffOn ℝ s g_shift t_open := by
              intro y hy
              have hΦy : ContDiffAt ℝ ∞ Φ (y + (0, (e₁ q.2.1, e₂ q.2.2))) :=
                hF_smooth_joint p₀ _ _ _ hy.1 hy.2.1 hy.2.2
              exact ((hΦy.of_le (WithTop.coe_le_coe.mpr le_top)).comp y
                (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
            have hcomp_eq : (fun x => Φ (L x + (0, (e₁ q.2.1, e₂ q.2.2)))) = g_shift ∘ L := rfl
            rw [hcomp_eq, ← iteratedFDerivWithin_of_isOpen s (ht_open.preimage L.continuous) ht_mem,
              L.iteratedFDerivWithin_comp_right hg_on ht_open.uniqueDiffOn
                (ht_open.preimage L.continuous).uniqueDiffOn ht_mem le_rfl,
              iteratedFDerivWithin_of_isOpen s ht_open ht_mem]
            simp [g_shift, iteratedFDeriv_comp_add_right, L]
          · exact hadd_sm.comp q.1 L.contDiff.contDiffAt
        exact (hmap_cont.congr hloc_eq.symm).continuousWithinAt
      exact contDiffAt_integral_of_smooth (μ.prod μ) r F e.open_target h1tgt hF_diff hF_cont
  have hdet_smooth_one : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)) 1 := by
    let e := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
    have h1src : (1 : G) ∈ e.source := mem_chart_source _ 1
    have h1tgt : e 1 ∈ e.target := e.map_source h1src
    have he_symm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ e.symm (e 1) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1tgt
    have he_at : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e 1 :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1src
    have hentry_cd : ∀ j l : Fin d, ContDiffAt ℝ ∞ (fun x => M_mat (e.symm x) j l) (e 1) := by
      intro j l
      have hm : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun g => M_mat g j l) (e.symm (e 1)) := by
        rw [e.left_inv h1src]; exact hM_entry_smooth j l
      exact (hm.comp (e 1) he_symm).contDiffAt
    have hdet_cd : ContDiffAt ℝ ∞ (fun x => (χ (e.symm x) : ℂ)) (e 1) := by
      have heq : (fun x => (χ (e.symm x) : ℂ)) = fun x => ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin d, M_mat (e.symm x) (σ j) j := by
        ext x
        change (M_mat (e.symm x)).det = _
        rw [Matrix.det_apply]
        congr 1; ext σ
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
      have hpeq : (fun x => ∏ j : Fin d, M_mat (e.symm x) (σ j) j) =
          ∏ j : Fin d, fun x => M_mat (e.symm x) (σ j) j := by
        ext x; simp [Finset.prod_apply]
      rw [hpeq]
      refine Finset.prod_induction (fun j : Fin d => fun x => M_mat (e.symm x) (σ j) j)
        (fun f : EuclideanSpace ℝ (Fin n) → ℂ => ContDiffAt ℝ ∞ f (e 1))
        (fun _ _ hf hg => hf.mul hg) contDiffAt_const (fun j _ => hentry_cd (σ j) j)
    have hloc : (fun g => (χ g : ℂ)) =ᶠ[𝓝 (1 : G)] fun g => (χ (e.symm (e g)) : ℂ) := by
      filter_upwards [e.open_source.mem_nhds h1src] with g hg
      rw [e.left_inv hg]
    exact (hdet_cd.contMDiffAt.comp 1 he_at).congr_of_eventuallyEq hloc
  have hdet_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun g => (χ g : ℂ)) := by
    intro g
    have heq : (fun x => (χ x : ℂ)) =
        (fun z : ℂ => (χ g : ℂ) * z) ∘ (fun x => (χ x : ℂ)) ∘ (fun x => g⁻¹ * x) := by
      ext x
      have hmul : χ x = χ g * χ (g⁻¹ * x) := by rw [← map_mul, mul_inv_cancel_left]
      exact congr_arg Subtype.val hmul
    rw [heq]
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun x => g⁻¹ * x) g :=
      contMDiffAt_const.mul contMDiffAt_id
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) (g⁻¹ * g) := by
      simpa using hdet_smooth_one
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (χ g : ℂ) * z) (χ (g⁻¹ * g) : ℂ) :=
      (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt
    exact h3.comp g (h2.comp g h1)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by rw [Complex.finrank_real_complex]⟩
  have hχ_smooth : ContMDiff (𝓡 n) (𝓡 1) ∞ χ := hdet_smooth.codRestrict_sphere _
  exact ⟨χ, d, hd_pos, hχ_smooth, hχ_i⟩

end SpectralCharacter

section KernelSubmanifold

-- Given smooth χ : G →* Circle with χ (i z) = z ^ d (d > 0), build H = χ.ker as compact Lie group of dim n - 1.
lemma exists_kernel_presentation
    {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) G] [LieGroup (𝓡 n) ∞ G]
    [CompactSpace G]
    (i : Circle →* G) (hi_smooth : ContMDiff (𝓡 1) (𝓡 n) ∞ i)
    (_hi_inj : Function.Injective i) (hi_cent : i.range ≤ Subgroup.center G)
    (χ : G →* Circle) (d : ℕ) (hd : 0 < d)
    (hχ_smooth : ContMDiff (𝓡 n) (𝓡 1) ∞ χ)
    (hχ_i : ∀ z : Circle, χ (i z) = z ^ d) :
    ∃ (m : ℕ) (H : Type u) (groupH : Group H) (topologyH : TopologicalSpace H),
      letI := groupH
      letI := topologyH
      ∃ chartH : ChartedSpace (EuclideanSpace ℝ (Fin m)) H,
        letI := chartH
        T2Space H ∧ LieGroup (𝓡 m) ∞ H ∧ CompactSpace H ∧
          ∃ q : Circle × H →* G,
            ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 n) ∞ q ∧
            Function.Surjective q ∧
            Finite q.ker ∧
            Function.Injective (fun z : q.ker => (z : Circle × H).1) ∧
            (q.comp (MonoidHom.inl Circle H)).range = i.range := by
  have : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (I := 𝓡 n) (n := ∞) (G := G)).continuous
      continuous_inv := (contMDiff_inv (I := 𝓡 n) (n := ∞) (G := G)).continuous }
  let H : Type u := χ.ker
  have hH_closed : IsClosed (χ.ker : Set G) :=
    isClosed_singleton.preimage hχ_smooth.continuous
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  -- Work in charts at 1 ∈ G and 1 ∈ Circle
  let eG := chartAt (EuclideanSpace ℝ (Fin n)) (1 : G)
  let eC := chartAt (EuclideanSpace ℝ (Fin 1)) (1 : Circle)
  let toR : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => toR (eC (χ (eG.symm x)))
  have h1G : (1 : G) ∈ eG.source := mem_chart_source _ 1
  have h1Gt : eG 1 ∈ eG.target := eG.map_source h1G
  have h1C : (1 : Circle) ∈ eC.source := mem_chart_source _ 1
  have hf_smooth : ContDiffAt ℝ ∞ f (eG 1) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 1) ∞ (χ ∘ eG.symm) (eG 1) :=
      (hχ_smooth (eG.symm (eG 1))).comp (eG 1)
        (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1Gt)
    have h2 : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ eC (χ (eG.symm (eG 1))) := by
      rw [eG.left_inv h1G, map_one]
      exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 1) (1 : Circle)) h1C
    exact toR.contDiff.contDiffAt.comp (eG 1) (h2.comp (eG 1) h1).contDiffAt
  -- Compute derivative of f along t ↦ eG (i (Circle.exp t)) to show fderiv ℝ f (eG 1) ≠ 0
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => eG (i (Circle.exp t))
  have hγ_smooth : ContDiffAt ℝ ∞ γ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (i ∘ Circle.exp) 0 :=
      (hi_smooth (Circle.exp 0)).comp 0 (contMDiff_circleExp 0)
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ eG (i (Circle.exp 0)) := by
      simpa using contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1G
    exact (h2.comp 0 h1).contDiffAt
  have hfγ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = toR (eC (Circle.exp ((d : ℝ) * t))) := by
    have hcont : ContinuousAt (fun t : ℝ => i (Circle.exp t)) 0 :=
      (hi_smooth.continuous.comp Circle.exp.continuous).continuousAt
    filter_upwards [hcont.preimage_mem_nhds (by simpa using eG.open_source.mem_nhds h1G)] with t ht
    simp only [f, γ, eG.left_inv ht, hχ_i]
    congr 2
    apply Subtype.ext
    simp [Circle.coe_exp, ← Complex.exp_nat_mul]
  have hdf_ne : fderiv ℝ f (eG 1) ≠ 0 := by
    intro hzero
    -- Then deriv (f ∘ γ) 0 = 0
    have hderiv0 : deriv (f ∘ γ) 0 = 0 := by
      have hfd1 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (γ 0) := by
        have hγ0 : γ 0 = eG 1 := by simp [γ]
        rw [hγ0, ← hzero]
        exact (hf_smooth.differentiableAt (by simp)).hasFDerivAt
      have hfd2 : HasDerivAt γ (deriv γ 0) 0 :=
        (hγ_smooth.differentiableAt (by simp)).hasDerivAt
      exact (hfd1.comp_hasDerivAt 0 hfd2).deriv.trans (by simp)
    -- On the other hand, eC ∘ Circle.exp has nonzero derivative at 0 (it's a local diffeomorphism)
    have hderiv_ne : deriv (fun t : ℝ => toR (eC (Circle.exp ((d : ℝ) * t)))) 0 ≠ 0 := by
      -- Since Complex.im (Circle.exp (d * t)) = Real.sin (d * t) has deriv d ≠ 0 at 0,
      -- and Circle.exp (d * t) = eC.symm (toR.symm (toR (eC (Circle.exp (d * t))))) near 0!
      intro h0
      let ψ : ℝ → ℝ := fun t => (Circle.exp ((d : ℝ) * t) : ℂ).im
      have hψ_deriv : deriv ψ 0 = d := by
        have hψeq : ψ = fun t => Real.sin ((d : ℝ) * t) := by
          ext t
          change (Complex.exp (((d : ℝ) * t : ℝ) * Complex.I)).im = Real.sin ((d : ℝ) * t)
          exact Complex.exp_ofReal_mul_I_im _
        rw [hψeq]
        have hd1 : HasDerivAt (fun t : ℝ => (d : ℝ) * t) (d : ℝ) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (d : ℝ)
        have hd2 := (Real.hasDerivAt_sin ((d : ℝ) * 0)).comp 0 hd1
        simpa [Function.comp_def] using hd2.deriv
      have hψ_loc : ψ =ᶠ[𝓝 (0 : ℝ)]
          (fun y => ((eC.symm (toR.symm y) : Circle) : ℂ).im) ∘
          (fun t => toR (eC (Circle.exp ((d : ℝ) * t)))) := by
        have hcont : ContinuousAt (fun t : ℝ => Circle.exp ((d : ℝ) * t)) 0 :=
          (Circle.exp.continuous.comp (continuous_const.mul continuous_id)).continuousAt
        filter_upwards [hcont.preimage_mem_nhds (by simpa using eC.open_source.mem_nhds h1C)] with t ht
        dsimp only [ψ, Function.comp_def]
        rw [toR.symm_apply_apply, eC.left_inv ht]
      have hg_diff : DifferentiableAt ℝ (fun y : ℝ => ((eC.symm (toR.symm y) : Circle) : ℂ).im)
          (toR (eC (Circle.exp ((d : ℝ) * 0)))) := by
        have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by rw [Complex.finrank_real_complex]⟩
        have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) ∞ eC.symm (toR.symm (toR (eC 1))) := by
          rw [toR.symm_apply_apply]
          exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 1) (1 : Circle)) (eC.map_source h1C)
        have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
            (fun y : ℝ => ((eC.symm (toR.symm y) : Circle) : ℂ).im) (toR (eC 1)) := by
          have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => (z : ℂ).im) :=
            Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
          exact (hc _).comp (toR (eC 1)) (h1.comp (toR (eC 1)) toR.symm.contDiff.contDiffAt.contMDiffAt)
        simpa using (h2.contDiffAt.differentiableAt (by simp))
      have hh_diff : DifferentiableAt ℝ (fun t : ℝ => toR (eC (Circle.exp ((d : ℝ) * t)))) 0 := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
            (fun t : ℝ => toR (eC (Circle.exp ((d : ℝ) * t)))) 0 := by
          have he : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ eC (Circle.exp ((d : ℝ) * 0)) := by
            simpa using contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 1) (1 : Circle)) h1C
          have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp ((d : ℝ) * t)) :=
            contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
          exact toR.contDiff.contDiffAt.contMDiffAt.comp 0 (he.comp 0 (hc 0))
        exact h1.contDiffAt.differentiableAt (by simp)
      have hchain : deriv ψ 0 = 0 := by
        rw [Filter.EventuallyEq.deriv_eq hψ_loc, deriv_comp 0 hg_diff hh_diff, h0, mul_zero]
      rw [hψ_deriv] at hchain
      exact Nat.cast_ne_zero.mpr hd.ne' hchain
    exact hderiv_ne (by rw [← Filter.EventuallyEq.deriv_eq hfγ_eq]; exact hderiv0)
  -- Kernel K of Df(eG 1) has dimension m = n - 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ f (eG 1)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker L.toLinearMap
  have hL_surj : Function.Surjective L.toLinearMap := by
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra h; push Not at h; exact hdf_ne (ContinuousLinearMap.ext h)
    intro r
    exact ⟨(r / L v) • v, by simp [map_smul, div_mul_cancel₀ _ hv]⟩
  have hfin_K : Module.finrank ℝ K + 1 = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    change 1 + Module.finrank ℝ K = n at h1
    omega
  let m : ℕ := n - 1
  have hm_eq : Module.finrank ℝ K = m := by omega
  let eK : K ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin m))
      (by rw [hm_eq, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    eK.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  -- Map Φ(x) = (f x, P x) : ℝ^n → ℝ × ℝ^m is a local diffeomorphism at eG 1
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin m) := fun x => (f x, P x)
  let DΦ_lin : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) := L.prod P
  have hDΦ_inj : Function.Injective DΦ_lin := by
    change Function.Injective DΦ_lin.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot, ContinuousLinearMap.coe_coe, DΦ_lin,
      ContinuousLinearMap.prod_apply, Prod.mk_eq_zero]
    constructor
    · rintro ⟨hLv, hPv⟩
      have hvK : v ∈ K := hLv
      have hproj : K.orthogonalProjectionOnto v = ⟨v, hvK⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvK⟩
      have hzero : eK ⟨v, hvK⟩ = 0 := by simpa [P, hproj] using hPv
      exact congr_arg Subtype.val (eK.injective (hzero.trans (map_zero eK).symm))
    · rintro rfl; simp
  have hDΦ_bij : Function.Bijective DΦ_lin := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
        Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) := by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hDΦ_inj |>
      fun hsurj => ⟨hDΦ_inj, hsurj⟩
  let DΦ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofBijective DΦ_lin.toLinearMap hDΦ_bij).toContinuousLinearEquiv
  have hΦ_smooth : ContDiffAt ℝ ∞ Φ (eG 1) :=
    hf_smooth.prodMk P.contDiff.contDiffAt
  have hΦ_deriv : HasFDerivAt Φ (DΦ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)) (eG 1) :=
    (hf_smooth.differentiableAt (by simp)).hasFDerivAt.prodMk P.hasFDerivAt
  let φ_loc := hΦ_smooth.toOpenPartialHomeomorph Φ hΦ_deriv (by simp)
  have hΦ_ev : ∀ᶠ x in 𝓝 (eG 1),
      ContDiffAt ℝ ∞ Φ x ∧
      ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m), fderiv ℝ Φ x = e := by
    have hopen_dom : IsOpen (eG.target ∩ eG.symm ⁻¹' (χ ⁻¹' eC.source)) :=
      eG.continuousOn_symm.isOpen_inter_preimage eG.open_target
        (eC.open_source.preimage hχ_smooth.continuous)
    have h1dom : eG 1 ∈ eG.target ∩ eG.symm ⁻¹' (χ ⁻¹' eC.source) :=
      ⟨h1Gt, by simp [eG.left_inv h1G, h1C]⟩
    have h1 : ∀ᶠ x in 𝓝 (eG 1), ContDiffAt ℝ ∞ Φ x := by
      filter_upwards [hopen_dom.mem_nhds h1dom] with x hx
      have ha : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 1) ∞ (χ ∘ eG.symm) x :=
        (hχ_smooth (eG.symm x)).comp x
          (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hx.1)
      have hb : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ eC (χ (eG.symm x)) :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 1) (1 : Circle)) hx.2
      exact (toR.contDiff.contDiffAt.comp x (hb.comp x ha).contDiffAt).prodMk P.contDiff.contDiffAt
    have h2 : ContinuousAt (fderiv ℝ Φ) (eG 1) :=
      (hΦ_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp)
    have h3 : fderiv ℝ Φ (eG 1) ∈
        Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
          (EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)) → _) :=
      ⟨DΦ, hΦ_deriv.fderiv.symm⟩
    have h4 : ∀ᶠ x in 𝓝 (eG 1),
        fderiv ℝ Φ x ∈ Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
          (EuclideanSpace ℝ (Fin n) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m)) → _) :=
      h2.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds h3)
    filter_upwards [h1, h4] with x hx1 hx4
    rcases hx4 with ⟨e, he⟩
    exact ⟨hx1, e, he.symm⟩
  obtain ⟨W_loc, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp hΦ_ev
  -- Shrink φ_loc.source so it sits inside eG.target ∩ (eG.symm ⁻¹' (χ ⁻¹' eC.source)) ∩ W_loc
  let U_G : Set (EuclideanSpace ℝ (Fin n)) :=
    (φ_loc.source ∩ eG.target ∩ (eG.symm ⁻¹' (χ ⁻¹' eC.source))) ∩ W_loc
  have hU_G_open : IsOpen U_G := by
    have h1 : IsOpen (eG.target ∩ eG.symm ⁻¹' (χ ⁻¹' eC.source)) :=
      eG.continuousOn_symm.isOpen_inter_preimage eG.open_target
        (eC.open_source.preimage hχ_smooth.continuous)
    have heq : U_G = (φ_loc.source ∩ (eG.target ∩ eG.symm ⁻¹' (χ ⁻¹' eC.source))) ∩ W_loc := by
      ext x; simp [U_G, and_assoc]
    rw [heq]
    exact (φ_loc.open_source.inter h1).inter hW_open
  have h1UG : eG 1 ∈ U_G := by
    refine ⟨⟨⟨hΦ_smooth.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp), h1Gt⟩, ?_⟩, h1W⟩
    simp [eG.left_inv h1G, h1C]
  -- Choose open ball in ℝ^m around P(eG 1) such that {f(eG 1)} × B ⊆ φ_loc '' U_G
  let y₀ : ℝ := f (eG 1)
  let v₀ : EuclideanSpace ℝ (Fin m) := P (eG 1)
  have hV_open : IsOpen (φ_loc.target ∩ φ_loc.symm ⁻¹' U_G) :=
    φ_loc.continuousOn_symm.isOpen_inter_preimage φ_loc.open_target hU_G_open
  have h1V_mem : (y₀, v₀) ∈ φ_loc.target ∩ φ_loc.symm ⁻¹' U_G := by
    have ht : (y₀, v₀) ∈ φ_loc.target :=
      hΦ_smooth.image_mem_toOpenPartialHomeomorph_target hΦ_deriv (by simp)
    refine ⟨ht, ?_⟩
    have hinv : φ_loc.symm (y₀, v₀) = eG 1 := by
      change φ_loc.symm (φ_loc (eG 1)) = eG 1
      exact φ_loc.left_inv (hΦ_smooth.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp))
    simpa [hinv] using h1UG
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨r, hr_pos, hr_ball⟩ := hV_open (y₀, v₀) h1V_mem
  let B : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball v₀ r
  have hB_sub : ∀ v ∈ B, (y₀, v) ∈ φ_loc.target ∩ φ_loc.symm ⁻¹' U_G := by
    intro v hv
    apply hr_ball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
    exact hv
  -- Define base chart ψ₀ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin m)) around 1 ∈ H
  let S₀ : Set H := {h : H | (h : G) ∈ eG.source ∧ eG (h : G) ∈ U_G ∧ P (eG (h : G)) ∈ B}
  have hS₀_open : IsOpen S₀ := by
    have h1 : IsOpen {g : G | g ∈ eG.source ∧ eG g ∈ U_G ∧ P (eG g) ∈ B} := by
      have hopen1 : IsOpen (eG.source ∩ eG ⁻¹' (U_G ∩ P ⁻¹' B)) :=
        eG.continuousOn.isOpen_inter_preimage eG.open_source
          (hU_G_open.inter (Metric.isOpen_ball.preimage P.continuous))
      convert hopen1 using 1
      ext g; simp [Set.mem_inter_iff, Set.mem_preimage]; tauto
    exact h1.preimage continuous_subtype_val
  have hinv_mem_H : ∀ v ∈ B, eG.symm (φ_loc.symm (y₀, v)) ∈ χ.ker := by
    intro v hv
    have hmem := hB_sub v hv
    have hUG : φ_loc.symm (y₀, v) ∈ U_G := hmem.2
    have hΦinv : Φ (φ_loc.symm (y₀, v)) = (y₀, v) :=
      φ_loc.right_inv hmem.1
    have hf_eq : f (φ_loc.symm (y₀, v)) = y₀ := congr_arg Prod.fst hΦinv
    have hχ_in_eC : χ (eG.symm (φ_loc.symm (y₀, v))) ∈ eC.source := hUG.1.2
    have htoR_eq : eC (χ (eG.symm (φ_loc.symm (y₀, v)))) = eC 1 := by
      apply toR.injective
      change f (φ_loc.symm (y₀, v)) = toR (eC 1)
      rw [hf_eq]
      simp [y₀, f, eG.left_inv h1G]
    have hχ1 : χ (eG.symm (φ_loc.symm (y₀, v))) = 1 :=
      eC.injOn hχ_in_eC h1C htoR_eq
    exact hχ1
  let : DecidablePred (· ∈ B) := Classical.decPred _
  let ψ₀ : OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun h => P (eG (h : G))
      invFun := fun v => if hv : v ∈ B then ⟨eG.symm (φ_loc.symm (y₀, v)), hinv_mem_H v hv⟩ else 1
      source := S₀
      target := B
      map_source' := fun h hh => hh.2.2
      map_target' := fun v hv => by
        simp only [dif_pos hv]
        have hmem := hB_sub v hv
        have hUG : φ_loc.symm (y₀, v) ∈ U_G := hmem.2
        have hsrc : eG.symm (φ_loc.symm (y₀, v)) ∈ eG.source := eG.map_target hUG.1.1.2
        have hright : eG (eG.symm (φ_loc.symm (y₀, v))) = φ_loc.symm (y₀, v) :=
          eG.right_inv hUG.1.1.2
        have hP : P (φ_loc.symm (y₀, v)) = v := congr_arg Prod.snd (φ_loc.right_inv hmem.1)
        exact ⟨hsrc, by rwa [hright], by rwa [hright, hP]⟩
      left_inv' := fun h hh => by
        have hB : P (eG (h : G)) ∈ B := hh.2.2
        simp only [dif_pos hB]
        apply Subtype.ext
        have hf_h : f (eG (h : G)) = y₀ := by
          have hχh : χ (h : G) = 1 := h.2
          simp only [f, y₀, eG.left_inv hh.1, eG.left_inv h1G, hχh, map_one]
        have hΦ_h : φ_loc (eG (h : G)) = (y₀, P (eG (h : G))) := by
          change (f (eG (h : G)), P (eG (h : G))) = (y₀, P (eG (h : G)))
          rw [hf_h]
        dsimp only
        rw [← hΦ_h, φ_loc.left_inv hh.2.1.1.1.1, eG.left_inv hh.1]
      right_inv' := fun v hv => by
        simp only [dif_pos hv]
        have hmem := hB_sub v hv
        have hright : eG (eG.symm (φ_loc.symm (y₀, v))) = φ_loc.symm (y₀, v) :=
          eG.right_inv hmem.2.1.1.2
        rw [hright]
        exact congr_arg Prod.snd (φ_loc.right_inv hmem.1)
      open_source := hS₀_open
      open_target := Metric.isOpen_ball
      continuousOn_toFun := by
        refine P.continuous.comp_continuousOn ?_
        exact eG.continuousOn.comp continuous_subtype_val.continuousOn (fun h hh => hh.1)
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        have h1 : ContinuousOn (fun v => φ_loc.symm (y₀, v)) B :=
          φ_loc.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun v hv => (hB_sub v hv).1)
        exact (eG.continuousOn_symm.comp h1 (fun v hv => (hB_sub v hv).2.1.1.2)).congr
          (fun v hv => by simp [dif_pos hv]) }
  have h1S₀ : (1 : H) ∈ ψ₀.source :=
    ⟨h1G, h1UG, Metric.mem_ball_self hr_pos⟩
  -- Left-translate ψ₀ to every h ∈ H
  let ψ : H → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin m)) := fun h =>
    (Homeomorph.mulLeft h⁻¹).toOpenPartialHomeomorph.trans ψ₀
  let chartH : ChartedSpace (EuclideanSpace ℝ (Fin m)) H :=
    { atlas := Set.range ψ
      chartAt := ψ
      mem_chart_source := fun h => by
        change h ∈ (Homeomorph.mulLeft h⁻¹).toOpenPartialHomeomorph.source ∧
          h⁻¹ * h ∈ ψ₀.source
        simp [h1S₀]
      chart_mem_atlas := fun h => ⟨h, rfl⟩ }
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) H := chartH
  -- Smoothness of (ψ h).symm into G at every v ∈ B
  have hψ_symm_smooth_on : ∀ (h : H) (v : EuclideanSpace ℝ (Fin m)), v ∈ B →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
        (fun w => ((ψ h).symm w : G)) v := by
    intro h v hv
    have hloc : (fun w => ((ψ h).symm w : G)) =ᶠ[𝓝 v]
        (fun w => (h : G) * eG.symm (φ_loc.symm (y₀, w))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
      have hwB : w ∈ B := hw
      change ((h⁻¹⁻¹ * (if hv : w ∈ B then ⟨eG.symm (φ_loc.symm (y₀, w)), hinv_mem_H w hv⟩ else 1) : H) : G) = _
      rw [inv_inv, dif_pos hwB]; rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hloc
    have hmem := hB_sub v hv
    have hφ_inv : ContDiffAt ℝ ∞ (fun w => φ_loc.symm (y₀, w)) v := by
      obtain ⟨hΦx, e_x, he_x⟩ := hW_sub hmem.2.2
      have hfd : HasFDerivAt φ_loc (e_x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m))
          (φ_loc.symm (y₀, v)) := by
        have h1 : HasFDerivAt Φ (e_x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m))
            (φ_loc.symm (y₀, v)) := by
          rw [← he_x]; exact (hΦx.differentiableAt (by simp)).hasFDerivAt
        exact h1
      have hsymm : ContDiffAt ℝ ∞ φ_loc.symm (y₀, v) :=
        φ_loc.contDiffAt_symm hmem.1 hfd hΦx
      exact hsymm.comp v (contDiffAt_const.prodMk contDiffAt_id)
    have heG_symm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ eG.symm (φ_loc.symm (y₀, v)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hmem.2.1.1.2
    have hcomp : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
        (fun w => eG.symm (φ_loc.symm (y₀, w))) v :=
      heG_symm.comp v hφ_inv.contMDiffAt
    exact contMDiffAt_const.mul hcomp
  have hψ_symm_smooth : ∀ h : H,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
        (fun v => ((ψ h).symm v : G)) v₀ := fun h =>
    hψ_symm_smooth_on h v₀ (Metric.mem_ball_self hr_pos)
  have hψ_at_val : ∀ h : H, ψ h h = v₀ := by
    intro h
    change P (eG ((h⁻¹ * h : H) : G)) = P (eG 1)
    rw [inv_mul_cancel]; rfl
  have : HasGroupoid H (contDiffGroupoid ∞ (𝓡 m)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
    constructor
    · intro v hv
      have hvB : v ∈ B := hv.1.1.1
      have hvS : (ψ h₁).symm v ∈ (ψ h₂).source := hv.1.2
      have hmem_eG : (h₂ : G)⁻¹ * ((ψ h₁).symm v : G) ∈ eG.source := hvS.2.1
      have hloc : ((ψ h₁).symm ≫ₕ (ψ h₂)) =ᶠ[𝓝 v]
          (fun w => P (eG ((h₂ : G)⁻¹ * ((ψ h₁).symm w : G)))) :=
        Filter.Eventually.of_forall fun w => by
          change P (eG (((h₂⁻¹ * (ψ h₁).symm w : H) : G))) = _
          rfl
      refine (ContDiffAt.congr_of_eventuallyEq ?_ hloc).contDiffWithinAt
      have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
          (fun w => (h₂ : G)⁻¹ * ((ψ h₁).symm w : G)) v :=
        contMDiffAt_const.mul (hψ_symm_smooth_on h₁ v hvB)
      have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ eG
          ((h₂ : G)⁻¹ * ((ψ h₁).symm v : G)) :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hmem_eG
      exact P.contDiff.contDiffAt.comp v (h2.comp v h1).contDiffAt
    · intro v hv
      have hvB : v ∈ B := hv.1.1.1
      have hvS : (ψ h₂).symm v ∈ (ψ h₁).source := hv.1.2
      have hmem_eG : (h₁ : G)⁻¹ * ((ψ h₂).symm v : G) ∈ eG.source := hvS.2.1
      have hloc : (((ψ h₁).symm ≫ₕ (ψ h₂)).symm) =ᶠ[𝓝 v]
          (fun w => P (eG ((h₁ : G)⁻¹ * ((ψ h₂).symm w : G)))) :=
        Filter.Eventually.of_forall fun w => by
          change P (eG (((h₁⁻¹ * (ψ h₂).symm w : H) : G))) = _
          rfl
      refine (ContDiffAt.congr_of_eventuallyEq ?_ hloc).contDiffWithinAt
      have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
          (fun w => (h₁ : G)⁻¹ * ((ψ h₂).symm w : G)) v :=
        contMDiffAt_const.mul (hψ_symm_smooth_on h₂ v hvB)
      have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ eG
          ((h₁ : G)⁻¹ * ((ψ h₂).symm v : G)) :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) hmem_eG
      exact P.contDiff.contDiffAt.comp v (h2.comp v h1).contDiffAt
  have : IsManifold (𝓡 m) ∞ H := {}
  have hιH_smooth : ContMDiff (𝓡 m) (𝓡 n) ∞ (Subtype.val : H → G) := by
    intro h
    rw [contMDiffAt_iff]
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    refine ContDiffAt.contDiffWithinAt ?_
    change ContDiffAt ℝ ∞ (chartAt (EuclideanSpace ℝ (Fin n)) (h : G) ∘
      (fun v => ((ψ h).symm v : G))) (ψ h h)
    rw [hψ_at_val h]
    have hc : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (chartAt (EuclideanSpace ℝ (Fin n)) (h : G)) (h : G) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (h : G))
        (mem_chart_source _ (h : G))
    have hval : ((ψ h).symm v₀ : G) = (h : G) := by
      have := (ψ h).left_inv (chartH.mem_chart_source h)
      rw [hψ_at_val h] at this
      exact congr_arg Subtype.val this
    have hc' : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (chartAt (EuclideanSpace ℝ (Fin n)) (h : G)) ((ψ h).symm v₀ : G) := by
      rwa [hval]
    exact (hc'.comp v₀ (hψ_symm_smooth h)).contDiffAt
  -- Helper: any map f : M → H whose composition with Subtype.val is smooth is smooth into H!
  have hsmooth_to_H : ∀ {k : ℕ} {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] [IsManifold (𝓡 k) ∞ M]
      (g : M → H) (x : M),
      ContMDiffAt (𝓡 k) (𝓡 n) ∞ (fun y => (g y : G)) x →
      ContMDiffAt (𝓡 k) (𝓡 m) ∞ g x := by
    intro k M _ _ _ g x hg
    rw [contMDiffAt_iff]
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hg.continuousAt, ?_⟩
    refine ContDiffAt.contDiffWithinAt ?_
    let eM := chartAt (EuclideanSpace ℝ (Fin k)) x
    have hgx_loc : (extChartAt (𝓡 m) (g x) ∘ g ∘ (extChartAt (𝓡 k) x).symm) =ᶠ[𝓝 (eM x)]
        (fun u => P (eG (((g x : G)⁻¹ * (g (eM.symm u) : G))))) :=
      Filter.Eventually.of_forall fun u => by
        change P (eG (((g x)⁻¹ * g (eM.symm u) : H) : G)) = _
        rfl
    change ContDiffAt ℝ ∞ (extChartAt (𝓡 m) (g x) ∘ g ∘ (extChartAt (𝓡 k) x).symm) (eM x)
    refine ContDiffAt.congr_of_eventuallyEq ?_ hgx_loc
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        (fun u => (g x : G)⁻¹ * (g (eM.symm u) : G)) (eM x) := by
      have hsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ eM.symm (eM x) :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 k) x)
          (eM.map_source (mem_chart_source _ x))
      have hg' : ContMDiffAt (𝓡 k) (𝓡 n) ∞ (fun y => (g y : G)) (eM.symm (eM x)) := by
        simpa [eM.left_inv (mem_chart_source _ x)] using hg
      have hcomp := hg'.comp (eM x) hsm
      exact contMDiffAt_const.mul hcomp
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ eG
        ((g x : G)⁻¹ * (g (eM.symm (eM x)) : G)) := by
      rw [eM.left_inv (mem_chart_source _ x), inv_mul_cancel]
      exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1G
    exact P.contDiff.contDiffAt.comp (eM x) (h2.comp (eM x) h1).contDiffAt
  -- LieGroup (𝓡 m) ∞ H
  have hLieH : LieGroup (𝓡 m) ∞ H :=
    { contMDiff_mul := by
        intro p
        rw [contMDiffAt_iff]
        refine ⟨(continuous_mul (M := H)).continuousAt, ?_⟩
        refine ContDiffAt.contDiffWithinAt ?_
        have hpt : (extChartAt ((𝓡 m).prod (𝓡 m)) p) p = (v₀, v₀) := by
          change (ψ p.1 p.1, ψ p.2 p.2) = (v₀, v₀)
          simp [hψ_at_val]
        rw [hpt]
        have hloc : (extChartAt (𝓡 m) (p.1 * p.2) ∘ (fun q : H × H => q.1 * q.2) ∘
            (extChartAt ((𝓡 m).prod (𝓡 m)) p).symm) =ᶠ[𝓝 (v₀, v₀)]
            (fun u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              P (eG (((p.1 * p.2 : H) : G)⁻¹ *
                (((ψ p.1).symm u.1 : G) * ((ψ p.2).symm u.2 : G))))) :=
          Filter.Eventually.of_forall fun u => by
            change P (eG (((p.1 * p.2)⁻¹ * ((ψ p.1).symm u.1 * (ψ p.2).symm u.2) : H) : G)) = _
            rfl
        refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
        have hmul_sm : ContMDiffAt
            𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞
            (fun u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
              ((p.1 * p.2 : H) : G)⁻¹ * (((ψ p.1).symm u.1 : G) * ((ψ p.2).symm u.2 : G)))
            (v₀, v₀) :=
          contMDiffAt_const.mul
            (((hψ_symm_smooth p.1).comp (v₀, v₀) contDiffAt_fst.contMDiffAt).mul
              ((hψ_symm_smooth p.2).comp (v₀, v₀) contDiffAt_snd.contMDiffAt))
        have hval1 : ((p.1 * p.2 : H) : G)⁻¹ *
            (((ψ p.1).symm v₀ : G) * ((ψ p.2).symm v₀ : G)) = 1 := by
          have h1' : (ψ p.1).symm v₀ = p.1 := by
            rw [← hψ_at_val p.1]; exact (ψ p.1).left_inv (chartH.mem_chart_source p.1)
          have h2' : (ψ p.2).symm v₀ = p.2 := by
            rw [← hψ_at_val p.2]; exact (ψ p.2).left_inv (chartH.mem_chart_source p.2)
          rw [h1', h2']
          exact inv_mul_cancel ((p.1 * p.2 : H) : G)
        have heG_at : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ eG
            (((p.1 * p.2 : H) : G)⁻¹ * (((ψ p.1).symm v₀ : G) * ((ψ p.2).symm v₀ : G))) := by
          rw [hval1]
          exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓡 n) (1 : G)) h1G
        exact P.contDiff.contDiffAt.comp (v₀, v₀) (heG_at.comp (v₀, v₀) hmul_sm).contDiffAt
      contMDiff_inv := by
        intro h
        exact hsmooth_to_H (fun x : H => x⁻¹) h (hιH_smooth h).inv }
  -- Define q : Circle × H →* G by q(z, h) = i(z) * h
  let q : Circle × H →* G :=
    { toFun := fun p => i p.1 * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p₁ p₂ => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        have hcomm : (p₁.2 : G) * i p₂.1 = i p₂.1 * (p₁.2 : G) :=
          (Subgroup.mem_center_iff.mp (hi_cent ⟨p₂.1, rfl⟩)) (p₁.2 : G)
        calc i p₁.1 * i p₂.1 * ((p₁.2 : G) * (p₂.2 : G))
            = i p₁.1 * (i p₂.1 * (p₁.2 : G)) * (p₂.2 : G) := by group
          _ = i p₁.1 * ((p₁.2 : G) * i p₂.1) * (p₂.2 : G) := by rw [hcomm]
          _ = i p₁.1 * (p₁.2 : G) * (i p₂.1 * (p₂.2 : G)) := by group }
  have hq_smooth : ContMDiff ((𝓡 1).prod (𝓡 m)) (𝓡 n) ∞ q :=
    (hi_smooth.comp contMDiff_fst).mul (hιH_smooth.comp contMDiff_snd)
  have hq_surj : Function.Surjective q := by
    intro g
    let z : Circle := Circle.exp (Complex.arg (χ g : ℂ) / (d : ℝ))
    have hzd : z ^ d = χ g := by
      apply Subtype.ext
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      calc ((z ^ d : Circle) : ℂ)
          = ((Circle.exp ((d : ℝ) * (Complex.arg (χ g : ℂ) / (d : ℝ))) : Circle) : ℂ) := by
            simp [z, Circle.coe_exp, ← Complex.exp_nat_mul]
        _ = ((Circle.exp (Complex.arg (χ g : ℂ)) : Circle) : ℂ) := by
            rw [mul_div_cancel₀ _ hd_ne]
        _ = (χ g : ℂ) := by rw [← circle_eq_exp_arg (χ g)]
    have hh_mem : i z⁻¹ * g ∈ χ.ker := by
      show χ (i z⁻¹ * g) = 1
      rw [map_mul, hχ_i, inv_pow, hzd, inv_mul_cancel]
    refine ⟨(z, ⟨i z⁻¹ * g, hh_mem⟩), ?_⟩
    change i z * (i z⁻¹ * g) = g
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hq_ker_inj : Function.Injective (fun z : q.ker => (z : Circle × H).1) := by
    rintro ⟨⟨z₁, h₁⟩, hz₁⟩ ⟨⟨z₂, h₂⟩, hz₂⟩ hEq
    dsimp only at hEq
    subst hEq
    apply Subtype.ext
    dsimp only
    have h1 : i z₁ * (h₁ : G) = 1 := hz₁
    have h2 : i z₁ * (h₂ : G) = 1 := hz₂
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (h1.trans h2.symm)))
  have hq_ker_fin : Finite q.ker := by
    let f_pow : q.ker → {z : Circle // z ^ d = 1} := fun w =>
      ⟨(w : Circle × H).1, by
        have hw : i (w : Circle × H).1 * ((w : Circle × H).2 : G) = 1 := w.2
        have hχw := congr_arg χ hw
        rw [map_mul, map_one, hχ_i, (w : Circle × H).2.2, mul_one] at hχw
        exact hχw⟩
    have hf_inj : Function.Injective f_pow := fun w₁ w₂ h =>
      hq_ker_inj (congr_arg Subtype.val h)
    have hfin_roots : Finite {z : Circle // z ^ d = 1} := by
      let toC : {z : Circle // z ^ d = 1} →
          {c : ℂ // c ∈ (Polynomial.X ^ d - Polynomial.C (1 : ℂ)).roots} :=
        fun z => ⟨z.1.val, by
          rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hd (1 : ℂ))]
          have hz : z.1.val ^ d = 1 := by
            have h := congr_arg Subtype.val z.2
            simpa using h
          simp [Polynomial.IsRoot, hz]⟩
      have htoC_inj : Function.Injective toC := fun a b h =>
        Subtype.ext (Subtype.ext (by simpa [toC] using congr_arg Subtype.val h))
      exact Finite.of_injective toC htoC_inj
    exact Finite.of_injective f_pow hf_inj
  have hq_inl : (q.comp (MonoidHom.inl Circle H)).range = i.range := by
    ext g
    simp [q]
  exact ⟨m, H, inferInstance, inferInstance, chartH, inferInstance, hLieH, inferInstance,
    q, hq_smooth, hq_surj, hq_ker_fin, hq_ker_inj, hq_inl⟩

end KernelSubmanifold

end OMA.P_mo_475824

theorem OMA.solution : type_of% @OMA.S_mo_475824.main := by
  intro n G _ _ _ _ _ _ _ i hi_smooth hi_inj hi_cent
  obtain ⟨χ, d, hd, hχ_smooth, hχ_i⟩ :=
    OMA.P_mo_475824.exists_smooth_nontrivial_char i hi_smooth hi_inj hi_cent
  exact OMA.P_mo_475824.exists_kernel_presentation i hi_smooth hi_inj hi_cent χ d hd hχ_smooth hχ_i
