import OMAStatements.S_mo_168769

-- Crux: For every F : SmoothFoliation 2 and p₀ : UnitSphere 2, if
-- F.Leaf (zeroSection 2 p₀) = Set.range (zeroSection 2), then there exists
-- V : UnitSphere 2 → Coordinates 3 with Continuous V, and for every
-- p : UnitSphere 2, V p ≠ 0 and ⟪(p : Coordinates 3), V p⟫ = 0.
-- The transverse derivatives of the foliation charts give locally constant
-- transitions for the tangent planes along the zero section.

open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace ComplexConjugate
open Set Filter Function Bundle OMA.S_mo_168769

noncomputable section

private abbrev I (n : ℕ) := 𝓘(ℝ, Coordinates n)
private abbrev J (n : ℕ) := (I n).prod (I n)
private abbrev K (n : ℕ) := 𝓘(ℝ, Coordinates n × Coordinates n)

private theorem zero_smooth (n : ℕ) :
    ContMDiff (I n) (J n) ∞ (zeroSection n) :=
  Bundle.contMDiff_zeroSection ℝ (TangentSpace (I n) : UnitSphere n → Type)

private theorem zero_deriv (n : ℕ) (p : UnitSphere n) (v : Coordinates n) :
    mfderiv (I n) (J n) (zeroSection n) p v = (v, 0) := by
  exact congrArg (fun y : TangentBundle (J n) (SphereTangentBundle n) => y.2)
    (TangentBundle.tangentMap_tangentBundle_pure (I := I n) (M := UnitSphere n) ⟨p, v⟩)

private theorem chart_diff {n : ℕ} (c : FoliationChart n) :
    c.chart.MDifferentiable (J n) (K n) :=
  ⟨c.smooth_chart.mdifferentiableOn (by simp), c.smooth_inverse.mdifferentiableOn (by simp)⟩

private theorem plaque_zero {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n}
    (hp : zeroSection n p ∈ c.chart.source) {u : Coordinates n}
    (hu : (u, (c.chart (zeroSection n p)).2) ∈ c.chart.target) :
    zeroSection n (c.chart.symm (u, (c.chart (zeroSection n p)).2)).proj =
      c.chart.symm (u, (c.chart (zeroSection n p)).2) := by
  have hbase : zeroSection n p ∈ F.Leaf (zeroSection n p₀) := by
    rw [hF]
    exact mem_range_self p
  have hpl : F.SamePlaque (zeroSection n p)
      (c.chart.symm (u, (c.chart (zeroSection n p)).2)) :=
    ⟨c, hc, hp, c.chart.map_target hu, by rw [c.chart.right_inv hu]⟩
  have hl : c.chart.symm (u, (c.chart (zeroSection n p)).2) ∈
      F.Leaf (zeroSection n p₀) :=
    Relation.EqvGen.trans _ _ _ hbase (Relation.EqvGen.rel _ _ hpl)
  rw [hF] at hl
  obtain ⟨q, hq⟩ := hl
  rw [← hq]
  rfl

private abbrev plaqueParam {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    Coordinates n → Coordinates n × Coordinates n :=
  fun u => (u, (c.chart (zeroSection n p)).2)

private theorem plaqueParam_smooth {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    ContMDiff (I n) (K n) ∞ (plaqueParam c p) := by
  apply ContDiff.contMDiff
  fun_prop

private theorem plaqueParam_deriv {n : ℕ} (c : FoliationChart n) (p : UnitSphere n)
    (u v : Coordinates n) :
    mfderiv (I n) (K n) (plaqueParam c p) u v = (v, 0) := by
  rw [mfderiv_eq_fderiv]
  have h := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk
    (hasFDerivAt_const (c.chart (zeroSection n p)).2 u)
  exact congrArg (fun L : Coordinates n →L[ℝ] Coordinates n × Coordinates n => L v) h.fderiv

private theorem proj_smooth (n : ℕ) :
    ContMDiff (J n) (I n) ∞ (Bundle.TotalSpace.proj : SphereTangentBundle n → UnitSphere n) :=
  Bundle.contMDiff_proj (F := Coordinates n) (E := TangentSpace (I n))

private abbrev plaqueBase {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    Coordinates n → UnitSphere n :=
  Bundle.TotalSpace.proj ∘ c.chart.symm ∘ plaqueParam c p

private theorem plaque_deriv {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n}
    (hp : zeroSection n p ∈ c.chart.source) (v : Coordinates n) :
    mfderiv (K n) (J n) c.chart.symm (c.chart (zeroSection n p)) (v, 0) =
      (mfderiv (I n) (I n) (plaqueBase c p) (c.chart (zeroSection n p)).1 v, 0) := by
  let q := c.chart (zeroSection n p)
  let g := c.chart.symm ∘ plaqueParam c p
  let b := plaqueBase c p
  have hqt : q ∈ c.chart.target := c.chart.map_source hp
  have hgval : g q.1 = zeroSection n p := c.chart.left_inv hp
  have hbval : b q.1 = p := congrArg Bundle.TotalSpace.proj hgval
  have hdpar : MDifferentiableAt (I n) (K n) (plaqueParam c p) q.1 :=
    ((plaqueParam_smooth c p).contMDiffAt).mdifferentiableAt (by simp)
  have hdinv := (chart_diff c).mdifferentiableAt_symm hqt
  have hdg : MDifferentiableAt (I n) (J n) g q.1 := hdinv.comp q.1 hdpar
  have hdb : MDifferentiableAt (I n) (I n) b q.1 :=
    ((proj_smooth n).contMDiffAt.mdifferentiableAt (by simp)).comp q.1 hdg
  have heq : zeroSection n ∘ b =ᶠ[𝓝 q.1] g := by
    have ht : ∀ᶠ u in 𝓝 q.1, plaqueParam c p u ∈ c.chart.target :=
      (plaqueParam_smooth c p).continuous.continuousAt (c.chart.open_target.mem_nhds hqt)
    filter_upwards [ht] with u hu
    exact plaque_zero hF hc hp hu
  have hz := (zero_smooth n).contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hh := mfderiv_comp_apply_of_eq q.1 hz hdb hbval v
  rw [heq.mfderiv_eq] at hh
  have hh' := mfderiv_comp_apply q.1 hdinv hdpar v
  have hpar := plaqueParam_deriv c p q.1 v
  change mfderiv (I n) (J n) g q.1 v =
    mfderiv (K n) (J n) c.chart.symm q (mfderiv (I n) (K n) (plaqueParam c p) q.1 v) at hh'
  exact (congrArg (fun w : Coordinates n × Coordinates n =>
      mfderiv (K n) (J n) c.chart.symm q w) hpar.symm).trans
    (hh'.symm.trans (hh.trans (zero_deriv n p _)))

-- The restriction of bundle projection to a plaque is locally onto the sphere.
private theorem plaqueBase_local {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n}
    (hp : zeroSection n p ∈ c.chart.source) :
    Filter.map (plaqueBase c p) (𝓝 (c.chart (zeroSection n p)).1) = 𝓝 p := by
  let q := c.chart (zeroSection n p)
  let b := plaqueBase c p
  let e := chartAt (Coordinates n) p
  have he : p ∈ e.source := mem_chart_source _ _
  have hb : b q.1 = p := congrArg Bundle.TotalSpace.proj (c.chart.left_inv hp)
  have hs : ContMDiffAt (I n) (I n) ∞ b q.1 := by
    apply (proj_smooth n).contMDiffAt.comp
    exact (c.smooth_inverse.contMDiffAt (c.chart.open_target.mem_nhds (c.chart.map_source hp))).comp
      q.1 (plaqueParam_smooth c p).contMDiffAt
  have hse : ContMDiffAt (I n) (I n) ∞ e (b q.1) := by
    rw [hb]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds he)
  have hcont : ContDiffAt ℝ ∞ (e ∘ b) q.1 := (hse.comp _ hs).contDiffAt
  have hb_inj : Injective (mfderiv (I n) (I n) b q.1) := by
    intro v w hvw
    have hvw' := (plaque_deriv hF hc hp v).trans
      ((congrArg (fun x : Coordinates n => (x, (0 : Coordinates n))) hvw).trans
        (plaque_deriv hF hc hp w).symm)
    exact congrArg Prod.fst ((chart_diff c).symm.mfderiv_injective
      (c.chart.map_source hp) hvw')
  have hsurj : Surjective (fderiv ℝ (e ∘ b) q.1) := by
    apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ (e ∘ b) q.1).toLinearMap)).mp
    change Injective (fderiv ℝ (e ∘ b) q.1)
    rw [← mfderiv_eq_fderiv, mfderiv_comp q.1 (hse.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    exact ((mdifferentiable_chart (I := I n) p).mfderiv_injective (by simpa only [hb] using he)).comp hb_inj
  have hmap : Filter.map (e ∘ b) (𝓝 q.1) = 𝓝 (e (b q.1)) :=
    (hcont.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)
  change Filter.map b (𝓝 q.1) = 𝓝 p
  rw [← e.symm_map_nhds_eq he, ← hb, ← hmap, Filter.map_map]
  apply Filter.map_congr
  have hs' : ∀ᶠ y in 𝓝 q.1, b y ∈ e.source :=
    hs.continuousAt (e.open_source.mem_nhds (hb ▸ he))
  filter_upwards [hs'] with y hy
  exact (e.left_inv hy).symm

private theorem transverse_locally_constant {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n}
    (hp : zeroSection n p ∈ c.chart.source) :
    ∀ᶠ y in 𝓝 p, (c.chart (zeroSection n y)).2 = (c.chart (zeroSection n p)).2 := by
  let q := c.chart (zeroSection n p)
  rw [← plaqueBase_local hF hc hp]
  change ∀ᶠ u in 𝓝 q.1, (c.chart (zeroSection n (plaqueBase c p u))).2 = q.2
  have ht : ∀ᶠ u in 𝓝 q.1, plaqueParam c p u ∈ c.chart.target :=
    (plaqueParam_smooth c p).continuous.continuousAt
      (c.chart.open_target.mem_nhds (c.chart.map_source hp))
  filter_upwards [ht] with u hu
  change (c.chart (zeroSection n (c.chart.symm (u, q.2)).proj)).2 = q.2
  rw [plaque_zero hF hc hp hu, c.chart.right_inv hu]

private abbrev coeSphere {n : ℕ} : UnitSphere n → Coordinates (n + 1) := Subtype.val

private def tangentInclusion {n : ℕ} (p : UnitSphere n) :
    TangentSpace (I n) p →L[ℝ] Coordinates (n + 1) :=
  mfderiv (I n) (I (n + 1)) coeSphere p

private def ambientVector {n : ℕ} (v : SphereTangentBundle n) : Coordinates (n + 1) :=
  tangentInclusion v.proj v.2

local instance coordinatesFact (n : ℕ) : Fact (Module.finrank ℝ (Coordinates (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem ambientVector_smooth (n : ℕ) :
    ContMDiff (J n) (I (n + 1)) ∞ (@ambientVector n) := by
  have h : ContMDiff (I n) (I (n + 1)) ∞ coeSphere := contMDiff_coe_sphere
  exact (contMDiff_snd_tangentBundle_modelSpace (Coordinates (n + 1)) (I (n + 1))).comp
    (h.contMDiff_tangentMap (by simp))

private abbrev fiberParam {n : ℕ} (p : UnitSphere n) (v : Coordinates n) : SphereTangentBundle n :=
  ⟨p, v⟩

private theorem fiberParam_chart {n : ℕ} (p : UnitSphere n) (u v : Coordinates n) :
    chartAt (ModelProd (Coordinates n) (Coordinates n)) (fiberParam p u) (fiberParam p v) =
      (chartAt (Coordinates n) p p, v) := by
  change chartAt (ModelProd (Coordinates n) (Coordinates n)) (fiberParam p u) (fiberParam p v) = _
  rw [TangentBundle.chartAt]
  change (chartAt (Coordinates n) p p,
    (tangentBundleCore (I n) (UnitSphere n)).coordChange
      (achart (Coordinates n) p) (achart (Coordinates n) p) p v) = _
  rw [(tangentBundleCore (I n) (UnitSphere n)).coordChange_self _ _
    (mem_achart_source _ _) _]

private theorem fiberParam_smooth {n : ℕ} (p : UnitSphere n) :
    ContMDiff (I n) (J n) ∞ (fiberParam p) := by
  intro v
  apply Bundle.contMDiffAt_totalSpace.2
  refine ⟨contMDiffAt_const, ?_⟩
  have h (w : Coordinates n) :
      (trivializationAt (Coordinates n) (TangentSpace (I n)) p (fiberParam p w)).2 = w :=
    congrArg Prod.snd (fiberParam_chart p v w)
  have he : (fun w : Coordinates n => (trivializationAt (Coordinates n) (TangentSpace (I n)) p (fiberParam p w)).2) = id := funext h
  rw [he]
  exact contMDiffAt_id

private theorem fiberParam_deriv {n : ℕ} (p : UnitSphere n) (v : Coordinates n) :
    mfderiv (I n) (J n) (fiberParam p) 0 v = (0, v) := by
  have hd := (fiberParam_smooth p).contMDiffAt (x := (0 : Coordinates n)) |>.mdifferentiableAt
    (by simp)
  rw [hd.mfderiv]
  have hfun : writtenInExtChartAt (I n) (J n) (0 : Coordinates n) (fiberParam p) =
      (fun u : Coordinates n => (chartAt (Coordinates n) p p, u)) := by
    funext u
    change (J n) (chartAt (ModelProd (Coordinates n) (Coordinates n)) (fiberParam p 0)
        (fiberParam p u)) = _
    exact fiberParam_chart p 0 u
  rw [hfun]
  simp only [modelWithCornersSelf_prod, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have h := (hasFDerivAt_const (chartAt (Coordinates n) p p) (0 : Coordinates n)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (0 : Coordinates n))
  exact congrArg (fun L : Coordinates n →L[ℝ] Coordinates n × Coordinates n => L v) h.fderiv

private theorem ambientVector_deriv {n : ℕ} (p : UnitSphere n)
    (u v : Coordinates n) :
    mfderiv (J n) (I (n + 1)) ambientVector (zeroSection n p) (u, v) =
      tangentInclusion p v := by
  have hd := (ambientVector_smooth n).contMDiffAt (x := zeroSection n p) |>.mdifferentiableAt
    (by simp)
  have hz := mfderiv_comp_apply p hd
    ((zero_smooth n).contMDiffAt.mdifferentiableAt (by simp)) u
  have hv := mfderiv_comp_apply (0 : Coordinates n) hd
    ((fiberParam_smooth p).contMDiffAt.mdifferentiableAt (by simp)) v
  have hzero : ambientVector ∘ zeroSection n = fun _ => (0 : Coordinates (n + 1)) := by
    funext x
    exact (tangentInclusion x).map_zero
  have hfib : ambientVector ∘ fiberParam p = tangentInclusion p := rfl
  change mfderiv (I n) (I (n + 1)) (ambientVector ∘ zeroSection n) p u =
    mfderiv (J n) (I (n + 1)) ambientVector (zeroSection n p)
      (mfderiv (I n) (J n) (zeroSection n) p u) at hz
  change mfderiv (I n) (I (n + 1)) (ambientVector ∘ fiberParam p) 0 v =
    mfderiv (J n) (I (n + 1)) ambientVector (zeroSection n p)
      (mfderiv (I n) (J n) (fiberParam p) 0 v) at hv
  rw [hzero, mfderiv_const, zero_deriv] at hz
  rw [hfib, fiberParam_deriv] at hv
  have hfv : mfderiv (I n) (I (n + 1)) (fun u : Coordinates n => tangentInclusion p u) 0 v = tangentInclusion p v := by
    exact congrArg (fun L : Coordinates n →L[ℝ] Coordinates (n + 1) => L v)
      (mfderiv_eq_fderiv.trans (tangentInclusion p).fderiv)
  change mfderiv (I n) (I (n + 1)) (fun u : Coordinates n => tangentInclusion p u) 0 v = _ at hv
  rw [hfv] at hv
  let L : Coordinates n × Coordinates n →L[ℝ] Coordinates (n + 1) :=
    mfderiv (J n) (I (n + 1)) ambientVector (zeroSection n p)
  change (0 : Coordinates (n + 1)) = L (u, 0) at hz
  change tangentInclusion p v = L (0, v) at hv
  change L (u, v) = tangentInclusion p v
  calc
    L (u, v) = L ((u, 0) + (0, v)) := congrArg L (by simp)
    _ = _ := by rw [L.map_add, ← hz, ← hv, zero_add]


private abbrev zeroChart {n : ℕ} (c : FoliationChart n) : UnitSphere n → Coordinates n × Coordinates n :=
  c.chart ∘ zeroSection n

private def chartBase {n : ℕ} (c : FoliationChart n) : Set (UnitSphere n) :=
  zeroSection n ⁻¹' c.chart.source

private theorem isOpen_chartBase {n : ℕ} (c : FoliationChart n) : IsOpen (chartBase c) :=
  c.chart.open_source.preimage (zero_smooth n).continuous

private theorem zeroChart_continuousOn {n : ℕ} (c : FoliationChart n) :
    ContinuousOn (zeroChart c) (chartBase c) :=
  c.chart.continuousOn.comp (zero_smooth n).continuous.continuousOn fun _ h => h

private abbrev frameFun {n : ℕ} (c : FoliationChart n) : Coordinates n × Coordinates n → Coordinates (n + 1) :=
  ambientVector ∘ c.chart.symm

private theorem frameFun_smooth {n : ℕ} (c : FoliationChart n) :
    ContDiffOn ℝ ∞ (frameFun c) c.chart.target :=
  ((ambientVector_smooth n).comp_contMDiffOn c.smooth_inverse).contDiffOn

-- The vertical derivative of the ambient tangent vector gives a frame.
private def localFrame {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    Coordinates n →L[ℝ] Coordinates (n + 1) :=
  (fderiv ℝ (frameFun c) (zeroChart c p)).comp (ContinuousLinearMap.inr ℝ _ _)

private def inverseJacobian {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    Coordinates n × Coordinates n →L[ℝ] Coordinates n × Coordinates n :=
  mfderiv (K n) (J n) c.chart.symm (zeroChart c p)

private theorem frame_deriv {n : ℕ} (c : FoliationChart n) {p : UnitSphere n}
    (hp : p ∈ chartBase c) (w : Coordinates n × Coordinates n) :
    fderiv ℝ (frameFun c) (zeroChart c p) w =
      tangentInclusion p (inverseJacobian c p w).2 := by
  let L : Coordinates n × Coordinates n →L[ℝ] Coordinates (n + 1) :=
    mfderiv (J n) (I (n + 1)) ambientVector (zeroSection n p)
  let M : Coordinates n × Coordinates n →L[ℝ] Coordinates (n + 1) :=
    mfderiv (K n) (I (n + 1)) (frameFun c) (zeroChart c p)
  have hA : MDifferentiableAt (J n) (I (n + 1)) ambientVector (zeroSection n p) :=
    (ambientVector_smooth n).contMDiffAt.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt (K n) (J n) c.chart.symm (zeroChart c p) :=
    (chart_diff c).mdifferentiableAt_symm (c.chart.map_source hp)
  have h : M w = L (inverseJacobian c p w) :=
    mfderiv_comp_apply_of_eq (zeroChart c p) hA hB (c.chart.left_inv hp) w
  have he : M = fderiv ℝ (frameFun c) (zeroChart c p) := mfderiv_eq_fderiv
  have hL (u v : Coordinates n) : L (u, v) = tangentInclusion p v :=
    ambientVector_deriv p u v
  calc
    _ = M w := congrArg (fun T : Coordinates n × Coordinates n →L[ℝ] Coordinates (n + 1) => T w) he.symm
    _ = L (inverseJacobian c p w) := h
    _ = _ := hL _ _

private theorem frame_horizontal {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n} (hp : p ∈ chartBase c)
    (u : Coordinates n) :
    fderiv ℝ (frameFun c) (zeroChart c p) (u, 0) = 0 := by
  have hz := congrArg (fun w : Coordinates n × Coordinates n => tangentInclusion p w.2)
    (plaque_deriv hF hc hp u)
  exact (frame_deriv c hp (u, 0)).trans (hz.trans (tangentInclusion p).map_zero)

private def inverseNormal {n : ℕ} (c : FoliationChart n) (p : UnitSphere n) :
    Coordinates n →L[ℝ] Coordinates n :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((inverseJacobian c p).comp (ContinuousLinearMap.inr ℝ _ _))

private theorem inverseNormal_surjective {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n} (hp : p ∈ chartBase c) :
    Surjective (inverseNormal c p) := by
  intro v
  let L := inverseJacobian c p
  have hs : Surjective L := ((chart_diff c).symm.mfderiv_bijective (c.chart.map_source hp)).2
  obtain ⟨⟨a, b⟩, hab⟩ := hs (0, v)
  refine ⟨b, ?_⟩
  have hz : (L (a, 0)).2 = 0 := congrArg Prod.snd (plaque_deriv hF hc hp a)
  change (L (0, b)).2 = v
  have h := congrArg Prod.snd (show L ((a, 0) + (0, b)) = (0, v) from
    (congrArg L (show (a, 0) + (0, b) = (a, b) by simp)).trans hab)
  rwa [L.map_add, Prod.snd_add, hz, zero_add] at h

private theorem frame_bijective_on_plane {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c : FoliationChart n} (hc : c ∈ F.atlas) {p : UnitSphere n} (hp : p ∈ chartBase c) :
    Injective (localFrame c p) ∧ (localFrame c p).range = (ℝ ∙ (p : Coordinates (n + 1)))ᗮ := by
  have hs := inverseNormal_surjective hF hc hp
  have hi : Injective (inverseNormal c p) :=
    (LinearMap.injective_iff_surjective (f := (inverseNormal c p).toLinearMap)).mpr hs
  have he (v : Coordinates n) : localFrame c p v = tangentInclusion p (inverseNormal c p v) :=
    frame_deriv c hp (0, v)
  refine ⟨?_, ?_⟩
  · intro u v huv
    apply hi
    exact mfderiv_coe_sphere_injective (n := n) p ((he u).symm.trans (huv.trans (he v)))
  · rw [← range_mfderiv_coe_sphere (n := n) p]
    change (localFrame c p).range = (tangentInclusion p).range
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨inverseNormal c p u, (he u).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := hs u
      exact ⟨w, (he w).trans (congrArg _ hw)⟩

private theorem localFrame_continuousOn {n : ℕ} (c : FoliationChart n) (v : Coordinates n) :
    ContinuousOn (fun p => localFrame c p v) (chartBase c) := by
  have h := (frameFun_smooth c).continuousOn_fderiv_of_isOpen c.chart.open_target (by simp)
  have hz := h.comp (zeroChart_continuousOn c) (fun _ hp => c.chart.map_source hp)
  exact hz.clm_apply continuousOn_const

-- On the leaf, the transverse argument of the change of coordinates is locally fixed.
private theorem locally_constant_frame_change {n : ℕ} {F : SmoothFoliation n} {p₀ : UnitSphere n}
    (hF : F.Leaf (zeroSection n p₀) = range (zeroSection n))
    {c d : FoliationChart n} (hc : c ∈ F.atlas) (hd : d ∈ F.atlas)
    {p : UnitSphere n} (hp : p ∈ chartBase c ∩ chartBase d) :
    ∃ D : Coordinates n →L[ℝ] Coordinates n,
      ∀ᶠ y in 𝓝 p, ∀ v : Coordinates n, localFrame c y v = localFrame d y (D v) := by
  let q := zeroChart c p
  obtain ⟨U, hU, hpU, hsub, hcompat⟩ := F.compatible c hc d hd _ hp
  have hU' : c.chart.symm ⁻¹' U ∩ c.chart.target ∈ 𝓝 q := Filter.inter_mem (
    (c.chart.continuousAt_symm (c.chart.map_source hp.1))
      (hU.mem_nhds ((c.chart.left_inv hp.1).symm ▸ hpU)))
      (c.chart.open_target.mem_nhds (c.chart.map_source hp.1))
  obtain ⟨s, t, hs, hqs, ht, hqt, hst⟩ := mem_nhds_prod_iff'.mp hU'
  let g := d.chart ∘ c.chart.symm
  let τ : Coordinates n → Coordinates n := fun z => (g (q.1, z)).2
  refine ⟨fderiv ℝ τ q.2, ?_⟩
  have hop := (isOpen_chartBase c).inter (isOpen_chartBase d)
  have hbox : ∀ᶠ y in 𝓝 p, zeroChart c y ∈ s ×ˢ t :=
    ((zeroChart_continuousOn c).continuousAt ((isOpen_chartBase c).mem_nhds hp.1))
      ((hs.prod ht).mem_nhds ⟨hqs, hqt⟩)
  filter_upwards [hop.mem_nhds hp, hbox, transverse_locally_constant hF hc hp.1] with y hy hybox hyt
  let r := zeroChart c y
  let r' := zeroChart d y
  have hyr : c.chart.symm r = zeroSection n y := c.chart.left_inv hy.1
  have hgr : g r = r' := congrArg d.chart hyr
  have hdiffG : DifferentiableAt ℝ g r := by
    apply MDifferentiableAt.differentiableAt
    exact ((chart_diff d).mdifferentiableAt hy.2).comp_of_eq r
      ((chart_diff c).mdifferentiableAt_symm (c.chart.map_source hy.1)) hyr
  have heq : frameFun c =ᶠ[𝓝 r] frameFun d ∘ g := by
    filter_upwards [(hs.prod ht).mem_nhds hybox] with z hz
    exact congrArg ambientVector (d.chart.left_inv (hsub (hst hz).1).2).symm
  have hchain := ((frameFun_smooth d).contDiffAt
    (d.chart.open_target.mem_nhds (d.chart.map_source hy.2))).differentiableAt (by simp)
  change DifferentiableAt ℝ (frameFun d) r' at hchain
  rw [← hgr] at hchain
  have hder := (hchain.hasFDerivAt.comp r hdiffG.hasFDerivAt).fderiv
  rw [← heq.fderiv_eq, hgr] at hder
  have hgτ : (fun z : Coordinates n => (g (r.1, z)).2) =ᶠ[𝓝 r.2] τ := by
    filter_upwards [ht.mem_nhds hybox.2] with z hz
    have hz₁ := hst (show (r.1, z) ∈ s ×ˢ t from ⟨hybox.1, hz⟩)
    have hz₂ := hst (show (q.1, z) ∈ s ×ˢ t from ⟨hqs, hz⟩)
    exact hcompat _ hz₁.1 _ hz₂.1 (by rw [c.chart.right_inv hz₁.2, c.chart.right_inv hz₂.2])
  intro v
  have hpv : HasFDerivAt (fun z : Coordinates n => (r.1, z))
      (ContinuousLinearMap.inr ℝ _ _) r.2 :=
    (hasFDerivAt_const r.1 r.2).prodMk (hasFDerivAt_id r.2)
  have hgv := ((ContinuousLinearMap.snd ℝ (Coordinates n) (Coordinates n)).hasFDerivAt.comp r
    hdiffG.hasFDerivAt).comp r.2 hpv
  have hdv : (fderiv ℝ g r (0, v)).2 = fderiv ℝ τ q.2 v := by
    change r.2 = q.2 at hyt
    rw [← hyt, ← hgτ.fderiv_eq]
    exact (congrArg (fun L : Coordinates n →L[ℝ] Coordinates n => L v) hgv.fderiv).symm
  have he := congrArg (fun L : Coordinates n × Coordinates n →L[ℝ] Coordinates (n + 1) =>
    L (0, v)) hder
  change localFrame c y v = fderiv ℝ (frameFun d) r' (fderiv ℝ g r (0, v)) at he
  rw [he]
  let w := fderiv ℝ g r (0, v)
  change fderiv ℝ (frameFun d) r' w = _
  let L := fderiv ℝ (frameFun d) r'
  change L w = localFrame d y (fderiv ℝ τ q.2 v)
  calc
    L w = L ((w.1, 0) + (0, w.2)) := congrArg L (by simp)
    _ = L (0, w.2) := by rw [L.map_add, frame_horizontal hF hd hy.2, zero_add]
    _ = _ := congrArg (localFrame d y) hdv

-- Lift over both punctured spheres and identify the lifts on their overlap.
private theorem covering_section_sphere {Y : Type*} [TopologicalSpace Y]
    {projection : Y → UnitSphere 2} (cov : IsCoveringMap projection) (surj : Surjective projection) :
    ∃ s : UnitSphere 2 → Y, Continuous s ∧ RightInverse s projection := by
  classical
  let a : UnitSphere 2 := ⟨EuclideanSpace.single 0 1, by
    simp [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]⟩
  let b : UnitSphere 2 := ⟨-(a : Coordinates 3), by
    simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using a.property⟩
  letI : Fact (Module.finrank ℝ (Coordinates (2 + 1)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hab : a ≠ b := by
    intro h
    have ha : (a : Coordinates 3) ≠ 0 := ne_zero_of_mem_unit_sphere a
    have h' : (a : Coordinates 3) = -(a : Coordinates 3) := congrArg Subtype.val h
    apply ha
    have htwo : (2 : ℝ) • (a : Coordinates 3) = 0 := by
      rw [two_smul]
      calc (a : Coordinates 3) + (a : Coordinates 3) = (a : Coordinates 3) + -(a : Coordinates 3) :=
            congrArg (fun x : Coordinates 3 => (a : Coordinates 3) + x) h'
           _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  let e (c : UnitSphere 2) := stereographic' 2 c
  have ht (c : UnitSphere 2) : (e c).target = univ := stereographic'_target c
  have hs (c : UnitSphere 2) : (e c).source = {c}ᶜ := stereographic'_source c
  have hcont (c : UnitSphere 2) : Continuous (e c).symm :=
    continuousOn_univ.mp (ht c ▸ (e c).continuousOn_symm)
  have hb : b ∈ (e a).source := by simpa [hs] using hab.symm
  have hr : 1 < Module.rank ℝ (Coordinates 2) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hinter : IsPathConnected ((e a).source ∩ (e b).source) := by
    have hpc := (isPathConnected_compl_singleton_of_one_lt_rank hr (e a b)).image (hcont a)
    convert hpc using 1
    ext x
    simp only [mem_image, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxb⟩
      refine ⟨e a x, ?_, (e a).left_inv hx⟩
      intro h
      exact (show x ≠ b by simpa [hs] using hxb) ((e a).injOn hx hb h)
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ (e a).target := by rw [ht a]; trivial
      refine ⟨(e a).map_target hyt, ?_⟩
      rw [hs, mem_compl_iff, mem_singleton_iff]
      intro h
      exact hy ((e a).right_inv hyt ▸ congrArg (e a) h)
  obtain ⟨p, hpa, hpb⟩ := hinter.nonempty
  obtain ⟨v, hv⟩ := surj p
  have localSection (c : UnitSphere 2) (hp : p ∈ (e c).source) :
      ∃ s : UnitSphere 2 → Y, ContinuousOn s (e c).source ∧
        s p = v ∧ EqOn (projection ∘ s) id (e c).source := by
    let f : C(Coordinates 2, UnitSphere 2) := ⟨(e c).symm, hcont c⟩
    have hf : projection v = f (e c p) := hv.trans ((e c).left_inv hp).symm
    obtain ⟨g, ⟨hgp, hg⟩, -⟩ := cov.existsUnique_continuousMap_lifts f (e c p) v hf
    refine ⟨g ∘ e c, g.continuous.comp_continuousOn (e c).continuousOn, hgp, ?_⟩
    intro x hx
    exact (congrFun hg (e c x)).trans ((e c).left_inv hx)
  obtain ⟨s, hsc, hsv, hsprojection⟩ := localSection a hpa
  obtain ⟨t, htc, htv, htprojection⟩ := localSection b hpb
  have heq : EqOn s t ((e a).source ∩ (e b).source) :=
    cov.eqOn_of_comp_eqOn hinter.isConnected.isPreconnected (hsc.mono inter_subset_left)
      (htc.mono inter_subset_right) (fun x hx => (hsprojection hx.1).trans (htprojection hx.2).symm)
      ⟨hpa, hpb⟩ (hsv.trans htv.symm)
  have hcover (x : UnitSphere 2) : x ∈ (e a).source ∨ x ∈ (e b).source := by
    by_contra h
    push_neg at h
    exact hab ((by simpa [hs] using h.1 : x = a).symm.trans (by simpa [hs] using h.2))
  let r := (e a).source.piecewise s t
  have hra : EqOn r s (e a).source := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hrb : EqOn r t (e b).source := by
    intro x hx
    by_cases h : x ∈ (e a).source
    · exact (hra h).trans (heq ⟨h, hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨r, ?_, fun x => ?_⟩
  · have hu : (e a).source ∪ (e b).source = univ := eq_univ_of_forall hcover
    rw [← continuousOn_univ, ← hu,
      continuousOn_union_iff_of_isOpen (e a).open_source (e b).open_source]
    exact ⟨hsc.congr hra, htc.congr hrb⟩
  · rcases hcover x with hx | hx
    · exact (congrArg projection (hra hx)).trans (hsprojection hx)
    · exact (congrArg projection (hrb hx)).trans (htprojection hx)

private def DiscreteVector := {v : Coordinates 2 // v ≠ 0}

private def DiscreteVector.vec (v : DiscreteVector) : Coordinates 2 := v.1

private theorem DiscreteVector.ne_zero (v : DiscreteVector) : v.vec ≠ 0 := v.2

private theorem DiscreteVector.ext {v w : DiscreteVector} (h : v.vec = w.vec) : v = w :=
  Subtype.ext h

local instance : TopologicalSpace DiscreteVector := ⊥
local instance : DiscreteTopology DiscreteVector := discreteTopology_bot _

private def sampleVector : DiscreteVector := ⟨EuclideanSpace.single 0 1, by
  intro h
  have he := congrArg (fun x : Coordinates 2 => x 0) h
  simpa using he⟩

-- Discrete nonzero frame coordinates define a covering with continuous vector evaluation.
private theorem field_from_flat_frames {ι : Type*}
    (U : ι → Set (UnitSphere 2)) (i₀ : UnitSphere 2 → ι)
    (hU : ∀ i, IsOpen (U i)) (hi₀ : ∀ p, p ∈ U (i₀ p))
    (L : ι → UnitSphere 2 → Coordinates 2 →L[ℝ] Coordinates 3)
    (hb : ∀ i p, p ∈ U i → Injective (L i p) ∧ (L i p).range = (ℝ ∙ (p : Coordinates 3))ᗮ)
    (hc : ∀ i v, ContinuousOn (fun p => L i p v) (U i))
    (hchange : ∀ i j p, p ∈ U i ∩ U j → ∃ D : Coordinates 2 →L[ℝ] Coordinates 2,
      ∀ᶠ y in 𝓝 p, ∀ v, L i y v = L j y (D v)) :
    ∃ V : UnitSphere 2 → Coordinates 3, Continuous V ∧
      ∀ p : UnitSphere 2, V p ≠ 0 ∧ ⟪(p : Coordinates 3), V p⟫ = 0 := by
  classical
  let changeCoord (i j : ι) (p : UnitSphere 2) (v : DiscreteVector) : DiscreteVector :=
    if h : ∃ w : DiscreteVector, L j p w.vec = L i p v.vec then h.choose else v
  have hchangeCoord {i j p} (hp : p ∈ U i ∩ U j) (v : DiscreteVector) :
      L j p (changeCoord i j p v).vec = L i p v.vec := by
    have hr : L i p v.vec ∈ (L j p).range := by
      rw [(hb j p hp.2).2, ← (hb i p hp.1).2]
      exact ⟨v.vec, rfl⟩
    obtain ⟨w, hw⟩ := hr
    have hw₀ : w ≠ 0 := by
      intro h
      rw [h, map_zero] at hw
      exact v.ne_zero ((hb i p hp.1).1 (hw.symm.trans (L i p).map_zero.symm))
    have he : ∃ w : DiscreteVector, L j p w.vec = L i p v.vec := ⟨⟨w, hw₀⟩, hw⟩
    exact (show L j p (changeCoord i j p v).vec = _ by simpa only [changeCoord, dif_pos he] using he.choose_spec)
  have hchangeLoc {i j p} (hp : p ∈ U i ∩ U j) (v : DiscreteVector) :
      ∀ᶠ y in 𝓝 p, changeCoord i j y v = changeCoord i j p v := by
    obtain ⟨D, hD⟩ := hchange i j p hp
    have hDp := Filter.Eventually.self_of_nhds hD v.vec
    have hpD : (changeCoord i j p v).vec = D v.vec :=
      (hb j p hp.2).1 ((hchangeCoord hp v).trans hDp)
    filter_upwards [((hU i).inter (hU j)).mem_nhds hp, hD] with y hy hyD
    apply DiscreteVector.ext
    exact (hb j y hy.2).1 ((hchangeCoord hy v).trans ((hyD v.vec).trans (congrArg _ hpD.symm)))
  let Z : FiberBundleCore ι (UnitSphere 2) DiscreteVector :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := i₀
      mem_baseSet_at := hi₀
      coordChange := changeCoord
      coordChange_self := fun i p hp v => DiscreteVector.ext
        ((hb i p hp).1 (hchangeCoord ⟨hp, hp⟩ v))
      continuousOn_coordChange := by
        intro i j x hx
        apply ContinuousAt.continuousWithinAt
        have h₂ : ∀ᶠ y : UnitSphere 2 × DiscreteVector in 𝓝 x, y.2 = x.2 :=
          continuous_snd.continuousAt ((isOpen_discrete {x.2}).mem_nhds (mem_singleton _))
        have h₁ : ∀ᶠ y : UnitSphere 2 × DiscreteVector in 𝓝 x,
            changeCoord i j y.1 x.2 = changeCoord i j x.1 x.2 :=
          continuous_fst.continuousAt.eventually (hchangeLoc hx.1 x.2)
        apply continuousAt_const.congr
        filter_upwards [h₁, h₂] with y hy₁ hy₂
        rw [hy₂, hy₁]
      coordChange_comp := by
        intro i j k p hp v
        apply DiscreteVector.ext
        apply (hb k p hp.2).1
        rw [hchangeCoord ⟨hp.1.2, hp.2⟩, hchangeCoord hp.1, hchangeCoord ⟨hp.1.1, hp.2⟩] }
  let projection : Z.TotalSpace → UnitSphere 2 := Bundle.TotalSpace.proj
  have hcov : IsCoveringMap projection := FiberBundle.isCoveringMap (F := DiscreteVector) (E := Z.Fiber)
  obtain ⟨s, hs, hsprojection⟩ := covering_section_sphere hcov (fun p => ⟨⟨p, sampleVector⟩, rfl⟩)
  let eval (v : Z.TotalSpace) : Coordinates 3 := L (i₀ v.proj) v.proj v.2.vec
  have heval : Continuous eval := by
    rw [continuous_iff_continuousAt]
    intro x
    let i := i₀ x.proj
    let e := Z.localTriv i
    have hx : x ∈ e.source := hi₀ x.proj
    have he : ContinuousAt e x := e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
    have hv : ∀ᶠ y in 𝓝 x, (e y).2 = (e x).2 :=
      he.snd ((isOpen_discrete {(e x).2}).mem_nhds (mem_singleton _))
    have hcont : ContinuousAt (fun y : Z.TotalSpace => L i y.proj (e x).2.vec) x :=
      ((hc i _).continuousAt ((hU i).mem_nhds (hi₀ x.proj))).comp
        (FiberBundle.continuous_proj (F := DiscreteVector) (E := Z.Fiber)).continuousAt
    apply hcont.congr
    filter_upwards [e.open_source.mem_nhds hx, hv] with y hy hyv
    have hy' : y.proj ∈ U i := hy
    have hf := hchangeCoord ⟨hi₀ y.proj, hy'⟩ (show DiscreteVector from y.2)
    change L i y.proj (e y).2.vec = eval y at hf
    exact (congrArg (fun w : DiscreteVector => L i y.proj w.vec) hyv.symm).trans hf
  refine ⟨eval ∘ s, heval.comp hs, fun p => ?_⟩
  let x := s p
  have hx : x.proj = p := hsprojection p
  have hbx := hb (i₀ x.proj) x.proj (hi₀ x.proj)
  have hn : eval x ≠ 0 := fun h => x.2.ne_zero (hbx.1 (h.trans (L _ _).map_zero.symm))
  have hr : eval x ∈ (ℝ ∙ (x.proj : Coordinates 3))ᗮ := by
    rw [← hbx.2]
    exact ⟨x.2.vec, rfl⟩
  rw [hx] at hr
  exact ⟨hn, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hr⟩

private theorem field_from_foliation {F : SmoothFoliation 2} {p₀ : UnitSphere 2}
    (hF : F.Leaf (zeroSection 2 p₀) = range (zeroSection 2)) :
    ∃ V : UnitSphere 2 → Coordinates 3, Continuous V ∧
      ∀ p : UnitSphere 2, V p ≠ 0 ∧ ⟪(p : Coordinates 3), V p⟫ = 0 := by
  classical
  let i₀ (p : UnitSphere 2) : ↥F.atlas :=
    ⟨(F.covers (zeroSection 2 p)).choose, (F.covers (zeroSection 2 p)).choose_spec.1⟩
  exact field_from_flat_frames (fun i : ↥F.atlas => chartBase i.1) i₀
    (fun i => isOpen_chartBase i.1) (fun p => (F.covers (zeroSection 2 p)).choose_spec.2)
    (fun i => localFrame i.1) (fun i _ hp => frame_bijective_on_plane hF i.2 hp)
    (fun i => localFrame_continuousOn i.1)
    (fun i j _ hp => locally_constant_frame_change hF i.2 j.2 hp)

private def stereoCoord (s : ℝ) (z : ℂ) : Coordinates 3 :=
  WithLp.toLp 2 ![2 * z.re / (1 + Complex.normSq z),
    2 * z.im / (1 + Complex.normSq z), s * (1 - Complex.normSq z) / (1 + Complex.normSq z)]

private theorem stereoCoord_apply (s : ℝ) (z : ℂ) :
    stereoCoord s z 0 = 2 * z.re / (1 + Complex.normSq z) ∧
    stereoCoord s z 1 = 2 * z.im / (1 + Complex.normSq z) ∧
    stereoCoord s z 2 = s * (1 - Complex.normSq z) / (1 + Complex.normSq z) :=
  ⟨rfl, rfl, rfl⟩

private theorem stereoCoord_mem (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :
    stereoCoord s z ∈ Metric.sphere 0 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨h₀, h₁, h₂⟩ := stereoCoord_apply s z
  rw [h₀, h₁, h₂]
  have hn := Complex.normSq_nonneg z
  have hn' : 1 + Complex.normSq z ≠ 0 := by linarith
  field_simp
  rw [hs]
  rw [Complex.normSq_apply]
  ring

private def stereoPoint (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : UnitSphere 2 :=
  ⟨stereoCoord s z, stereoCoord_mem s hs z⟩

private theorem stereoPoint_continuous (s : ℝ) (hs : s ^ 2 = 1) :
    Continuous (stereoPoint s hs) := by
  apply Continuous.subtype_mk
  unfold stereoCoord
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h : ∀ z : ℂ, 1 + Complex.normSq z ≠ 0 :=
    fun z => by have := Complex.normSq_nonneg z; linarith
  fin_cases i
  · exact (continuous_const.mul Complex.continuous_re).div
      (continuous_const.add Complex.continuous_normSq) h
  · exact (continuous_const.mul Complex.continuous_im).div
      (continuous_const.add Complex.continuous_normSq) h
  · exact (continuous_const.mul (continuous_const.sub Complex.continuous_normSq)).div
      (continuous_const.add Complex.continuous_normSq) h

private def planeCoord (v : Coordinates 3) : ℂ := ⟨v 0, v 1⟩

private theorem planeCoord_continuous : Continuous planeCoord :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))

private def patchField (V : UnitSphere 2 → Coordinates 3) (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : ℂ :=
  let v := V (stereoPoint s hs z)
  planeCoord v - ((s * v 2 : ℝ) : ℂ) * z

private theorem patchField_continuous (V : UnitSphere 2 → Coordinates 3) (hV : Continuous V)
    (s : ℝ) (hs : s ^ 2 = 1) : Continuous (patchField V s hs) :=
  (planeCoord_continuous.comp (hV.comp (stereoPoint_continuous s hs))).sub
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) 2).comp (hV.comp (stereoPoint_continuous s hs))))).mul continuous_id)

private theorem dot_coords (x v : Coordinates 3) :
    ⟪x, v⟫ = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

private theorem patchField_ne_zero (V : UnitSphere 2 → Coordinates 3)
    (hV : ∀ p : UnitSphere 2, V p ≠ 0 ∧ ⟪(p : Coordinates 3), V p⟫ = 0)
    (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : patchField V s hs z ≠ 0 := by
  let p := stereoPoint s hs z
  let v := V p
  intro hh
  change planeCoord v - ((s * v 2 : ℝ) : ℂ) * z = 0 at hh
  have he := sub_eq_zero.mp hh
  have h₀ : v 0 = s * v 2 * z.re := by
    simpa [planeCoord, Complex.mul_re] using congrArg Complex.re he
  have h₁ : v 1 = s * v 2 * z.im := by
    simpa [planeCoord, Complex.mul_im] using congrArg Complex.im he
  have ho := (hV p).2
  change ⟪stereoCoord s z, v⟫ = 0 at ho
  rw [dot_coords] at ho
  obtain ⟨hₓ, hᵧ, hₜ⟩ := stereoCoord_apply s z
  rw [hₓ, hᵧ, hₜ, h₀, h₁] at ho
  have hn := Complex.normSq_nonneg z
  have hn' : 1 + Complex.normSq z ≠ 0 := by linarith
  field_simp at ho
  rw [Complex.normSq_apply] at ho
  have h₂ : v 2 = 0 := by
    have hs0 : s ≠ 0 := fun he => by norm_num [he] at hs
    have hh : s * v 2 * (1 + (z.re * z.re + z.im * z.im)) = 0 := by
      linear_combination ho
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (by simpa [Complex.normSq_apply] using hn'))).resolve_left hs0
  apply (hV p).1
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa [h₂] using h₀
  · simpa [h₂] using h₁
  · exact h₂

private theorem stereoPoint_equator (z : Circle) :
    stereoPoint (-1) (by norm_num) z = stereoPoint 1 (by norm_num) z := by
  have hz : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  obtain ⟨h₀, h₁, h₂⟩ := stereoCoord_apply 1 (z : ℂ)
  obtain ⟨k₀, k₁, k₂⟩ := stereoCoord_apply (-1) (z : ℂ)
  change stereoCoord (-1) z i = stereoCoord 1 z i
  fin_cases i
  · exact k₀.trans h₀.symm
  · exact k₁.trans h₁.symm
  · change stereoCoord (-1) (z : ℂ) 2 = stereoCoord 1 (z : ℂ) 2
    rw [k₂, h₂, hz]
    norm_num

private theorem patchField_equator (V : UnitSphere 2 → Coordinates 3)
    (hV : ∀ p : UnitSphere 2, V p ≠ 0 ∧ ⟪(p : Coordinates 3), V p⟫ = 0)
    (z : Circle) :
    patchField V 1 (by norm_num) z * patchField V (-1) (by norm_num) z =
      -(z : ℂ) ^ 2 * Complex.normSq (patchField V 1 (by norm_num) z) := by
  let p := stereoPoint 1 (by norm_num) z
  let v := V p
  let w := planeCoord v
  have hz : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hd := (hV p).2
  change ⟪stereoCoord 1 (z : ℂ), v⟫ = 0 at hd
  obtain ⟨h₀, h₁, h₂⟩ := stereoCoord_apply 1 (z : ℂ)
  rw [dot_coords, h₀, h₁, h₂, hz] at hd
  have hol : w * conj (z : ℂ) + conj w * (z : ℂ) = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.zero_re, w, planeCoord]
      linarith [hd]
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.zero_im]
      ring
  have hz' : (z : ℂ) * conj (z : ℂ) = 1 := by rw [Complex.mul_conj, hz]; norm_num
  have hw : w + (z : ℂ) ^ 2 * conj w = 0 := by
    calc
      _ = (w * conj (z : ℂ) + conj w * (z : ℂ)) * (z : ℂ) := by
        linear_combination -w * hz'
      _ = 0 := by rw [hol, zero_mul]
  have hm : w + (v 2 : ℂ) * (z : ℂ) =
      -(z : ℂ) ^ 2 * conj (w - (v 2 : ℂ) * (z : ℂ)) := by
    rw [map_sub, map_mul, Complex.conj_ofReal]
    linear_combination hw - (v 2 : ℂ) * (z : ℂ) * hz'
  have hplus : patchField V 1 (by norm_num) z = w - (v 2 : ℂ) * (z : ℂ) := by
    simp [patchField, p, v, w]
  have hminus : patchField V (-1) (by norm_num) z = w + (v 2 : ℂ) * (z : ℂ) := by
    simp [patchField, stereoPoint_equator z, p, v, w]
  rw [hminus, hm, hplus, ← Complex.mul_conj]
  ring

private theorem logarithm_lift (g : ℂ → ℂ) (hg : Continuous g) (hn : ∀ z, g z ≠ 0) :
    ∃ L : C(ℂ, ℂ), ∀ z, Complex.exp (L z) = g z := by
  let f : C(ℂ, {z : ℂ // z ≠ 0}) := ⟨fun z => ⟨g z, hn z⟩, hg.subtype_mk hn⟩
  have h : (⟨Complex.exp (Complex.log (g 0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = f 0 :=
    Subtype.ext (Complex.exp_log (hn 0))
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f 0 (Complex.log (g 0)) h
  exact ⟨L, fun z => congrArg Subtype.val (congrFun hL z)⟩

-- At the equator the two planar fields have a product of winding number two.
private theorem no_tangent_field (V : UnitSphere 2 → Coordinates 3) (hV : Continuous V)
    (ht : ∀ p : UnitSphere 2, V p ≠ 0 ∧ ⟪(p : Coordinates 3), V p⟫ = 0) :
    False := by
  let g := patchField V 1 (by norm_num)
  let h := patchField V (-1) (by norm_num)
  obtain ⟨L, hL⟩ := logarithm_lift g (patchField_continuous V hV 1 _) (patchField_ne_zero V ht 1 _)
  obtain ⟨M, hM⟩ := logarithm_lift h (patchField_continuous V hV (-1) _) (patchField_ne_zero V ht (-1) _)
  let z (t : ℝ) : ℂ := Circle.exp t
  let B (t : ℝ) : ℝ := Complex.normSq (g (z t))
  have hB (t : ℝ) : 0 < B t := Complex.normSq_pos.mpr (patchField_ne_zero V ht 1 _ (z t))
  have hz : Continuous z := continuous_subtype_val.comp Circle.exp.continuous
  have hBc : Continuous B :=
    Complex.continuous_normSq.comp ((patchField_continuous V hV 1 _).comp hz)
  let A (t : ℝ) : ℂ := L (z t) + M (z t) - (2 * (t : ℂ) * Complex.I) - (Real.log (B t) : ℂ)
  have hA : Continuous A :=
    (((L.continuous.comp hz).add (M.continuous.comp hz)).sub
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).sub
      (Complex.continuous_ofReal.comp (hBc.log (fun t => (hB t).ne')))
  have hExp (t : ℝ) : Complex.exp (A t) = -1 := by
    have hz2 : Complex.exp (2 * (t : ℂ) * Complex.I) = z t ^ 2 := by
      rw [show 2 * (t : ℂ) * Complex.I = (t : ℂ) * Complex.I + (t : ℂ) * Complex.I by ring,
        Complex.exp_add, pow_two]
      rfl
    have hx : Complex.exp (Real.log (B t) : ℂ) = (B t : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (hB t)]
    have hh : g (z t) * h (z t) = -(z t) ^ 2 * (B t : ℂ) := patchField_equator V ht (Circle.exp t)
    have hz0 : z t ≠ 0 := Circle.coe_ne_zero _
    have hB0 : (B t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hB t).ne'
    dsimp only [A]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, hL, hM, hz2, hx, hh]
    field_simp
  have heq (t u : ℝ) :
      (⟨Complex.exp (A t), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) =
        ⟨Complex.exp (A u), Complex.exp_ne_zero _⟩ := Subtype.ext ((hExp t).trans (hExp u).symm)
  have hc := Complex.isCoveringMap_exp.const_of_comp hA heq 0 (2 * Real.pi)
  have hzEq : z (2 * Real.pi) = z 0 := by simp [z]
  have hBEq : B (2 * Real.pi) = B 0 := congrArg (fun x : ℂ => Complex.normSq (g x)) hzEq
  dsimp only [A] at hc
  rw [hzEq, hBEq] at hc
  have hi := congrArg Complex.im hc
  simp [Complex.mul_im] at hi
  linarith [Real.pi_pos]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168769.main) := by
  intro h
  obtain ⟨F, p, hp⟩ := h 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨V, hV, ht⟩ := field_from_foliation hp
  exact no_tangent_field V hV ht
