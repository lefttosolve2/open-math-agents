import OMAStatements.S_mo_435410

open scoped Manifold ContDiff Topology
open Set Filter
noncomputable section
namespace Band

abbrev E := EuclideanSpace ℝ (Fin 2)

-- The open Möbius strip is the quotient by the glide (x,y) ↦ (x+1,-y).
abbrev G := Multiplicative ℤ

def pt (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

@[simp] lemma pt₀ (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt₁ (x y : ℝ) : pt x y 1 = y := rfl

lemma exy {u v : E} (h : u 0 = v 0) (k : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h
  · exact k

def ε (a : G) : ℝ := (-1 : ℝ) ^ a.toAdd

lemma ε_mul (a b : G) : ε (a*b) = ε a * ε b := by
  simp [ε, zpow_add₀]

def D (a : G) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => pt (u 0) (ε a * u 1)
    map_add' := by intro u v; apply exy <;> simp [mul_add]
    map_smul' := by intro r u; apply exy <;> simp [mul_left_comm] }

@[simp] lemma D₀ (a : G) (u : E) : D a u 0 = u 0 := rfl
@[simp] lemma D₁ (a : G) (u : E) : D a u 1 = ε a * u 1 := rfl

local instance sm : SMul G E := ⟨fun a u => D a u + pt (a.toAdd : ℝ) 0⟩

@[simp] lemma act₀ (a : G) (u : E) : (a • u) 0 = u 0 + a.toAdd := rfl

@[simp] lemma act₁ (a : G) (u : E) : (a • u) 1 = ε a * u 1 := by
  change ε a * u 1 + 0 = _
  rw [add_zero]

local instance act : MulAction G E where
  one_smul u := by apply exy <;> simp [ε]
  mul_smul a b u := by apply exy <;> simp [ε_mul] <;> ring

lemma smoothAct (a : G) : ContDiff ℝ ∞ (fun u : E => a • u) :=
  (D a).contDiff.add contDiff_const

local instance : ContinuousConstSMul G E := ⟨fun a => (smoothAct a).continuous⟩

local instance : IsCancelSMul G E := by
  constructor
  intro a b x h
  have e := congrArg (fun u : E => u 0) h
  simp at e
  exact e

lemma cx : Continuous (fun x : E => x 0) := (EuclideanSpace.proj 0).continuous

local instance : ProperlyDiscontinuousSMul G E := by
  constructor
  intro K L hK hL
  obtain ⟨a, ha⟩ := hK.bddBelow_image cx.continuousOn
  obtain ⟨b, hb⟩ := hK.bddAbove_image cx.continuousOn
  obtain ⟨c, hc⟩ := hL.bddBelow_image cx.continuousOn
  obtain ⟨d, hd⟩ := hL.bddAbove_image cx.continuousOn
  apply (((finite_Icc ⌈c - b⌉ ⌊d - a⌋).image (Multiplicative.ofAdd : ℤ → G))).subset
  rintro g ⟨_, ⟨x, hx, rfl⟩, hy⟩
  refine ⟨g.toAdd, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, rfl⟩
  · have e : c ≤ (g • x) 0 := hc (mem_image_of_mem _ hy)
    rw [act₀] at e
    have f : x 0 ≤ b := hb (mem_image_of_mem _ hx)
    linarith
  · have e : (g • x) 0 ≤ d := hd (mem_image_of_mem _ hy)
    rw [act₀] at e
    have f : a ≤ x 0 := ha (mem_image_of_mem _ hx)
    linarith

abbrev M := Quotient (MulAction.orbitRel G E)

def q : E → M := Quotient.mk _

lemma loc : IsLocalHomeomorph q :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)).isCoveringMap.isLocalHomeomorph

local instance : SecondCountableTopology M :=
  TopologicalSpace.Quotient.secondCountableTopology loc.isOpenMap

lemma onto : Function.Surjective q := Quotient.mk_surjective

lemma same {u v : E} (h : q u = q v) : ∃ a : G, a • v = u := Quotient.exact h

lemma orbit (a : G) (v : E) : q (a • v) = q v := Quotient.sound ⟨a, rfl⟩

lemma hasChart (y : M) : ∃ e : OpenPartialHomeomorph M E, y ∈ e.source ∧
    ∀ x ∈ e.target, e.symm x = q x := by
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨e, hx, he⟩ := loc x
  exact ⟨e.symm, by rw [he]; exact e.map_source hx, fun z _ => congrFun he.symm z⟩

local instance charts : ChartedSpace E M where
  atlas := {e | ∀ x ∈ e.target, e.symm x = q x}
  chartAt y := (hasChart y).choose
  mem_chart_source y := (hasChart y).choose_spec.1
  chart_mem_atlas y := (hasChart y).choose_spec.2

lemma inv {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {x : E}
    (hx : x ∈ e.target) : e.symm x = q x := he x hx

lemma sec {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : M}
    (hy : y ∈ e.source) : q (e y) = y := by
  rw [← inv he (e.map_source hy), e.left_inv hy]

-- Each local section composed with q agrees locally with a single deck transformation.
lemma branch {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {u : E} (hu : q u ∈ e.source) {a : G} (ha : a • u = e (q u)) :
    ∀ᶠ v in 𝓝 u, e (q v) = a • v := by
  have ht : a • u ∈ e.target := ha.symm ▸ e.map_source hu
  filter_upwards [(smoothAct a).continuous.continuousAt.eventually (e.open_target.eventually_mem ht)]
    with v hv
  have h := e.right_inv hv
  rw [inv he hv, orbit] at h
  exact h

lemma smoothBranch {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M)
    {u : E} (hu : q u ∈ e.source) : ContDiffAt ℝ ∞ (fun v => e (q v)) u := by
  obtain ⟨a, ha⟩ := same (sec he hu)
  exact (smoothAct a).contDiffAt.congr_of_eventuallyEq (branch he hu ha)

local instance manifold : IsManifold (𝓡 2) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e f he hf x hx
  have h : x ∈ e.target ∧ e.symm x ∈ f.source := hx.1
  have h' := h.2
  rw [inv he h.1] at h'
  apply ContDiffAt.contDiffWithinAt
  apply (smoothBranch hf h').congr_of_eventuallyEq
  filter_upwards [e.open_target.eventually_mem h.1] with v hv
  exact congrArg f (inv he hv)

-- Add the base coordinates and multiply the fiber coordinates.
def op (u v : E) := pt (u 0 + v 0) (u 1 * v 1)

lemma smoothOp : ContDiff ℝ ∞ (fun p : E × E => op p.1 p.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff.comp contDiff_fst).add
      ((EuclideanSpace.proj 0 : E →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  · exact ((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul
      ((EuclideanSpace.proj 1 : E →L[ℝ] ℝ).contDiff.comp contDiff_snd)

local instance mult : Mul M where
  mul x y := Quotient.liftOn₂ x y (fun u v => q (op u v)) (by
    rintro u v u' v' ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [show op (a • u') (b • v') = (a*b) • op u' v' by
      apply exy <;> simp [op, ε_mul] <;> ring, orbit])

lemma mul_q (u v : E) : q u * q v = q (op u v) := rfl

local instance mon : Monoid M where
  one := q (pt 0 1)
  mul_assoc x y z := by
    obtain ⟨u, rfl⟩ := onto x
    obtain ⟨v, rfl⟩ := onto y
    obtain ⟨w, rfl⟩ := onto z
    simp only [mul_q]
    congr 1
    apply exy <;> simp [op, add_assoc, mul_assoc]
  one_mul x := by
    obtain ⟨u, rfl⟩ := onto x
    change q (op (pt 0 1) u) = q u
    congr 1
    apply exy <;> simp [op]
  mul_one x := by
    obtain ⟨u, rfl⟩ := onto x
    change q (op u (pt 0 1)) = q u
    congr 1
    apply exy <;> simp [op]

lemma smoothQ : ContMDiff (𝓡 2) (𝓡 2) ∞ q := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨loc.continuous.continuousAt, ?_⟩
  exact (smoothBranch (chart_mem_atlas E (q x)) (mem_chart_source E (q x))).contDiffWithinAt

lemma smoothChart (x : M) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt E x) x :=
  contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))

local instance smoothMon : ContMDiffMul (𝓡 2) ∞ M := by
  constructor
  intro p
  have h : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E × E) ∞
      (fun z : M × M => (chartAt E p.1 z.1, chartAt E p.2 z.2)) p :=
    ((smoothChart p.1).comp p contMDiffAt_fst).prodMk_space
      ((smoothChart p.2).comp p contMDiffAt_snd)
  apply ((smoothQ.comp smoothOp.contMDiff).contMDiffAt.comp p h).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually
    ((chartAt E p.1).open_source.eventually_mem (mem_chart_source E p.1)),
    continuousAt_snd.eventually
    ((chartAt E p.2).open_source.eventually_mem (mem_chart_source E p.2))] with z hz hz'
  change z.1 * z.2 = q (op (chartAt E p.1 z.1) (chartAt E p.2 z.2))
  rw [← mul_q, sec (chart_mem_atlas E p.1) hz, sec (chart_mem_atlas E p.2) hz']

def rep (y : M) := chartAt E y y

lemma rep_q (y : M) : q (rep y) = y :=
  sec (chart_mem_atlas E y) (mem_chart_source E y)

-- The deck transformation taking the preferred chart representative to v.
def g (v : E) : G := (same (show q v = q (rep (q v)) from (rep_q _).symm)).choose

lemma g_spec (v : E) : g v • rep (q v) = v :=
  (same (show q v = q (rep (q v)) from (rep_q _).symm)).choose_spec

lemma g_act (a : G) (v : E) : g (a • v) = a * g v := by
  have h : g (a • v) • rep (q (a • v)) = (a * g v) • rep (q (a • v)) := by
    rw [g_spec, orbit, mul_smul, g_spec]
  have e := congrArg (fun x : E => x 0) h
  simp only [act₀, add_right_inj, Int.cast_inj] at e
  exact congrArg Multiplicative.ofAdd e

lemma D_mul (a b : G) (w : E) : D (a * b) w = D a (D b w) := by
  apply exy <;> simp [ε_mul, mul_assoc]

lemma D_cancel (a : G) (w : E) : D a⁻¹ (D a w) = w := by
  rw [← D_mul, inv_mul_cancel]
  apply exy <;> simp [ε]

-- The derivative of a chart transition is the linear part of the corresponding glide.
lemma changeD (y z : M) (hy : y ∈ (chartAt E z).source)
    (a : G) (ha : a • rep y = chartAt E z y) :
    tangentCoordChange (𝓡 2) y z y = D a := by
  have h : HasFDerivWithinAt (fun w : E => chartAt E z ((chartAt E y).symm w))
      (tangentCoordChange (𝓡 2) y z y) (range (id : E → E)) (rep y) :=
    hasFDerivWithinAt_tangentCoordChange (I := 𝓡 2) (x := y) (y := z) (z := y)
      (by rw [extChartAt_source, extChartAt_source]; exact ⟨mem_chart_source E y, hy⟩)
  rw [range_id] at h
  apply (h.hasFDerivAt univ_mem).unique
  have hd : HasFDerivAt (fun w : E => a • w) (D a) (rep y) :=
    (D a).hasFDerivAt.add_const _
  apply hd.congr_of_eventuallyEq
  have h' := branch (chart_mem_atlas E z) (u := rep y) (a := a)
    (by rw [rep_q]; exact hy) (by rw [rep_q]; exact ha)
  filter_upwards [h', (chartAt E y).open_target.eventually_mem
    ((chartAt E y).map_source (mem_chart_source E y))] with w hw hw'
  rw [inv (chart_mem_atlas E y) hw']
  exact hw

abbrev FieldM := (y : M) → TangentSpace (𝓡 2) y

def raw (s : FieldM) (y : M) : E := s y

def liftV (s : FieldM) (v : E) : E := D (g v) (raw s (q v))

lemma lift_cont (s : FieldM)
    (hs : Continuous (fun y => (⟨y, s y⟩ : TangentBundle (𝓡 2) M))) :
    Continuous (liftV s) := by
  rw [continuous_iff_continuousAt]
  intro u
  let z := q u
  have hc : ContinuousAt (fun y => tangentCoordChange (𝓡 2) y z y (s y)) z :=
    (FiberBundle.continuousAt_section E (s := s) z).mp hs.continuousAt
  obtain ⟨a, ha⟩ := same (sec (chart_mem_atlas E z) (mem_chart_source E z))
  apply ((D a⁻¹).continuous.continuousAt.comp
    (hc.comp (loc.continuous.continuousAt (x := u)))).congr_of_eventuallyEq
  filter_upwards [branch (chart_mem_atlas E z) (u := u) (mem_chart_source E z) ha,
    (loc.continuous.continuousAt (x := u)).eventually
      ((chartAt E z).open_source.eventually_mem (mem_chart_source E z))] with v hv hv'
  change D (g v) (raw s (q v)) = D a⁻¹ (tangentCoordChange (𝓡 2) (q v) z (q v) (raw s (q v)))
  rw [changeD _ _ hv' (a * g v) (by rw [mul_smul, g_spec, hv]), D_mul, D_cancel]

lemma lift_act (s : FieldM) (a : G) (v : E) :
    liftV s (a • v) = D a (liftV s v) := by
  unfold liftV
  rw [g_act, orbit, D_mul]

def det (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0

lemma det_ne (f : Fin 2 → E) (hf : LinearIndependent ℝ f) :
    det (f 0) (f 1) ≠ 0 := by
  intro h
  have he : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
  have hp := LinearIndependent.pair_iff.mp (he ▸ hf : LinearIndependent ℝ ![f 0, f 1])
  unfold det at h
  have h₀ := hp (f 1 0) (-(f 0 0)) (by
    apply exy <;> simp <;> nlinarith)
  have h₁ := hp (f 1 1) (-(f 0 1)) (by
    apply exy <;> simp <;> nlinarith)
  apply (linearIndependent_fin2.mp hf).1
  apply exy
  · exact h₀.1
  · exact h₁.1

-- A lifted frame would have a nonvanishing determinant that changes sign.
lemma noframe : ¬ ∃ s : Fin 2 → FieldM, IsLocalFrameOn (𝓡 2) E ∞ s univ := by
  rintro ⟨s, hs⟩
  let f (v : E) := det (liftV (s 0) v) (liftV (s 1) v)
  have hn (v : E) : f v ≠ 0 := by
    apply det_ne (fun i => liftV (s i) v)
    have hi : LinearIndependent ℝ (fun i => raw (s i) (q v)) :=
      hs.linearIndependent (mem_univ (q v))
    have hj : Function.Injective (D (g v)) := by
      intro x y he
      simpa only [D_cancel] using congrArg (D (g v)⁻¹) he
    exact hi.map' (D (g v)).toLinearMap (LinearMap.ker_eq_bot.mpr hj)
  have hcont (i : Fin 2) : Continuous (liftV (s i)) := by
    apply lift_cont
    exact continuousOn_univ.mp (hs.contMDiffOn i).continuousOn
  have cy : Continuous (fun x : E => x 1) := (EuclideanSpace.proj 1).continuous
  have hc : Continuous f :=
    ((cx.comp (hcont 0)).mul (cy.comp (hcont 1))).sub
      ((cy.comp (hcont 0)).mul (cx.comp (hcont 1)))
  let t : G := Multiplicative.ofAdd 1
  have neg : f (t • (0 : E)) = -f 0 := by
    simp [f, det, lift_act, ε, t]
    ring
  have hz : (0 : ℝ) ∈ range f := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_univ 0 (t • (0 : E)) hc ⟨h, by linarith⟩
    · exact intermediate_value_univ (t • (0 : E)) 0 hc ⟨by linarith, h⟩
  obtain ⟨x, hx⟩ := hz
  exact hn x hx

theorem example₂ : OMA.S_mo_435410.HasExample (𝓡 2) :=
  ⟨M, inferInstance, inferInstance, inferInstance, charts, manifold, mon, smoothMon, noframe⟩

end Band

theorem OMA.solution : type_of% @OMA.S_mo_435410.main := by
  exact Or.inl ⟨2, Band.example₂⟩
