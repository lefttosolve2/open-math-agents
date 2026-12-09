import OMAStatements.S_mo_433051

/-!
# Disproof of MathOverflow 433051: On "graphs" of foliations

We disprove `OMA.S_mo_433051.main` by constructing an explicit closed-form `C^∞` regular
`1`-dimensional Reeb-type foliation `reebF` on the compact connected `2`-torus
`𝕋² = (ℝ / 2πℤ) × (ℝ / 2πℤ)` whose leaf relation `S = ⋃_{m ∈ 𝕋²} {m} × F_m ⊆ 𝕋² × 𝕋²` does not
admit any topology and smooth manifold structure making the inclusion `S ↪ 𝕋² × 𝕋²` a smooth
immersion (and in particular is neither weakly embedded nor a leaf of any smooth foliation of
`𝕋² × 𝕋²`):

1. Leaves on the closed lower annulus `y ∈ [-π, 0] mod 2π` are horizontal circles `y = const`,
   while leaves on the open upper annulus `y ∈ (0, π) mod 2π` are the smooth spirals
   `-sinh(cot y) - x = const (mod 2π)`. Flat `C^∞` charts across `y = 0` and `y = π` are written in
   closed form via `expNegInvGlue`.
2. Any immersed `d`-manifold structure (possibly disconnected) on `S` must have `d = 3`: `d ≤ 4` by
   injectivity of the differential, `d ≠ 4` by the inverse function theorem since `S` has empty
   interior near `(([0], [0]), ([0], [0]))`, and `d ≥ 3` because a second-countable `d`-manifold
   with `d ≤ 2` maps onto a subset of zero `3`-dimensional Lebesgue measure whereas the lower-half
   `3`-sheet of `S` has positive `3`-dimensional measure.
3. For `d = 3`, along the critical loop `z(θ) = (([0], [0]), ([θ], [0])) ∈ S` (`θ ∈ ℝ`), matching
   the half-space constraints `u ≤ 0 → v = u` and `u > 0 → v > 0` forces every immersed tangent
   `3`-plane at `z(θ)` to satisfy `dv = du`, so `S` is locally a smooth graph `v = g_θ(x, u, ξ)`
   whose upper-half spiral phase `(-sinh(cot v) + sinh(cot u) - (θ + ξ - x)) / (2π)` is a locally
   constant integer `k(θ) ∈ ℤ`. Thus `k(2π) = k(0)`, contradicting `z(2π) = z(0)` by `2π ≠ 0`.
-/

open scoped Manifold ContDiff Topology

namespace Mo433051Proof

open Set Filter Function MeasureTheory
open OMA.S_mo_433051

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev S1 := AddCircle (2 * Real.pi)
abbrev Torus2 := S1 × S1

lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

noncomputable instance : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨two_pi_pos⟩

/-! ### Part 1: Smooth 2-manifold structure `ChartedSpace (E 2) Torus2` -/

noncomputable def toTorus (x : E 2) : Torus2 :=
  ((x 0 : S1), (x 1 : S1))

lemma eq_in_S1_iff {a b : ℝ} : (a : S1) = (b : S1) ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul] at hk
    push_cast; linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast; linarith

lemma eq_of_S1_eq_of_abs_sub_lt {a b : ℝ} (h : (a : S1) = (b : S1))
    (hab : |a - b| < 2 * Real.pi) : a = b := by
  rcases eq_in_S1_iff.mp h with ⟨k, hk⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := two_pi_pos
  rw [hk, abs_mul, abs_of_pos hpi] at hab
  have hklt : |(k : ℝ)| < 1 := by
    have := (lt_div_iff₀ hpi).mpr (by simpa using hab)
    simpa [div_self hpi.ne'] using this
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hklt)
  simp [hk0] at hk
  linarith

/-- Local open partial homeomorphism on `S1` centered at `a₀` with radius `r ∈ (0, π]`. -/
noncomputable def circleChart (a₀ r : ℝ) (_hr0 : 0 < r) (hr : r ≤ Real.pi) :
    OpenPartialHomeomorph S1 ℝ :=
  let f : ℝ → S1 := fun t => ((a₀ + t : ℝ) : S1)
  have hinj : InjOn f (Ioo (-r) r) := fun x hx y hy hxy => by
    have : a₀ + x = a₀ + y :=
      eq_of_S1_eq_of_abs_sub_lt hxy (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    linarith
  have hcont : Continuous f :=
    (continuous_quotient_mk' : Continuous (fun t : ℝ => (t : S1))).comp
      (continuous_const.add continuous_id)
  have hopen : IsOpenMap f := fun U hU => by
    have : f '' U = (fun t : ℝ => (t : S1)) '' ((fun t => a₀ + t) '' U) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨a₀ + x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [this]
    exact QuotientAddGroup.isOpenMap_coe _ ((isOpenMap_add_left a₀) U hU)
  have inv_eq : ∀ x ∈ Ioo (-r) r, Function.invFunOn f (Ioo (-r) r) (f x) = x := fun x hx =>
    hinj (Function.invFunOn_mem (⟨x, hx, rfl⟩ : ∃ a ∈ Ioo (-r) r, f a = f x)) hx
      (Function.invFunOn_eq (⟨x, hx, rfl⟩ : ∃ a ∈ Ioo (-r) r, f a = f x))
  { toFun := Function.invFunOn f (Ioo (-r) r)
    invFun := f
    source := f '' Ioo (-r) r
    target := Ioo (-r) r
    map_source' := by rintro _ ⟨x, hx, rfl⟩; rw [inv_eq x hx]; exact hx
    map_target' := fun x hx => ⟨x, hx, rfl⟩
    left_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [inv_eq x hx]
    right_inv' := fun x hx => inv_eq x hx
    open_source := hopen _ isOpen_Ioo
    open_target := isOpen_Ioo
    continuousOn_toFun := by
      rw [continuousOn_open_iff (hopen _ isOpen_Ioo)]
      intro V hV
      have hEq : f '' Ioo (-r) r ∩ Function.invFunOn f (Ioo (-r) r) ⁻¹' V =
          f '' (Ioo (-r) r ∩ V) := by
        ext z; constructor
        · rintro ⟨⟨x, hx, rfl⟩, hxv⟩
          rw [mem_preimage, inv_eq x hx] at hxv
          exact ⟨x, ⟨hx, hxv⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxv⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by rw [mem_preimage, inv_eq x hx]; exact hxv⟩
      rw [hEq]
      exact hopen _ (isOpen_Ioo.inter hV)
    continuousOn_invFun := hcont.continuousOn }

@[simp] lemma circleChart_invFun (a₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) (t : ℝ) :
    (circleChart a₀ r hr0 hr).symm t = ((a₀ + t : ℝ) : S1) := rfl

@[simp] lemma circleChart_target (a₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) :
    (circleChart a₀ r hr0 hr).target = Ioo (-r) r := rfl

lemma circleChart_mem_source (a₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) :
    ((a₀ + t : ℝ) : S1) ∈ (circleChart a₀ r hr0 hr).source :=
  ⟨t, ht, rfl⟩

lemma circleChart_apply_coe (a₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) :
    circleChart a₀ r hr0 hr ((a₀ + t : ℝ) : S1) = t :=
  (circleChart a₀ r hr0 hr).right_inv ht

lemma mem_circleChart_center (a₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) :
    (a₀ : S1) ∈ (circleChart a₀ r hr0 hr).source := by
  simpa using circleChart_mem_source a₀ r hr0 hr (t := 0) ⟨by linarith, hr0⟩

/-- Lift any element of `S1` to a representative in `ℝ`. -/
noncomputable def liftS1 (z : S1) : ℝ := Quotient.out z

@[simp] lemma coe_liftS1 (z : S1) : ((liftS1 z : ℝ) : S1) = z :=
  Quotient.out_eq z

/-- Open box chart on `Torus2` centered at `(a₀, b₀)` with radius `r ∈ (0, π]`. -/
noncomputable def torusBoxChart (a₀ b₀ r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) :
    OpenPartialHomeomorph Torus2 (E 2) :=
  let ea := circleChart a₀ r hr0 hr
  let eb := circleChart b₀ r hr0 hr
  have hea_t : ea.target = Ioo (-r) r := rfl
  have heb_t : eb.target = Ioo (-r) r := rfl
  { toFun := fun p => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![ea p.1, eb p.2]
    invFun := fun x => (ea.symm (x 0), eb.symm (x 1))
    source := ea.source ×ˢ eb.source
    target := {x : E 2 | ∀ i : Fin 2, |x i| < r}
    map_source' := by
      rintro ⟨p1, p2⟩ ⟨h1, h2⟩ i
      fin_cases i
      · exact abs_lt.mpr (show ea p1 ∈ Ioo (-r) r from ea.map_source h1)
      · exact abs_lt.mpr (show eb p2 ∈ Ioo (-r) r from eb.map_source h2)
    map_target' := by
      intro x hx
      exact ⟨ea.map_target (hea_t.symm ▸ abs_lt.mp (hx 0)),
             eb.map_target (heb_t.symm ▸ abs_lt.mp (hx 1))⟩
    left_inv' := by
      rintro ⟨p1, p2⟩ ⟨h1, h2⟩
      exact Prod.ext (ea.left_inv h1) (eb.left_inv h2)
    right_inv' := by
      intro x hx
      ext i; fin_cases i
      · exact ea.right_inv (hea_t.symm ▸ abs_lt.mp (hx 0))
      · exact eb.right_inv (heb_t.symm ▸ abs_lt.mp (hx 1))
    open_source := ea.open_source.prod eb.open_source
    open_target := by
      have : {x : E 2 | ∀ i : Fin 2, |x i| < r} =
          ⋂ i : Fin 2, {x : E 2 | |x i| < r} := by ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
    continuousOn_toFun :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn <|
        continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact ea.continuousOn.comp continuousOn_fst (fun p hp => hp.1)
          · exact eb.continuousOn.comp continuousOn_snd (fun p hp => hp.2)
    continuousOn_invFun :=
      (ea.continuousOn_invFun.comp (EuclideanSpace.proj 0).continuous.continuousOn
        (fun x hx => hea_t.symm ▸ abs_lt.mp (hx 0))).prodMk
      (eb.continuousOn_invFun.comp (EuclideanSpace.proj 1).continuous.continuousOn
        (fun x hx => heb_t.symm ▸ abs_lt.mp (hx 1))) }

lemma circleChart_transition_contDiffOn (a₁ r₁ a₂ r₂ : ℝ)
    (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ Real.pi) (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ Real.pi) :
    let e₁ := circleChart a₁ r₁ hr₁0 hr₁
    let e₂ := circleChart a₂ r₂ hr₂0 hr₂
    ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
  intro e₁ e₂ x hx
  rcases hx with ⟨hx2, hx1⟩
  have hmem2 : e₂.symm (e₂ (e₁.symm x)) = e₁.symm x := e₂.left_inv hx2
  set y := e₂ (e₁.symm x)
  have hy : y ∈ Ioo (-r₂) r₂ := e₂.map_source hx2
  have hS1 : ((a₂ + y : ℝ) : S1) = ((a₁ + x : ℝ) : S1) := hmem2
  rcases eq_in_S1_iff.mp hS1 with ⟨k, hk⟩
  -- For x' close to x, y + (x' - x) ∈ Ioo (-r₂) r₂ and gives the same S1 class
  have hev : (fun x' => e₂ (e₁.symm x')) =ᶠ[𝓝 x] (fun x' => x' + (y - x)) := by
    let δ := min (y + r₂) (r₂ - y)
    have hδ0 : 0 < δ := lt_min (by linarith [hy.1]) (by linarith [hy.2])
    have hδ1 : δ ≤ y + r₂ := min_le_left _ _
    have hδ2 : δ ≤ r₂ - y := min_le_right _ _
    filter_upwards [Ioo_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)] with x' hx'
    have hy' : x' + (y - x) ∈ Ioo (-r₂) r₂ := ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hEqS1 : ((a₁ + x' : ℝ) : S1) = ((a₂ + (x' + (y - x)) : ℝ) : S1) := by
      rw [eq_in_S1_iff]
      refine ⟨-k, ?_⟩
      push_cast; linarith
    change e₂ ((a₁ + x' : ℝ) : S1) = x' + (y - x)
    rw [hEqS1]
    exact circleChart_apply_coe a₂ r₂ hr₂0 hr₂ hy'
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

lemma torusBoxChart_symm_trans_contDiffOn (a₁ b₁ r₁ a₂ b₂ r₂ : ℝ)
    (hr₁0 : 0 < r₁) (hr₁ : r₁ ≤ Real.pi) (hr₂0 : 0 < r₂) (hr₂ : r₂ ≤ Real.pi) :
    let e₁ := torusBoxChart a₁ b₁ r₁ hr₁0 hr₁
    let e₂ := torusBoxChart a₂ b₂ r₂ hr₂0 hr₂
    ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  intro e₁ e₂
  let ea₁ := circleChart a₁ r₁ hr₁0 hr₁
  let eb₁ := circleChart b₁ r₁ hr₁0 hr₁
  let ea₂ := circleChart a₂ r₂ hr₂0 hr₂
  let eb₂ := circleChart b₂ r₂ hr₂0 hr₂
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · have hca := circleChart_transition_contDiffOn a₁ r₁ a₂ r₂ hr₁0 hr₁ hr₂0 hr₂
    refine (hca.comp (EuclideanSpace.proj 0).contDiff.contDiffOn ?_).congr ?_
    · rintro x ⟨hx1, hx2⟩
      exact ⟨hx2.1, by simpa [abs_lt] using hx1 0⟩
    · rintro x _; rfl
  · have hcb := circleChart_transition_contDiffOn b₁ r₁ b₂ r₂ hr₁0 hr₁ hr₂0 hr₂
    refine (hcb.comp (EuclideanSpace.proj 1).contDiff.contDiffOn ?_).congr ?_
    · rintro x ⟨hx1, hx2⟩
      exact ⟨hx2.2, by simpa [abs_lt] using hx1 1⟩
    · rintro x _; rfl

noncomputable instance instChartedTorus2 : ChartedSpace (E 2) Torus2 where
  atlas := {e | ∃ (a b : ℝ), e = torusBoxChart a b (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])}
  chartAt p := torusBoxChart (liftS1 p.1) (liftS1 p.2) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
  mem_chart_source p := by
    refine ⟨?_, ?_⟩
    · simpa using mem_circleChart_center (liftS1 p.1) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
    · simpa using mem_circleChart_center (liftS1 p.2) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
  chart_mem_atlas p := ⟨liftS1 p.1, liftS1 p.2, rfl⟩

instance instIsManifoldTorus2 : IsManifold (𝓡 2) ∞ Torus2 :=
  { compatible := by
      rintro e₁ e₂ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      refine ⟨?_, ?_⟩
      · simpa [contDiffPregroupoid, Function.comp_def] using
          torusBoxChart_symm_trans_contDiffOn a₁ b₁ (Real.pi / 2) a₂ b₂ (Real.pi / 2)
            (by positivity) (by linarith [Real.pi_pos])
            (by positivity) (by linarith [Real.pi_pos])
      · simpa [contDiffPregroupoid, Function.comp_def] using
          torusBoxChart_symm_trans_contDiffOn a₂ b₂ (Real.pi / 2) a₁ b₁ (Real.pi / 2)
            (by positivity) (by linarith [Real.pi_pos])
            (by positivity) (by linarith [Real.pi_pos]) }

lemma torusBoxChart_contMDiffOn (a b r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (torusBoxChart a b r hr0 hr) (torusBoxChart a b r hr0 hr).source := by
  intro p hp
  rw [contMDiffWithinAt_iff]
  refine ⟨(torusBoxChart a b r hr0 hr).continuousOn p hp, ?_⟩
  have htr := torusBoxChart_symm_trans_contDiffOn (liftS1 p.1) (liftS1 p.2) (Real.pi / 2)
    a b r (by positivity) (by linarith [Real.pi_pos]) hr0 hr
  have hp0 : chartAt (E 2) p p ∈ (chartAt (E 2) p).target ∩
      (chartAt (E 2) p).symm ⁻¹' (torusBoxChart a b r hr0 hr).source :=
    ⟨(chartAt (E 2) p).map_source (mem_chart_source (E 2) p),
      by simpa [(chartAt (E 2) p).left_inv (mem_chart_source (E 2) p)] using hp⟩
  have hopen : IsOpen ((chartAt (E 2) p).target ∩
      (chartAt (E 2) p).symm ⁻¹' (torusBoxChart a b r hr0 hr).source) :=
    (chartAt (E 2) p).continuousOn_invFun.isOpen_inter_preimage
      (chartAt (E 2) p).open_target (torusBoxChart a b r hr0 hr).open_source
  exact ((htr _ hp0).contDiffAt (hopen.mem_nhds hp0)).contDiffWithinAt

lemma torusBoxChart_symm_contMDiffOn (a b r : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (torusBoxChart a b r hr0 hr).symm
      (torusBoxChart a b r hr0 hr).target := by
  intro x hx
  set p := (torusBoxChart a b r hr0 hr).symm x
  rw [contMDiffWithinAt_iff]
  refine ⟨(torusBoxChart a b r hr0 hr).continuousOn_invFun x hx, ?_⟩
  have htr := torusBoxChart_symm_trans_contDiffOn a b r
    (liftS1 p.1) (liftS1 p.2) (Real.pi / 2)
    hr0 hr (by positivity) (by linarith [Real.pi_pos])
  have hx0 : x ∈ (torusBoxChart a b r hr0 hr).target ∩
      (torusBoxChart a b r hr0 hr).symm ⁻¹' (chartAt (E 2) p).source :=
    ⟨hx, mem_chart_source (E 2) p⟩
  have hopen : IsOpen ((torusBoxChart a b r hr0 hr).target ∩
      (torusBoxChart a b r hr0 hr).symm ⁻¹' (chartAt (E 2) p).source) :=
    (torusBoxChart a b r hr0 hr).continuousOn_invFun.isOpen_inter_preimage
      (torusBoxChart a b r hr0 hr).open_target (chartAt (E 2) p).open_source
  exact ((htr _ hx0).contDiffAt (hopen.mem_nhds hx0)).contDiffWithinAt

lemma contMDiff_mk_torus {d : ℕ} {f g : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓡 d) (𝓡 2) ∞ (fun x : E d => ((f x : S1), (g x : S1)) : E d → Torus2) := by
  intro x
  let e := torusBoxChart (f x) (g x) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
  let φ : E d → E 2 := fun y =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f y - f x, g y - g x]
  have hφ : ContDiff ℝ ∞ φ := by
    rw [contDiff_piLp]
    intro i; fin_cases i
    · exact hf.sub contDiff_const
    · exact hg.sub contDiff_const
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ e.target := by
    have h0 : φ x ∈ e.target := by
      intro i; fin_cases i <;> simp [φ] <;> positivity
    exact hφ.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0)
  have hsymm : ContMDiffAt (𝓡 d) (𝓡 2) ∞ (e.symm ∘ φ) x := by
    have h0 : φ x ∈ e.target := by
      intro i; fin_cases i <;> simp [φ] <;> positivity
    exact ((torusBoxChart_symm_contMDiffOn (f x) (g x) (Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) (φ x) h0).contMDiffAt
      (e.open_target.mem_nhds h0)).comp x hφ.contDiffAt.contMDiffAt
  refine hsymm.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y _
  refine Prod.ext ?_ ?_
  · show ((f y : ℝ) : S1) = ((f x + (f y - f x) : ℝ) : S1); congr 1; ring
  · show ((g y : ℝ) : S1) = ((g x + (g y - g x) : ℝ) : S1); congr 1; ring

/-! ### Part 2: Closed-form smooth Reeb foliation of `Torus2` -/

/-- `G : (0, π) → ℝ`, `G(b) = -sinh(cot b)`, a `C^∞` strictly increasing bijection onto `ℝ`. -/
noncomputable def reebG (b : ℝ) : ℝ :=
  -Real.sinh (Real.cos b / Real.sin b)

/-- Explicit inverse `G⁻¹ : ℝ → (0, π)`, `G⁻¹(s) = π/2 + arctan(arsinh(s))`. -/
noncomputable def reebGInv (s : ℝ) : ℝ :=
  Real.pi / 2 + Real.arctan (Real.arsinh s)

lemma reebGInv_mem_Ioo (s : ℝ) : reebGInv s ∈ Ioo 0 Real.pi := by
  refine ⟨?_, ?_⟩
  · have := Real.neg_pi_div_two_lt_arctan (Real.arsinh s)
    unfold reebGInv; linarith
  · have := Real.arctan_lt_pi_div_two (Real.arsinh s)
    unfold reebGInv; linarith

lemma reebGInv_strictMono : StrictMono reebGInv := fun _ _ h => by
  unfold reebGInv; linarith [Real.arctan_strictMono (Real.arsinh_strictMono h)]

lemma reebGInv_contDiff : ContDiff ℝ ∞ reebGInv :=
  contDiff_const.add (Real.contDiff_arctan.comp Real.contDiff_arsinh)

lemma reebG_contDiffOn : ContDiffOn ℝ ∞ reebG (Ioo 0 Real.pi) := by
  intro b hb
  have hsin : Real.sin b ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  exact (Real.contDiff_sinh.contDiffAt.comp b
    (Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin)).neg.contDiffWithinAt

lemma reebG_reebGInv (s : ℝ) : reebG (reebGInv s) = s := by
  unfold reebG reebGInv
  rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hdiv : -Real.sin (Real.arctan (Real.arsinh s)) /
      Real.cos (Real.arctan (Real.arsinh s)) = -Real.arsinh s := by
    rw [neg_div, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  rw [hdiv, Real.sinh_neg, neg_neg, Real.sinh_arsinh]

lemma reebGInv_reebG {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) : reebGInv (reebG b) = b := by
  unfold reebG reebGInv
  rw [Real.arsinh_neg, Real.arsinh_sinh, Real.arctan_neg]
  have htan : Real.tan (Real.pi / 2 - b) = Real.cos b / Real.sin b := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hrange : Real.pi / 2 - b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  rw [← htan, Real.arctan_tan hrange.1 hrange.2]
  ring

lemma reebG_strictMono : StrictMonoOn reebG (Ioo 0 Real.pi) := by
  intro a ha b hb hab
  by_contra hle
  have := reebGInv_strictMono.monotone (le_of_not_gt hle)
  rw [reebGInv_reebG ha, reebGInv_reebG hb] at this
  linarith

lemma reebG_pi_sub {b : ℝ} : reebG (Real.pi - b) = -reebG b := by
  unfold reebG
  rw [Real.cos_pi_sub, Real.sin_pi_sub, neg_div, Real.sinh_neg, neg_neg]

/-- Flat `C^∞` function `ψ(u) = exp(-1/u)` for `u > 0`, `0` for `u ≤ 0`. -/
noncomputable def flatExp (u : ℝ) : ℝ := expNegInvGlue u

lemma flatExp_nonneg (u : ℝ) : 0 ≤ flatExp u := by
  unfold flatExp expNegInvGlue
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

lemma flatExp_of_nonpos {u : ℝ} (hu : u ≤ 0) : flatExp u = 0 :=
  expNegInvGlue.zero_of_nonpos hu

lemma flatExp_of_pos {u : ℝ} (hu : 0 < u) : flatExp u = Real.exp (-u⁻¹) := by
  unfold flatExp expNegInvGlue; rw [if_neg (not_le.mpr hu)]

lemma flatExp_le_of_lt {u M : ℝ} (_hM : 0 < M) (hu : u ≤ M) :
    flatExp u ≤ Real.exp (-M⁻¹) := by
  by_cases h : 0 < u
  · rw [flatExp_of_pos h]
    exact Real.exp_le_exp.mpr (neg_le_neg (inv_anti₀ h hu))
  · rw [flatExp_of_nonpos (not_lt.mp h)]
    exact (Real.exp_pos _).le

lemma flatExp_contDiff : ContDiff ℝ ∞ flatExp := expNegInvGlue.contDiff

/-- Local closed-form flow `H(t, b)` across `b = 0`: equals `b` for `b ≤ 0` and
`reebGInv (reebG b + t)` for `b ∈ (0, 1/5)` and `|t| < 1/5`. -/
noncomputable def localFlow (t b : ℝ) : ℝ :=
  let u := Real.tan b
  let q := flatExp u
  let B := 1 - 2 * t * q - q ^ 2
  let A := (B + Real.sqrt (B ^ 2 + 4 * q ^ 2)) / 2
  Real.arctan (u / (1 + u * Real.log A))

lemma localFlow_bounds {t b : ℝ} (ht : |t| < 1 / 4) (hb : |b| < 1 / 4) :
    let u := Real.tan b
    let q := flatExp u
    let B := 1 - 2 * t * q - q ^ 2
    let A := (B + Real.sqrt (B ^ 2 + 4 * q ^ 2)) / 2
    |u| < 1 / 3 ∧ 0 ≤ q ∧ q ≤ 1 / 20 ∧ 1 / 2 < B ∧ 1 / 2 < A ∧ A < 2 ∧
      1 / 2 < 1 + u * Real.log A := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hb_dom : -(Real.pi / 2) < b ∧ b < Real.pi / 2 := by
    rw [abs_lt] at hb; constructor <;> linarith
  have hcos2 : 3 / 4 < Real.cos b := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := b)
    have h2 : b ^ 2 < 1 / 16 := by
      have hb' := abs_lt.mp hb; nlinarith
    linarith
  have hsin2 : |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
  have hu : |Real.tan b| < 1 / 3 := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos (by linarith : 0 < Real.cos b),
      div_lt_iff₀ (by linarith : 0 < Real.cos b)]
    linarith
  have hq0 : 0 ≤ flatExp (Real.tan b) := flatExp_nonneg _
  have hq1 : flatExp (Real.tan b) ≤ 1 / 20 := by
    have hle : flatExp (Real.tan b) ≤ Real.exp (-(1 / 3 : ℝ)⁻¹) :=
      flatExp_le_of_lt (by norm_num) (abs_lt.mp hu).2.le
    have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (20 : ℝ) ≤ Real.exp 3 :=
      calc (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp : Real.exp (-(3 : ℝ)) ≤ 1 / 20 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      exact h3
    exact hle.trans (by simpa using hexp)
  set u := Real.tan b
  set q := flatExp u
  set B := 1 - 2 * t * q - q ^ 2
  set A := (B + Real.sqrt (B ^ 2 + 4 * q ^ 2)) / 2
  have hB : 1 / 2 < B := by
    have ht' := abs_lt.mp ht
    change 1 / 2 < 1 - 2 * t * q - q ^ 2; nlinarith
  have hB2 : B < 3 / 2 := by
    have ht' := abs_lt.mp ht
    change 1 - 2 * t * q - q ^ 2 < 3 / 2; nlinarith
  have hsq1 : B ≤ Real.sqrt (B ^ 2 + 4 * q ^ 2) := by
    have hB0 : 0 ≤ B := by linarith
    have hle : B ^ 2 ≤ B ^ 2 + 4 * q ^ 2 := by nlinarith [sq_nonneg q]
    simpa [Real.sqrt_sq hB0] using Real.sqrt_le_sqrt hle
  have hsq2 : Real.sqrt (B ^ 2 + 4 * q ^ 2) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_lt_sqrt (by positivity); nlinarith
  have hA1 : 1 / 2 < A := by change 1 / 2 < (B + _) / 2; linarith
  have hA2 : A < 2 := by change (B + _) / 2 < 2; linarith
  have hlog : |Real.log A| < 1 := by
    rw [abs_lt]
    have hl2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    refine ⟨?_, ?_⟩
    · have : Real.log ((2 : ℝ)⁻¹) < Real.log A := Real.log_lt_log (by norm_num) (by linarith)
      rw [Real.log_inv] at this; linarith
    · exact (Real.log_lt_log (by linarith) hA2).trans hl2
  have hD : 1 / 2 < 1 + u * Real.log A := by
    have : |u * Real.log A| < 1 / 3 := by
      rw [abs_mul]
      have hu0 : 0 ≤ |u| := abs_nonneg u
      nlinarith [hlog.le]
    linarith [(abs_lt.mp this).1]
  exact ⟨hu, hq0, hq1, hB, hA1, hA2, hD⟩

lemma localFlow_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => localFlow p.1 p.2)
      {p : ℝ × ℝ | |p.1| < 1 / 4 ∧ |p.2| < 1 / 4} := by
  rintro ⟨t₀, b₀⟩ ⟨ht₀, hb₀⟩
  have hb := localFlow_bounds ht₀ hb₀
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos : Real.cos b₀ ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    rw [abs_lt] at hb₀; constructor <;> linarith
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.tan p.2) (t₀, b₀) := by
    have : (fun p : ℝ × ℝ => Real.tan p.2) = fun p => Real.sin p.2 / Real.cos p.2 := by
      ext p; exact Real.tan_eq_sin_div_cos p.2
    rw [this]
    exact (Real.contDiff_sin.comp contDiff_snd).contDiffAt.div
      (Real.contDiff_cos.comp contDiff_snd).contDiffAt hcos
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => flatExp (Real.tan p.2)) (t₀, b₀) :=
    flatExp_contDiff.contDiffAt.comp (t₀, b₀) hu
  have hB : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) (t₀, b₀) :=
    ((contDiffAt_const.sub ((contDiffAt_const.mul contDiff_fst.contDiffAt).mul hq)).sub (hq.pow 2))
  have hrad_pos : 0 < (1 - 2 * t₀ * flatExp (Real.tan b₀) - flatExp (Real.tan b₀) ^ 2) ^ 2 +
      4 * flatExp (Real.tan b₀) ^ 2 := by
    nlinarith [hb.2.2.2.1]
  have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      Real.sqrt ((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) ^ 2 +
        4 * flatExp (Real.tan p.2) ^ 2)) (t₀, b₀) :=
    (Real.contDiffAt_sqrt hrad_pos.ne').comp (t₀, b₀)
      ((hB.pow 2).add (contDiffAt_const.mul (hq.pow 2)))
  have hA : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      ((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) ^ 2 +
          4 * flatExp (Real.tan p.2) ^ 2)) / 2) (t₀, b₀) :=
    (hB.add hsq).div_const 2
  have hlog : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      Real.log (((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) ^ 2 +
          4 * flatExp (Real.tan p.2) ^ 2)) / 2)) (t₀, b₀) :=
    (Real.contDiffAt_log.mpr (ne_of_gt (by linarith [hb.2.2.2.2.1]))).comp (t₀, b₀) hA
  have hD : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      1 + Real.tan p.2 * Real.log
        (((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) +
          Real.sqrt ((1 - 2 * p.1 * flatExp (Real.tan p.2) - flatExp (Real.tan p.2) ^ 2) ^ 2 +
            4 * flatExp (Real.tan p.2) ^ 2)) / 2)) (t₀, b₀) :=
    contDiffAt_const.add (hu.mul hlog)
  exact (Real.contDiff_arctan.contDiffAt.comp (t₀, b₀)
    (hu.div hD (by linarith [hb.2.2.2.2.2.2]))).contDiffWithinAt

lemma localFlow_of_nonpos {t b : ℝ} (hb0 : b ≤ 0) (hb : -(Real.pi / 2) < b) :
    localFlow t b = b := by
  have hu : Real.tan b ≤ 0 := by
    rw [← Real.tan_zero]
    exact Real.strictMonoOn_tan.monotoneOn ⟨hb, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hb0
  have hq : flatExp (Real.tan b) = 0 := flatExp_of_nonpos hu
  unfold localFlow
  simp only [hq]
  norm_num
  exact Real.arctan_tan hb (by linarith [Real.pi_pos])

lemma localFlow_of_pos {t b : ℝ} (ht : |t| < 1 / 4) (hb0 : 0 < b) (hb : b < 1 / 4) :
    localFlow t b = reebGInv (reebG b + t) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbd := localFlow_bounds ht (by rw [abs_of_pos hb0]; exact hb)
  set u := Real.tan b
  have hu_pos : 0 < u := Real.tan_pos_of_pos_of_lt_pi_div_two hb0 (by linarith)
  set q := flatExp u
  have hq_eq : q = Real.exp (-u⁻¹) := flatExp_of_pos hu_pos
  have hq_pos : 0 < q := by rw [hq_eq]; exact Real.exp_pos _
  set B := 1 - 2 * t * q - q ^ 2
  set A := (B + Real.sqrt (B ^ 2 + 4 * q ^ 2)) / 2
  have hA_pos : 0 < A := by
    have : 1 / 2 < A := hbd.2.2.2.2.1
    linarith
  have hD_pos : 0 < 1 + u * Real.log A := by
    have : 1 / 2 < 1 + u * Real.log A := hbd.2.2.2.2.2.2
    linarith
  have hcot : Real.cos b / Real.sin b = u⁻¹ := by
    change Real.cos b / Real.sin b = (Real.tan b)⁻¹
    rw [Real.tan_eq_sin_div_cos, inv_div]
  have hGt : reebG b + t = -(B / (2 * q)) := by
    unfold reebG
    rw [hcot, Real.sinh_eq]
    have hqinv : Real.exp (u⁻¹) = q⁻¹ := by rw [hq_eq, Real.exp_neg, inv_inv]
    rw [hqinv, ← hq_eq]
    have hqne : q ≠ 0 := hq_pos.ne'
    dsimp only [B]
    field_simp
    ring
  have harsinh : Real.arsinh (B / (2 * q)) = (1 + u * Real.log A) / u := by
    rw [Real.arsinh]
    have hsq : Real.sqrt ((B / (2 * q)) ^ 2 + 1) = Real.sqrt (B ^ 2 + 4 * q ^ 2) / (2 * q) := by
      have : (B / (2 * q)) ^ 2 + 1 = (B ^ 2 + 4 * q ^ 2) / (2 * q) ^ 2 := by field_simp; ring
      rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hsum : B / (2 * q) + Real.sqrt (B ^ 2 + 4 * q ^ 2) / (2 * q) = A / q := by
      change _ = (B + Real.sqrt (B ^ 2 + 4 * q ^ 2)) / 2 / q
      field_simp
    have : Real.sqrt (1 + (B / (2 * q)) ^ 2) = Real.sqrt ((B / (2 * q)) ^ 2 + 1) := by
      congr 1; ring
    simp only [add_comm (1 : ℝ) ((B / (2 * q)) ^ 2), hsq, hsum]
    rw [Real.log_div hA_pos.ne' hq_pos.ne', hq_eq, Real.log_exp]
    field_simp
    ring
  unfold reebGInv
  rw [hGt, Real.arsinh_neg, harsinh, Real.arctan_neg]
  have hpos : 0 < u / (1 + u * Real.log A) := div_pos hu_pos hD_pos
  have hinv := Real.arctan_inv_of_pos hpos
  rw [inv_div] at hinv
  unfold localFlow
  linarith

lemma localFlow_zero (b : ℝ) (hb : |b| < 1 / 4) : localFlow 0 b = b := by
  by_cases h : 0 < b
  · rw [localFlow_of_pos (by norm_num) h (abs_lt.mp hb).2, add_zero,
      reebGInv_reebG ⟨h, by linarith [Real.pi_gt_three, (abs_lt.mp hb).2]⟩]
  · exact localFlow_of_nonpos (not_lt.mp h) (by linarith [Real.pi_gt_three, (abs_lt.mp hb).1])

lemma localFlow_neg_cancel {t b : ℝ} (ht : |t| < 1 / 4) (hb : |b| < 1 / 4)
    (hH : |localFlow t b| < 1 / 4) :
    localFlow (-t) (localFlow t b) = b := by
  have hnt : |-t| < 1 / 4 := by simpa using ht
  by_cases h : 0 < b
  · have h1 := localFlow_of_pos ht h (abs_lt.mp hb).2
    have hpos : 0 < localFlow t b := by
      rw [h1]; exact (reebGInv_mem_Ioo _).1
    rw [localFlow_of_pos hnt hpos (abs_lt.mp hH).2, h1, reebG_reebGInv]
    ring_nf
    exact reebGInv_reebG ⟨h, by linarith [Real.pi_gt_three, (abs_lt.mp hb).2]⟩
  · have h1 : localFlow t b = b :=
      localFlow_of_nonpos (not_lt.mp h) (by linarith [Real.pi_gt_three, (abs_lt.mp hb).1])
    rw [h1, localFlow_of_nonpos (not_lt.mp h) (by linarith [Real.pi_gt_three, (abs_lt.mp hb).1])]

/-- Small radius for local flow charts around `b = 0` and `b = π`. -/
lemma localFlow_small {t b : ℝ} (ht : |t| < 1 / 12) (hb : |b| < 1 / 12) :
    |localFlow t b| < 1 / 4 := by
  have ht' : |t| < 1 / 4 := by linarith
  have hb' : |b| < 1 / 4 := by linarith
  have hbd := localFlow_bounds ht' hb'
  by_cases h : 0 < b
  · have hcos : 3 / 4 < Real.cos b := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := b)
      have hb1 := abs_lt.mp hb
      have h2 : b ^ 2 < 1 / 144 := by nlinarith
      linarith
    have hu : Real.tan b < 1 / 9 := by
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith : 0 < Real.cos b)]
      have hs : |Real.sin b| ≤ |b| := Real.abs_sin_le_abs
      rw [abs_of_pos h] at hs
      have hs1 : Real.sin b ≤ b := (le_abs_self _).trans hs
      have hb2 : b < 1 / 12 := (abs_lt.mp hb).2
      linarith
    have hu0 : 0 < Real.tan b :=
      Real.tan_pos_of_pos_of_lt_pi_div_two h (by linarith [Real.pi_gt_three, (abs_lt.mp hb).2])
    set D := 1 + Real.tan b * Real.log
        (((1 - 2 * t * flatExp (Real.tan b) - flatExp (Real.tan b) ^ 2) +
          Real.sqrt ((1 - 2 * t * flatExp (Real.tan b) - flatExp (Real.tan b) ^ 2) ^ 2 +
            4 * flatExp (Real.tan b) ^ 2)) / 2)
    have hD : 1 / 2 < D := hbd.2.2.2.2.2.2
    have hquot : Real.tan b / D < 1 / 4 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hqpos : 0 < Real.tan b / D := div_pos hu0 (by linarith)
    have harc_pos : 0 < localFlow t b := Real.arctan_pos.mpr hqpos
    have harc_lt : localFlow t b < 1 / 4 := by
      have hm : MonotoneOn (fun y : ℝ => y - Real.arctan y) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_id.sub Real.continuous_arctan).continuousOn
          (fun y _ => (differentiableAt_id.sub (Real.hasDerivAt_arctan y).differentiableAt).differentiableWithinAt)
          (fun y _ => by
            have hd : HasDerivAt (fun z : ℝ => z - Real.arctan z) (1 - 1 / (1 + y ^ 2)) y :=
              (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
            rw [hd.deriv, sub_nonneg, one_div]
            exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y]))
      have h0le : 0 ≤ (1 / 4 : ℝ) - Real.arctan (1 / 4) := by
        have := hm (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
          (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4)) (by norm_num)
        simpa using this
      have hlt : localFlow t b < Real.arctan (1 / 4) := Real.arctan_strictMono hquot
      linarith
    rw [abs_of_pos harc_pos]; exact harc_lt
  · rw [localFlow_of_nonpos (not_lt.mp h) (by linarith [Real.pi_gt_three, (abs_lt.mp hb).1])]
    exact hb.trans (by norm_num)

/-! ### Leaf definition on `Torus2` -/

/-- Canonical representative of `z : S1` in `(-π, π]`. -/
noncomputable def repS1 (z : S1) : ℝ :=
  (QuotientAddGroup.equivIocMod two_pi_pos (-Real.pi) z).1

lemma repS1_mem (z : S1) : repS1 z ∈ Ioc (-Real.pi) Real.pi := by
  have h := (QuotientAddGroup.equivIocMod two_pi_pos (-Real.pi) z).2
  exact ⟨h.1, by have h2 : repS1 z ≤ -Real.pi + 2 * Real.pi := h.2; linarith⟩

@[simp] lemma coe_repS1 (z : S1) : ((repS1 z : ℝ) : S1) = z :=
  (QuotientAddGroup.equivIocMod two_pi_pos (-Real.pi)).symm_apply_apply z

lemma repS1_of_mem {b : ℝ} (hb : b ∈ Ioc (-Real.pi) Real.pi) :
    repS1 (b : S1) = b := by
  apply eq_of_S1_eq_of_abs_sub_lt (coe_repS1 (b : S1))
  have hm := repS1_mem (b : S1)
  exact abs_lt.mpr ⟨by linarith [hm.1, hb.2], by linarith [hm.2, hb.1]⟩

/-- The open upper semicircle `{z ∈ S1 | repS1 z ∈ (0, π)}`. -/
def isUpper (z : S1) : Prop := 0 < repS1 z ∧ repS1 z < Real.pi

lemma isUpper_coe_of_mem {b : ℝ} (hb : b ∈ Ioo 0 Real.pi) : isUpper (b : S1) := by
  unfold isUpper
  rw [repS1_of_mem ⟨by linarith [Real.pi_pos, hb.1], hb.2.le⟩]
  exact hb

lemma not_isUpper_coe_of_mem {b : ℝ} (hb : b ∈ Icc (-Real.pi) 0) : ¬ isUpper (b : S1) := by
  by_cases h : b = -Real.pi
  · subst h
    have : ((-Real.pi : ℝ) : S1) = ((Real.pi : ℝ) : S1) := by
      rw [eq_in_S1_iff]; refine ⟨-1, ?_⟩; push_cast; ring
    rw [this]; unfold isUpper
    rw [repS1_of_mem ⟨by linarith [Real.pi_pos], le_rfl⟩]
    intro h'; exact lt_irrefl _ h'.2
  · have hgt : -Real.pi < b := lt_of_le_of_ne hb.1 (Ne.symm h)
    unfold isUpper
    rw [repS1_of_mem ⟨hgt, by linarith [Real.pi_pos, hb.2]⟩]
    intro h'; linarith [h'.1, hb.2]

/-- Spiral invariant in `S1`: for `p = (α, β)` with `isUpper β`, `[(reebG (repS1 β) : S1) - α]`. -/
noncomputable def spiralClass (p : Torus2) : S1 :=
  ((reebG (repS1 p.2) : ℝ) : S1) - p.1

lemma spiralClass_mk {a b : ℝ} (hb : b ∈ Ioo 0 Real.pi) :
    spiralClass ((a : S1), (b : S1)) = (((reebG b - a : ℝ)) : S1) := by
  unfold spiralClass
  rw [repS1_of_mem ⟨by linarith [Real.pi_pos, hb.1], hb.2.le⟩]
  rfl

/-- The smooth Reeb foliation `reebF : Torus2 → Set Torus2` of the 2-torus. -/
def reebF (p : Torus2) : Set Torus2 :=
  {q : Torus2 |
    (isUpper p.2 ∧ isUpper q.2 ∧ spiralClass q = spiralClass p) ∨
    (¬ isUpper p.2 ∧ q.2 = p.2)}

lemma reebF_refl (p : Torus2) : p ∈ reebF p := by
  by_cases h : isUpper p.2
  · exact Or.inl ⟨h, h, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

lemma reebF_eq_of_mem {p q : Torus2} (hq : q ∈ reebF p) : reebF p = reebF q := by
  ext r; dsimp only [reebF, Set.mem_ofPred] at hq ⊢
  rcases hq with ⟨hp, hq', hsc⟩ | ⟨hp, hq2⟩
  · constructor
    · rintro (⟨_, hr, hrs⟩ | ⟨hnp, _⟩)
      · exact Or.inl ⟨hq', hr, hrs.trans hsc.symm⟩
      · exact absurd hp hnp
    · rintro (⟨_, hr, hrs⟩ | ⟨hnq, _⟩)
      · exact Or.inl ⟨hp, hr, hrs.trans hsc⟩
      · exact absurd hq' hnq
  · have hnq : ¬ isUpper q.2 := hq2 ▸ hp
    constructor
    · rintro (⟨hp', _⟩ | ⟨_, hr2⟩)
      · exact absurd hp' hp
      · exact Or.inr ⟨hnq, hr2.trans hq2.symm⟩
    · rintro (⟨hq', _⟩ | ⟨_, hr2⟩)
      · exact absurd hq' hnq
      · exact Or.inr ⟨hp, hr2.trans hq2⟩

lemma mem_reebF_mk_of_nonpos {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ ∈ Icc (-1 : ℝ) 0) (hb₂ : b₂ ∈ Ioo (-1 : ℝ) 1) :
    (((a₂ : S1), (b₂ : S1)) ∈ reebF ((a₁ : S1), (b₁ : S1))) ↔ b₂ = b₁ := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnu : ¬ isUpper (b₁ : S1) :=
    not_isUpper_coe_of_mem ⟨by linarith [hb₁.1], hb₁.2⟩
  simp only [reebF, Set.mem_ofPred, hnu, false_and, not_false_eq_true, true_and, false_or]
  constructor
  · intro h
    exact eq_of_S1_eq_of_abs_sub_lt h
      (abs_lt.mpr ⟨by linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2],
                   by linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2]⟩)
  · rintro rfl; rfl

lemma mem_reebF_mk_of_pos {a₁ b₁ a₂ b₂ : ℝ}
    (hb₁ : b₁ ∈ Ioo (0 : ℝ) 1) (hb₂ : b₂ ∈ Ioo (-1 : ℝ) 1) :
    (((a₂ : S1), (b₂ : S1)) ∈ reebF ((a₁ : S1), (b₁ : S1))) ↔
      0 < b₂ ∧ ∃ k : ℤ, reebG b₂ - reebG b₁ = (a₂ - a₁) + k * (2 * Real.pi) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hu₁ : isUpper (b₁ : S1) := isUpper_coe_of_mem ⟨hb₁.1, by linarith [hb₁.2]⟩
  simp only [reebF, Set.mem_ofPred, hu₁, true_and, not_true_eq_false, false_and, or_false]
  constructor
  · rintro ⟨hu₂, hsc⟩
    have hb₂pos : 0 < b₂ := by
      by_contra hle
      exact not_isUpper_coe_of_mem ⟨by linarith [hb₂.1], le_of_not_gt hle⟩ hu₂
    refine ⟨hb₂pos, ?_⟩
    rw [spiralClass_mk ⟨hb₂pos, by linarith [hb₂.2]⟩,
        spiralClass_mk ⟨hb₁.1, by linarith [hb₁.2]⟩, eq_in_S1_iff] at hsc
    rcases hsc with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨hb₂pos, k, hk⟩
    refine ⟨isUpper_coe_of_mem ⟨hb₂pos, by linarith [hb₂.2]⟩, ?_⟩
    rw [spiralClass_mk ⟨hb₂pos, by linarith [hb₂.2]⟩,
        spiralClass_mk ⟨hb₁.1, by linarith [hb₁.2]⟩, eq_in_S1_iff]
    exact ⟨k, by linarith⟩

/-! ### Part 3: The four classes of flat charts on `Torus2` -/

/-- Clean constructor for flow flat charts with `Ψ` continuous on `(-r, r) × (-s, s)`. -/
noncomputable def flowChart (a₀ b₀ r s : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi)
    (hs0 : 0 < s) (hs : s ≤ Real.pi)
    (Φ Ψ : ℝ → ℝ → ℝ)
    (hΦ_bound : ∀ t w, |t| < r → |w| < r → |Φ t w| < s)
    (hΦ_diff : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) {p | |p.1| < r ∧ |p.2| < r})
    (hΨ_diff : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) {p | |p.1| < r ∧ |p.2| < s})
    (hleft : ∀ t y, |t| < r → |y| < s → |Ψ t y| < r → Φ t (Ψ t y) = y)
    (hright : ∀ t w, |t| < r → |w| < r → Ψ t (Φ t w) = w) :
    OpenPartialHomeomorph Torus2 (E 2) :=
  let ea := circleChart a₀ r hr0 hr
  let eb := circleChart b₀ s hs0 hs
  have hea_t : ea.target = Ioo (-r) r := rfl
  have heb_t : eb.target = Ioo (-s) s := rfl
  have hΨ_cont : ContinuousOn (fun p : Torus2 => Ψ (ea p.1) (eb p.2)) (ea.source ×ˢ eb.source) :=
    hΨ_diff.continuousOn.comp
      ((ea.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk
       (eb.continuousOn.comp continuousOn_snd (fun _ h => h.2)))
      (fun q h => ⟨abs_lt.mpr (show ea q.1 ∈ Ioo (-r) r from ea.map_source h.1),
                   abs_lt.mpr (show eb q.2 ∈ Ioo (-s) s from eb.map_source h.2)⟩)
  { toFun := fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![ea p.1, Ψ (ea p.1) (eb p.2)]
    invFun := fun x => (ea.symm (x 0), eb.symm (Φ (x 0) (x 1)))
    source := {p ∈ ea.source ×ˢ eb.source | |Ψ (ea p.1) (eb p.2)| < r}
    target := {x : E 2 | ∀ i : Fin 2, |x i| < r}
    map_source' := by
      rintro p ⟨hp, hψ⟩ i
      fin_cases i
      · exact abs_lt.mpr (show ea p.1 ∈ Ioo (-r) r from ea.map_source hp.1)
      · exact hψ
    map_target' := by
      intro x hx
      have h0 : |x 0| < r := hx 0
      have h1 : |x 1| < r := hx 1
      have hφ : |Φ (x 0) (x 1)| < s := hΦ_bound _ _ h0 h1
      have h0t : x 0 ∈ ea.target := hea_t.symm ▸ abs_lt.mp h0
      have hφt : Φ (x 0) (x 1) ∈ eb.target := heb_t.symm ▸ abs_lt.mp hφ
      refine ⟨⟨ea.map_target h0t, eb.map_target hφt⟩, ?_⟩
      change |Ψ (ea (ea.symm (x 0))) (eb (eb.symm (Φ (x 0) (x 1))))| < r
      rw [ea.right_inv h0t, eb.right_inv hφt, hright _ _ h0 h1]
      exact h1
    left_inv' := by
      rintro ⟨p1, p2⟩ ⟨⟨hp1, hp2⟩, hψ⟩
      have ht : |ea p1| < r := abs_lt.mpr (show ea p1 ∈ Ioo (-r) r from ea.map_source hp1)
      have hy : |eb p2| < s := abs_lt.mpr (show eb p2 ∈ Ioo (-s) s from eb.map_source hp2)
      refine Prod.ext (ea.left_inv hp1) ?_
      change eb.symm (Φ (ea p1) (Ψ (ea p1) (eb p2))) = p2
      rw [hleft _ _ ht hy hψ]
      exact eb.left_inv hp2
    right_inv' := by
      intro x hx
      have h0 : |x 0| < r := hx 0
      have h1 : |x 1| < r := hx 1
      have hφ : |Φ (x 0) (x 1)| < s := hΦ_bound _ _ h0 h1
      have h0t : x 0 ∈ ea.target := hea_t.symm ▸ abs_lt.mp h0
      have hφt : Φ (x 0) (x 1) ∈ eb.target := heb_t.symm ▸ abs_lt.mp hφ
      ext i; fin_cases i
      · exact ea.right_inv h0t
      · change Ψ (ea (ea.symm (x 0))) (eb (eb.symm (Φ (x 0) (x 1)))) = x 1
        rw [ea.right_inv h0t, eb.right_inv hφt]
        exact hright _ _ h0 h1
    open_source := hΨ_cont.isOpen_inter_preimage (ea.open_source.prod eb.open_source)
      (isOpen_lt continuous_abs continuous_const)
    open_target := by
      have : {x : E 2 | ∀ i : Fin 2, |x i| < r} = ⋂ i : Fin 2, {x : E 2 | |x i| < r} := by
        ext x; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
    continuousOn_toFun :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn <|
        continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact ea.continuousOn.comp continuousOn_fst (fun _ h => h.1.1)
          · exact hΨ_cont.mono (fun _ h => h.1)
    continuousOn_invFun := by
      have hΦc : ContinuousOn (fun x : E 2 => Φ (x 0) (x 1)) {x : E 2 | ∀ i : Fin 2, |x i| < r} :=
        hΦ_diff.continuousOn.comp
          ((EuclideanSpace.proj 0).continuous.continuousOn.prodMk
           (EuclideanSpace.proj 1).continuous.continuousOn)
          (fun x hx => ⟨hx 0, hx 1⟩)
      exact (ea.continuousOn_invFun.comp (EuclideanSpace.proj 0).continuous.continuousOn
        (fun x hx => hea_t.symm ▸ abs_lt.mp (hx 0))).prodMk
        (eb.continuousOn_invFun.comp hΦc
          (fun x hx => heb_t.symm ▸ abs_lt.mp (hΦ_bound _ _ (hx 0) (hx 1)))) }

lemma flowChart_smooth (a₀ b₀ r s : ℝ) (hr0 : 0 < r) (hr : r ≤ Real.pi)
    (hs0 : 0 < s) (hs : s ≤ Real.pi)
    (Φ Ψ : ℝ → ℝ → ℝ)
    (hΦ_bound : ∀ t w, |t| < r → |w| < r → |Φ t w| < s)
    (hΦ_diff : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) {p | |p.1| < r ∧ |p.2| < r})
    (hΨ_diff : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) {p | |p.1| < r ∧ |p.2| < s})
    (hleft : ∀ t y, |t| < r → |y| < s → |Ψ t y| < r → Φ t (Ψ t y) = y)
    (hright : ∀ t w, |t| < r → |w| < r → Ψ t (Φ t w) = w) :
    let e := flowChart a₀ b₀ r s hr0 hr hs0 hs Φ Ψ hΦ_bound hΦ_diff hΨ_diff hleft hright
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target := by
  intro e
  let ea := circleChart a₀ r hr0 hr
  let eb := circleChart b₀ s hs0 hs
  have hea : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p : Torus2 => ea p.1) (ea.source ×ˢ eb.source) := by
    intro p hp
    let c := torusBoxChart a₀ b₀ r hr0 hr
    -- Use chart around p and circleChart_transition_contDiffOn
    have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
    have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    let ca := circleChart (liftS1 p.1) (Real.pi / 2) hpi2 hpi2_le
    have hp1 : p.1 ∈ ca.source := by
      rw [← coe_liftS1 p.1]; exact mem_circleChart_center (liftS1 p.1) (Real.pi / 2) hpi2 hpi2_le
    have htr := circleChart_transition_contDiffOn (liftS1 p.1) (Real.pi / 2) a₀ r hpi2 hpi2_le hr0 hr
    let c0 := chartAt (E 2) p
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c0 p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hx0 : (c0 p) 0 ∈ ca.symm ⁻¹' ea.source ∩ ca.target := by
      refine ⟨?_, abs_lt.mp (c0.map_source (mem_chart_source _ p) 0)⟩
      change ca.symm (ca p.1) ∈ ea.source
      rw [ca.left_inv hp1]; exact hp.1
    have hdom_open : IsOpen (ca.symm ⁻¹' ea.source ∩ ca.target) := by
      rw [inter_comm]
      exact ca.continuousOn_invFun.isOpen_inter_preimage ca.open_target ea.open_source
    have hcd : ContDiffAt ℝ ∞ (ea ∘ ca.symm) ((c0 p) 0) :=
      (htr _ hx0).contDiffAt (hdom_open.mem_nhds hx0)
    have hproj0 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun y : E 2 => y 0) (c0 p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.contMDiffAt
    have hcomp : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ ((ea ∘ ca.symm) ∘ ((fun y : E 2 => y 0) ∘ c0)) p :=
      hcd.contMDiffAt.comp p (hproj0.comp p h1)
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c0.open_source.mem_nhds (mem_chart_source _ p)] with q hq
    show ea q.1 = ea (ca.symm (ca q.1))
    rw [ca.left_inv hq.1]
  have heb : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p : Torus2 => eb p.2) (ea.source ×ˢ eb.source) := by
    intro p hp
    have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
    have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    let cb := circleChart (liftS1 p.2) (Real.pi / 2) hpi2 hpi2_le
    have hp2 : p.2 ∈ cb.source := by
      rw [← coe_liftS1 p.2]; exact mem_circleChart_center (liftS1 p.2) (Real.pi / 2) hpi2 hpi2_le
    have htr := circleChart_transition_contDiffOn (liftS1 p.2) (Real.pi / 2) b₀ s hpi2 hpi2_le hs0 hs
    let c0 := chartAt (E 2) p
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c0 p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hx0 : (c0 p) 1 ∈ cb.symm ⁻¹' eb.source ∩ cb.target := by
      refine ⟨?_, abs_lt.mp (c0.map_source (mem_chart_source _ p) 1)⟩
      change cb.symm (cb p.2) ∈ eb.source
      rw [cb.left_inv hp2]; exact hp.2
    have hdom_open : IsOpen (cb.symm ⁻¹' eb.source ∩ cb.target) := by
      rw [inter_comm]
      exact cb.continuousOn_invFun.isOpen_inter_preimage cb.open_target eb.open_source
    have hcd : ContDiffAt ℝ ∞ (eb ∘ cb.symm) ((c0 p) 1) :=
      (htr _ hx0).contDiffAt (hdom_open.mem_nhds hx0)
    have hproj1 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun y : E 2 => y 1) (c0 p) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.contMDiffAt
    have hcomp : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ ((eb ∘ cb.symm) ∘ ((fun y : E 2 => y 1) ∘ c0)) p :=
      hcd.contMDiffAt.comp p (hproj1.comp p h1)
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c0.open_source.mem_nhds (mem_chart_source _ p)] with q hq
    show eb q.2 = eb (cb.symm (cb q.2))
    rw [cb.left_inv hq.2]
  refine ⟨?_, ?_⟩
  · -- Smoothness of e on e.source
    intro p hp
    have hdom : IsOpen {q : ℝ × ℝ | |q.1| < r ∧ |q.2| < s} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hq0 : (ea p.1, eb p.2) ∈ {q : ℝ × ℝ | |q.1| < r ∧ |q.2| < s} :=
      ⟨abs_lt.mpr (ea.map_source hp.1.1), abs_lt.mpr (eb.map_source hp.1.2)⟩
    have hΨat : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun q : Torus2 => Ψ (ea q.1) (eb q.2)) p :=
      ((hΨ_diff _ hq0).contDiffAt (hdom.mem_nhds hq0)).contMDiffAt.comp p
        (((hea p hp.1).contMDiffAt ((ea.open_source.prod eb.open_source).mem_nhds hp.1)).prodMk_space
         ((heb p hp.1).contMDiffAt ((ea.open_source.prod eb.open_source).mem_nhds hp.1)))
    have heat : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun q : Torus2 => ea q.1) p :=
      (hea p hp.1).contMDiffAt ((ea.open_source.prod eb.open_source).mem_nhds hp.1)
    have hpi_map : ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![q.1, q.2]) := by
      rw [contDiff_piLp]
      intro i; fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
    exact (hpi_map.contDiffAt.contMDiffAt.comp p (heat.prodMk_space hΨat)).contMDiffWithinAt
  · -- Smoothness of e.symm on e.target
    intro x hx
    have hdom : IsOpen {q : ℝ × ℝ | |q.1| < r ∧ |q.2| < r} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    have hΦx : ContDiffAt ℝ ∞ (fun y : E 2 => Φ (y 0) (y 1)) x :=
      ((hΦ_diff (x 0, x 1) ⟨hx 0, hx 1⟩).contDiffAt (hdom.mem_nhds ⟨hx 0, hx 1⟩)).comp x
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt).prodMk
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt))
    let box := torusBoxChart (a₀ + x 0) (b₀ + Φ (x 0) (x 1)) (Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos])
    let loc : E 2 → E 2 := fun y =>
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![y 0 - x 0, Φ (y 0) (y 1) - Φ (x 0) (x 1)]
    have hloc : ContDiffAt ℝ ∞ loc x := by
      rw [contDiffAt_piLp]
      intro i; fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.sub contDiffAt_const
      · exact hΦx.sub contDiffAt_const
    have h0 : loc x ∈ box.target := by
      intro i; fin_cases i <;> simp [loc] <;> positivity
    have hcomp : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (box.symm ∘ loc) x :=
      ((torusBoxChart_symm_contMDiffOn _ _ _ _ _ (loc x) h0).contMDiffAt
        (box.open_target.mem_nhds h0)).comp x hloc.contMDiffAt
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hloc.continuousAt.preimage_mem_nhds (box.open_target.mem_nhds h0)] with y _
    refine Prod.ext ?_ ?_
    · show ((a₀ + y 0 : ℝ) : S1) = ((a₀ + x 0 + (y 0 - x 0) : ℝ) : S1); congr 1; ring
    · show ((b₀ + Φ (y 0) (y 1) : ℝ) : S1) =
        ((b₀ + Φ (x 0) (x 1) + (Φ (y 0) (y 1) - Φ (x 0) (x 1)) : ℝ) : S1); congr 1; ring

/-- Flat charts exist around every point of `Torus2`. -/
lemma reebF_flat_charts (p : Torus2) :
    ∃ e : OpenPartialHomeomorph Torus2 (E 2), p ∈ e.source ∧ IsFlatChartFor 2 1 reebF e := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set a₀ := liftS1 p.1
  set b₀ := repS1 p.2
  have hp_eq : p = ((a₀ : S1), (b₀ : S1)) := Prod.ext (coe_liftS1 p.1).symm (coe_repS1 p.2).symm
  have hb₀ : b₀ ∈ Ioc (-Real.pi) Real.pi := repS1_mem p.2
  -- Helper: check slice invariance and countability from formula on e.symm
  have mkFlat : ∀ (e : OpenPartialHomeomorph Torus2 (E 2)) (r : ℝ),
      0 < r → e.target = {x : E 2 | ∀ i : Fin 2, |x i| < r} →
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source →
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target →
      (∀ t₁ t₂ w : ℝ, |t₁| < r → |t₂| < r → |w| < r →
        e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t₂, w]) ∈
          reebF (e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t₁, w]))) →
      (∀ m : Torus2, {w : ℝ | |w| < r ∧
        e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, w]) ∈ reebF m}.Countable) →
      IsFlatChartFor 2 1 reebF e := by
    intro e r hr0 htarg hsm1 hsm2 hslice hcnt
    refine ⟨⟨r, hr0, htarg⟩, hsm1, hsm2, fun m => ⟨?_, ?_⟩⟩
    · intro q ⟨hqm, hqs⟩ q' hq's heq
      have hxq : e q ∈ e.target := e.map_source hqs
      have hxq' : e q' ∈ e.target := e.map_source hq's
      rw [htarg] at hxq hxq'
      have hw : e q' 1 = e q 1 := heq 1 le_rfl
      have hq_eq : q = e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![e q 0, e q 1]) := by
        conv_lhs => rw [← e.left_inv hqs]
        congr 1; ext i; fin_cases i <;> rfl
      have hq'_eq : q' = e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![e q' 0, e q 1]) := by
        conv_lhs => rw [← e.left_inv hq's]
        congr 1; ext i; fin_cases i
        · rfl
        · exact hw
      rw [reebF_eq_of_mem hqm, hq'_eq]
      have := hslice (e q 0) (e q' 0) (e q 1) (hxq 0) (hxq' 0) (hxq 1)
      rwa [← hq_eq] at this
    · let proj : ({i : Fin 2 // 1 ≤ i.1} → ℝ) → ℝ := fun c => c ⟨1, le_rfl⟩
      have hinj : Function.Injective proj := by
        intro c₁ c₂ h; funext ⟨i, hi⟩
        have : i = 1 := by omega
        subst this; exact h
      refine ((hcnt m).preimage hinj).mono ?_
      rintro c ⟨q, ⟨hqm, hqs⟩, hqc⟩
      have hxq : e q ∈ e.target := e.map_source hqs
      rw [htarg] at hxq
      have hcw : c ⟨1, le_rfl⟩ = e q 1 := (hqc ⟨1, le_rfl⟩).symm
      change |c ⟨1, le_rfl⟩| < r ∧
        e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, c ⟨1, le_rfl⟩]) ∈ reebF m
      rw [hcw]
      refine ⟨hxq 1, ?_⟩
      rw [reebF_eq_of_mem hqm]
      have hq_eq : q = e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![e q 0, e q 1]) := by
        conv_lhs => rw [← e.left_inv hqs]
        congr 1; ext i; fin_cases i <;> rfl
      have := hslice (e q 0) 0 (e q 1) (hxq 0) (by simpa using hr0) (hxq 1)
      rwa [← hq_eq] at this
  -- Four cases: b₀ ∈ (-π, 0), b₀ ∈ (0, π), b₀ = 0, b₀ = π
  rcases lt_trichotomy b₀ 0 with hneg | hzero | hpos
  · -- Case 1: b₀ ∈ (-π, 0)
    let r := min (-b₀) (b₀ + Real.pi) / 2
    have hr_le1 : 2 * r ≤ -b₀ := by dsimp [r]; linarith [min_le_left (-b₀) (b₀ + Real.pi)]
    have hr_le2 : 2 * r ≤ b₀ + Real.pi := by dsimp [r]; linarith [min_le_right (-b₀) (b₀ + Real.pi)]
    have hr0 : 0 < r := by
      have : 0 < min (-b₀) (b₀ + Real.pi) := lt_min (by linarith) (by linarith [hb₀.1])
      positivity
    have hr : r ≤ Real.pi := by linarith [hb₀.1]
    let e := torusBoxChart a₀ b₀ r hr0 hr
    have hp_mem : p ∈ e.source := by
      rw [hp_eq]
      exact ⟨mem_circleChart_center a₀ r hr0 hr, mem_circleChart_center b₀ r hr0 hr⟩
    refine ⟨e, hp_mem, mkFlat e r hr0 rfl (torusBoxChart_contMDiffOn a₀ b₀ r hr0 hr)
      (torusBoxChart_symm_contMDiffOn a₀ b₀ r hr0 hr) ?_ ?_⟩
    · intro t₁ t₂ w _ _ hw
      have hbw : b₀ + w ∈ Icc (-Real.pi) 0 := by
        rw [abs_lt] at hw; exact ⟨by linarith, by linarith⟩
      exact Or.inr ⟨by simpa [e, torusBoxChart] using not_isUpper_coe_of_mem hbw, rfl⟩
    · intro m
      refine Set.Subsingleton.countable ?_
      rintro w₁ ⟨hw₁, hm₁⟩ w₂ ⟨hw₂, hm₂⟩
      have hbw : ∀ w, |w| < r → ¬ isUpper ((b₀ + w : ℝ) : S1) := fun w hw => by
        apply not_isUpper_coe_of_mem
        rw [abs_lt] at hw; exact ⟨by linarith, by linarith⟩
      have h21 : ((b₀ + w₁ : ℝ) : S1) = m.2 := by
        rcases hm₁ with ⟨_, hu, _⟩ | ⟨_, h2⟩
        · exact absurd (by simpa [e, torusBoxChart] using hu) (hbw w₁ hw₁)
        · simpa [e, torusBoxChart] using h2
      have h22 : ((b₀ + w₂ : ℝ) : S1) = m.2 := by
        rcases hm₂ with ⟨_, hu, _⟩ | ⟨_, h2⟩
        · exact absurd (by simpa [e, torusBoxChart] using hu) (hbw w₂ hw₂)
        · simpa [e, torusBoxChart] using h2
      have := eq_of_S1_eq_of_abs_sub_lt (h21.trans h22.symm) (by
        rw [abs_lt] at hw₁ hw₂ ⊢; constructor <;> linarith)
      linarith
  · -- Case 3: b₀ = 0
    have hr0 : (0 : ℝ) < 1 / 12 := by norm_num
    have hr : (1 / 12 : ℝ) ≤ Real.pi := by linarith
    have hs0 : (0 : ℝ) < 1 / 4 := by norm_num
    have hs : (1 / 4 : ℝ) ≤ Real.pi := by linarith
    let Φ : ℝ → ℝ → ℝ := fun t w => localFlow t w
    let Ψ : ℝ → ℝ → ℝ := fun t y => localFlow (-t) y
    have hΦ_bd : ∀ t w, |t| < 1 / 12 → |w| < 1 / 12 → |Φ t w| < 1 / 4 :=
      fun t w ht hw => localFlow_small ht hw
    have hΦ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 q.2)
        {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 12} :=
      localFlow_contDiffOn.mono fun q ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have hΨ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2)
        {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 4} :=
      localFlow_contDiffOn.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
        fun q ⟨h1, h2⟩ => ⟨by dsimp; rw [abs_neg]; linarith, h2⟩
    have hleft : ∀ t y, |t| < 1 / 12 → |y| < 1 / 4 → |Ψ t y| < 1 / 12 → Φ t (Ψ t y) = y := by
      intro t y ht hy hψ
      have hnt : |-t| < 1 / 4 := by rw [abs_neg]; linarith
      have := localFlow_neg_cancel (t := -t) (b := y) hnt hy (by dsimp [Ψ] at hψ; linarith)
      simpa [Φ, Ψ] using this
    have hright : ∀ t w, |t| < 1 / 12 → |w| < 1 / 12 → Ψ t (Φ t w) = w :=
      fun t w ht hw => localFlow_neg_cancel (by linarith) (by linarith) (localFlow_small ht hw)
    let e := flowChart a₀ 0 (1 / 12) (1 / 4) hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
    have hsm := flowChart_smooth a₀ 0 (1 / 12) (1 / 4) hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
    have hp_mem : p ∈ e.source := by
      rw [hp_eq, hzero]
      refine ⟨⟨mem_circleChart_center _ _ _ _, mem_circleChart_center _ _ _ _⟩, ?_⟩
      have hca : circleChart a₀ (1 / 12) hr0 hr (a₀ : S1) = 0 := by
        simpa using circleChart_apply_coe a₀ (1 / 12) hr0 hr (t := 0) ⟨by linarith, hr0⟩
      have hcb : circleChart 0 (1 / 4) hs0 hs ((0 : ℝ) : S1) = 0 := by
        simpa using circleChart_apply_coe 0 (1 / 4) hs0 hs (t := 0) ⟨by linarith, hs0⟩
      rw [hca, hcb]; simp [Ψ, localFlow_zero]
    refine ⟨e, hp_mem, mkFlat e (1 / 12) hr0 rfl hsm.1 hsm.2 ?_ ?_⟩
    · intro t₁ t₂ w ht₁ ht₂ hw
      by_cases hw0 : 0 < w
      · have hf1 : localFlow t₁ w = reebGInv (reebG w + t₁) :=
          localFlow_of_pos (by linarith) hw0 (by linarith [(abs_lt.mp hw).2])
        have hf2 : localFlow t₂ w = reebGInv (reebG w + t₂) :=
          localFlow_of_pos (by linarith) hw0 (by linarith [(abs_lt.mp hw).2])
        refine Or.inl ⟨?_, ?_, ?_⟩
        · change isUpper ((0 + localFlow t₁ w : ℝ) : S1)
          rw [zero_add, hf1]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
        · change isUpper ((0 + localFlow t₂ w : ℝ) : S1)
          rw [zero_add, hf2]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
        · change spiralClass (((a₀ + t₂ : ℝ) : S1), ((0 + localFlow t₂ w : ℝ) : S1)) =
            spiralClass (((a₀ + t₁ : ℝ) : S1), ((0 + localFlow t₁ w : ℝ) : S1))
          simp only [zero_add, hf1, hf2, spiralClass_mk (reebGInv_mem_Ioo _), reebG_reebGInv]
          congr 1; ring
      · have hwle : w ≤ 0 := not_lt.mp hw0
        have hf1 : localFlow t₁ w = w :=
          localFlow_of_nonpos hwle (by linarith [(abs_lt.mp hw).1])
        have hf2 : localFlow t₂ w = w :=
          localFlow_of_nonpos hwle (by linarith [(abs_lt.mp hw).1])
        refine Or.inr ⟨?_, ?_⟩
        · change ¬ isUpper ((0 + localFlow t₁ w : ℝ) : S1)
          rw [zero_add, hf1]
          exact not_isUpper_coe_of_mem ⟨by linarith [(abs_lt.mp hw).1], hwle⟩
        · change ((0 + localFlow t₂ w : ℝ) : S1) = ((0 + localFlow t₁ w : ℝ) : S1)
          rw [hf1, hf2]
    · intro m
      by_cases hm : isUpper m.2
      · -- Only w > 0 with [(reebG w - a₀)] = spiralClass m
        let c0 := liftS1 (spiralClass m)
        refine ((countable_range (fun k : ℤ => reebGInv (a₀ + c0 + k * (2 * Real.pi))))).mono ?_
        rintro w ⟨hw, hmw⟩
        have hw_eq : localFlow 0 w = w := localFlow_zero w (by linarith)
        have hmem : (((a₀ : S1), (w : S1)) : Torus2) ∈ reebF m := by
          simpa [e, flowChart, Φ, hw_eq] using hmw
        rcases hmem with ⟨_, hwu, hsc⟩ | ⟨hnm, _⟩
        · have hwpos : 0 < w := by
            by_contra hle
            exact not_isUpper_coe_of_mem ⟨by linarith [(abs_lt.mp hw).1], not_lt.mp hle⟩ hwu
          have hwI : w ∈ Ioo 0 Real.pi := ⟨hwpos, by linarith [(abs_lt.mp hw).2]⟩
          rw [spiralClass_mk hwI, ← coe_liftS1 (spiralClass m), eq_in_S1_iff] at hsc
          rcases hsc with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          dsimp only
          have : reebG w = a₀ + c0 + k * (2 * Real.pi) := by linarith
          rw [← this, reebGInv_reebG hwI]
        · exact absurd hm hnm
      · -- At most one w ≤ 0
        refine Set.Subsingleton.countable ?_
        rintro w₁ ⟨hw₁, hm₁⟩ w₂ ⟨hw₂, hm₂⟩
        have h1 : (((a₀ : S1), (w₁ : S1)) : Torus2) ∈ reebF m := by
          simpa [e, flowChart, Φ, localFlow_zero w₁ (by linarith)] using hm₁
        have h2 : (((a₀ : S1), (w₂ : S1)) : Torus2) ∈ reebF m := by
          simpa [e, flowChart, Φ, localFlow_zero w₂ (by linarith)] using hm₂
        have he1 : (w₁ : S1) = m.2 := by
          rcases h1 with ⟨hu, _⟩ | ⟨_, he⟩; exact absurd hu hm; exact he
        have he2 : (w₂ : S1) = m.2 := by
          rcases h2 with ⟨hu, _⟩ | ⟨_, he⟩; exact absurd hu hm; exact he
        exact eq_of_S1_eq_of_abs_sub_lt (he1.trans he2.symm)
          (by rw [abs_lt] at hw₁ hw₂ ⊢; constructor <;> linarith)
  · -- Subcase b₀ ∈ (0, π) or b₀ = π
    rcases lt_or_eq_of_le hb₀.2 with hlt | hpi_eq
    · -- Case 2: b₀ ∈ (0, π)
      have hb0I : b₀ ∈ Ioo 0 Real.pi := ⟨hpos, hlt⟩
      let s := min b₀ (Real.pi - b₀)
      have hs0 : 0 < s := lt_min hpos (sub_pos.mpr hlt)
      have hs : s ≤ Real.pi := (min_le_left _ _).trans hlt.le
      -- Explicit radius r via monotonicity of reebG on [b₀ - s/2, b₀ + s/2] ⊂ (0, π): zero filter overhead!
      have hs2_lo : b₀ - s / 2 ∈ Ioo 0 Real.pi :=
        ⟨by linarith [min_le_left b₀ (Real.pi - b₀)], by linarith [hs0]⟩
      have hs2_hi : b₀ + s / 2 ∈ Ioo 0 Real.pi :=
        ⟨by linarith [hs0], by linarith [min_le_right b₀ (Real.pi - b₀)]⟩
      let η := min (reebG b₀ - reebG (b₀ - s / 2)) (reebG (b₀ + s / 2) - reebG b₀)
      have hη0 : 0 < η := lt_min
        (sub_pos.mpr (reebG_strictMono hs2_lo hb0I (by linarith : b₀ - s / 2 < b₀)))
        (sub_pos.mpr (reebG_strictMono hb0I hs2_hi (by linarith : b₀ < b₀ + s / 2)))
      have hG_cont : ContinuousAt reebG b₀ :=
        (reebG_contDiffOn.continuousOn b₀ hb0I).continuousAt (isOpen_Ioo.mem_nhds hb0I)
      rcases Metric.continuousAt_iff.mp hG_cont (η / 2) (half_pos hη0) with ⟨δ, hδ0, hδ⟩
      let r := min (min (δ / 2) (η / 2)) (s / 2)
      have hr0 : 0 < r := lt_min (lt_min (half_pos hδ0) (half_pos hη0)) (half_pos hs0)
      have hrs : r < s := (min_le_right _ _).trans_lt (half_lt_self hs0)
      have hr : r ≤ Real.pi := hrs.le.trans hs
      have hbwI : ∀ y, |y| < s → b₀ + y ∈ Ioo 0 Real.pi := fun y hy => by
        rw [abs_lt] at hy
        exact ⟨by linarith [min_le_left b₀ (Real.pi - b₀)],
               by linarith [min_le_right b₀ (Real.pi - b₀)]⟩
      let Φ : ℝ → ℝ → ℝ := fun t w => reebGInv (reebG (b₀ + w) + t) - b₀
      let Ψ : ℝ → ℝ → ℝ := fun t y => reebGInv (reebG (b₀ + y) - t) - b₀
      have hΦ_bd : ∀ t w, |t| < r → |w| < r → |Φ t w| < s := by
        intro t w ht hw
        have hrδ : r < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ0)
        have hrη : r ≤ η / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hGw : |reebG (b₀ + w) - reebG b₀| < η / 2 := by
          have hd : dist (b₀ + w) b₀ < δ := by
            rw [Real.dist_eq, add_sub_cancel_left]; exact hw.trans hrδ
          simpa [Real.dist_eq] using hδ hd
        have htot : |(reebG (b₀ + w) + t) - reebG b₀| < η := by
          rw [abs_lt] at hGw ht ⊢
          exact ⟨by linarith, by linarith⟩
        have hlo : reebG (b₀ - s / 2) < reebG (b₀ + w) + t := by
          linarith [(abs_lt.mp htot).1, min_le_left (reebG b₀ - reebG (b₀ - s / 2)) (reebG (b₀ + s / 2) - reebG b₀)]
        have hhi : reebG (b₀ + w) + t < reebG (b₀ + s / 2) := by
          linarith [(abs_lt.mp htot).2, min_le_right (reebG b₀ - reebG (b₀ - s / 2)) (reebG (b₀ + s / 2) - reebG b₀)]
        have h1 : b₀ - s / 2 < reebGInv (reebG (b₀ + w) + t) := by
          simpa only [reebGInv_reebG hs2_lo] using reebGInv_strictMono hlo
        have h2 : reebGInv (reebG (b₀ + w) + t) < b₀ + s / 2 := by
          simpa only [reebGInv_reebG hs2_hi] using reebGInv_strictMono hhi
        exact abs_lt.mpr ⟨by dsimp only [Φ]; linarith, by dsimp only [Φ]; linarith⟩
      have hΦ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 q.2) {q | |q.1| < r ∧ |q.2| < r} :=
        (reebGInv_contDiff.comp_contDiffOn
          ((reebG_contDiffOn.comp (contDiff_const.add contDiff_snd).contDiffOn
            (fun q hq => hbwI q.2 (hq.2.trans hrs))).add contDiff_fst.contDiffOn)).sub
          contDiffOn_const
      have hΨ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2) {q | |q.1| < r ∧ |q.2| < s} :=
        (reebGInv_contDiff.comp_contDiffOn
          ((reebG_contDiffOn.comp (contDiff_const.add contDiff_snd).contDiffOn
            (fun q hq => hbwI q.2 hq.2)).sub contDiff_fst.contDiffOn)).sub
          contDiffOn_const
      have hleft : ∀ t y, |t| < r → |y| < s → |Ψ t y| < r → Φ t (Ψ t y) = y := fun _ y _ hy _ => by
        dsimp only [Φ, Ψ]
        rw [add_sub_cancel, reebG_reebGInv, sub_add_cancel, reebGInv_reebG (hbwI y hy),
          add_sub_cancel_left]
      have hright : ∀ t w, |t| < r → |w| < r → Ψ t (Φ t w) = w := fun _ w _ hw => by
        dsimp only [Φ, Ψ]
        rw [add_sub_cancel, reebG_reebGInv, add_sub_cancel_right,
          reebGInv_reebG (hbwI w (hw.trans hrs)), add_sub_cancel_left]
      let e := flowChart a₀ b₀ r s hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
      have hsm := flowChart_smooth a₀ b₀ r s hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
      have hp_mem : p ∈ e.source := by
        rw [hp_eq]
        refine ⟨⟨mem_circleChart_center a₀ r hr0 hr, mem_circleChart_center b₀ s hs0 hs⟩, ?_⟩
        have hca : circleChart a₀ r hr0 hr (a₀ : S1) = 0 := by
          simpa using circleChart_apply_coe a₀ r hr0 hr (t := 0) ⟨neg_lt_zero.mpr hr0, hr0⟩
        have hcb : circleChart b₀ s hs0 hs (b₀ : S1) = 0 := by
          simpa using circleChart_apply_coe b₀ s hs0 hs (t := 0) ⟨neg_lt_zero.mpr hs0, hs0⟩
        change |Ψ (circleChart a₀ r hr0 hr (a₀ : S1)) (circleChart b₀ s hs0 hs (b₀ : S1))| < r
        rw [hca, hcb]; dsimp only [Ψ]
        rw [add_zero, sub_zero, reebGInv_reebG hb0I, sub_self, abs_zero]; exact hr0
      refine ⟨e, hp_mem, mkFlat e r hr0 rfl hsm.1 hsm.2 ?_ ?_⟩
      · intro t₁ t₂ w _ _ _
        refine Or.inl ⟨?_, ?_, ?_⟩
        · show isUpper ((b₀ + Φ t₁ w : ℝ) : S1)
          dsimp only [Φ]; rw [add_sub_cancel]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
        · show isUpper ((b₀ + Φ t₂ w : ℝ) : S1)
          dsimp only [Φ]; rw [add_sub_cancel]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
        · show spiralClass (((a₀ + t₂ : ℝ) : S1), ((b₀ + Φ t₂ w : ℝ) : S1)) =
            spiralClass (((a₀ + t₁ : ℝ) : S1), ((b₀ + Φ t₁ w : ℝ) : S1))
          dsimp only [Φ]
          simp only [add_sub_cancel, spiralClass_mk (reebGInv_mem_Ioo _), reebG_reebGInv]
          congr 1; ring
      · intro m
        let c0 := liftS1 (spiralClass m)
        refine (countable_range (fun k : ℤ =>
            reebGInv (a₀ + c0 + k * (2 * Real.pi)) - b₀)).mono ?_
        rintro w ⟨hw, hmw⟩
        have hI : b₀ + w ∈ Ioo 0 Real.pi := hbwI w (hw.trans hrs)
        have h0w : b₀ + Φ 0 w = b₀ + w := by
          dsimp only [Φ]; rw [add_sub_cancel, add_zero, reebGInv_reebG hI]
        have hmem : (((a₀ : S1), ((b₀ + w : ℝ) : S1)) : Torus2) ∈ reebF m := by
          have heq : e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, w]) =
              (((a₀ : S1), ((b₀ + w : ℝ) : S1)) : Torus2) := by
            change (((a₀ + 0 : ℝ) : S1), ((b₀ + Φ 0 w : ℝ) : S1)) = _
            rw [add_zero, h0w]
          rwa [← heq]
        rcases hmem with ⟨_, _, hsc⟩ | ⟨hnm, h2⟩
        · rw [spiralClass_mk hI, ← coe_liftS1 (spiralClass m), eq_in_S1_iff] at hsc
          rcases hsc with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          dsimp only
          have hgw : reebG (b₀ + w) = a₀ + c0 + k * (2 * Real.pi) := by linarith
          rw [← hgw, reebGInv_reebG hI]; ring
        · exact absurd (h2 ▸ isUpper_coe_of_mem hI) hnm
    · -- Case 4: b₀ = π (mirror of Case 3 via π - b)
      have hr0 : (0 : ℝ) < 1 / 12 := by norm_num
      have hr : (1 / 12 : ℝ) ≤ Real.pi := by linarith
      have hs0 : (0 : ℝ) < 1 / 4 := by norm_num
      have hs : (1 / 4 : ℝ) ≤ Real.pi := by linarith
      let Φ : ℝ → ℝ → ℝ := fun t w => -localFlow (-t) (-w)
      let Ψ : ℝ → ℝ → ℝ := fun t y => -localFlow t (-y)
      have hΦ_bd : ∀ t w, |t| < 1 / 12 → |w| < 1 / 12 → |Φ t w| < 1 / 4 := fun t w ht hw => by
        dsimp only [Φ]; rw [abs_neg]
        exact localFlow_small (by rwa [abs_neg]) (by rwa [abs_neg])
      have hΦ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 q.2)
          {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 12} := by
        have hsub : MapsTo (fun q : ℝ × ℝ => (-q.1, -q.2))
            {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 12} {q | |q.1| < 1 / 4 ∧ |q.2| < 1 / 4} :=
          fun _ h => ⟨(abs_neg _).trans_lt (by linarith [h.1]),
                      (abs_neg _).trans_lt (by linarith [h.2])⟩
        exact (localFlow_contDiffOn.comp
          (contDiff_fst.neg.prodMk contDiff_snd.neg).contDiffOn hsub).neg
      have hΨ_df : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Ψ q.1 q.2)
          {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 4} := by
        have hsub : MapsTo (fun q : ℝ × ℝ => (q.1, -q.2))
            {q | |q.1| < 1 / 12 ∧ |q.2| < 1 / 4} {q | |q.1| < 1 / 4 ∧ |q.2| < 1 / 4} :=
          fun _ h => ⟨by linarith [h.1], (abs_neg _).trans_lt h.2⟩
        exact (localFlow_contDiffOn.comp
          (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn hsub).neg
      have hleft : ∀ t y, |t| < 1 / 12 → |y| < 1 / 4 → |Ψ t y| < 1 / 12 → Φ t (Ψ t y) = y := by
        intro t y ht hy hψ
        have hψ' : |localFlow t (-y)| < 1 / 4 := by
          dsimp only [Ψ] at hψ; rw [abs_neg] at hψ; linarith
        dsimp only [Φ, Ψ]
        rw [neg_neg, localFlow_neg_cancel (by linarith) (by rwa [abs_neg]) hψ', neg_neg]
      have hright : ∀ t w, |t| < 1 / 12 → |w| < 1 / 12 → Ψ t (Φ t w) = w := by
        intro t w ht hw
        dsimp only [Φ, Ψ]
        have hnt : |-t| < 1 / 12 := by rwa [abs_neg]
        have hnw : |-w| < 1 / 12 := by rwa [abs_neg]
        rw [neg_neg]
        have := localFlow_neg_cancel (t := -t) (b := -w) (by linarith) (by linarith)
          (localFlow_small hnt hnw)
        simpa using congrArg Neg.neg this
      let e := flowChart a₀ Real.pi (1 / 12) (1 / 4) hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
      have hsm := flowChart_smooth a₀ Real.pi (1 / 12) (1 / 4) hr0 hr hs0 hs Φ Ψ hΦ_bd hΦ_df hΨ_df hleft hright
      have hp_mem : p ∈ e.source := by
        rw [hp_eq, hpi_eq]
        refine ⟨⟨mem_circleChart_center _ _ _ _, mem_circleChart_center _ _ _ _⟩, ?_⟩
        have hca : circleChart a₀ (1 / 12) hr0 hr (a₀ : S1) = 0 := by
          simpa using circleChart_apply_coe a₀ (1 / 12) hr0 hr (t := 0) ⟨by linarith, hr0⟩
        have hcb : circleChart Real.pi (1 / 4) hs0 hs (Real.pi : S1) = 0 := by
          simpa using circleChart_apply_coe Real.pi (1 / 4) hs0 hs (t := 0) ⟨by linarith, hs0⟩
        rw [hca, hcb]; simp [Ψ, localFlow_zero]
      have hpi_sub_GInv : ∀ u : ℝ, Real.pi - reebGInv (-u) = reebGInv u := fun u => by
        unfold reebGInv; rw [Real.arsinh_neg, Real.arctan_neg]; ring
      refine ⟨e, hp_mem, mkFlat e (1 / 12) hr0 rfl hsm.1 hsm.2 ?_ ?_⟩
      · intro t₁ t₂ w ht₁ ht₂ hw
        by_cases hw0 : w < 0
        · have hnw0 : 0 < -w := by linarith
          have hf : ∀ t, |t| < 1 / 12 → Real.pi + Φ t w = reebGInv (reebG (Real.pi + w) + t) := by
            intro t ht
            dsimp only [Φ]
            have hnt4 : |-t| < 1 / 4 := by rw [abs_neg]; linarith
            rw [localFlow_of_pos hnt4 hnw0 (by linarith [(abs_lt.mp hw).1])]
            have : reebG (-w) + -t = -(reebG (Real.pi + w) + t) := by
              have h1 := reebG_pi_sub (b := -w)
              rw [sub_neg_eq_add] at h1; linarith
            rw [this]
            simpa [sub_eq_add_neg] using hpi_sub_GInv (reebG (Real.pi + w) + t)
          refine Or.inl ⟨?_, ?_, ?_⟩
          · change isUpper ((Real.pi + Φ t₁ w : ℝ) : S1)
            rw [hf t₁ ht₁]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
          · change isUpper ((Real.pi + Φ t₂ w : ℝ) : S1)
            rw [hf t₂ ht₂]; exact isUpper_coe_of_mem (reebGInv_mem_Ioo _)
          · change spiralClass (((a₀ + t₂ : ℝ) : S1), ((Real.pi + Φ t₂ w : ℝ) : S1)) =
              spiralClass (((a₀ + t₁ : ℝ) : S1), ((Real.pi + Φ t₁ w : ℝ) : S1))
            rw [hf t₁ ht₁, hf t₂ ht₂]
            simp only [spiralClass_mk (reebGInv_mem_Ioo _), reebG_reebGInv]
            congr 1; ring
        · have hwge : 0 ≤ w := not_lt.mp hw0
          have hf : ∀ t, Φ t w = w := fun t => by
            dsimp only [Φ]
            rw [localFlow_of_nonpos (by linarith) (by linarith [(abs_lt.mp hw).2]), neg_neg]
          have hshift : ((Real.pi + w : ℝ) : S1) = ((-Real.pi + w : ℝ) : S1) := by
            rw [eq_in_S1_iff]; refine ⟨1, ?_⟩; push_cast; ring
          refine Or.inr ⟨?_, ?_⟩
          · change ¬ isUpper ((Real.pi + Φ t₁ w : ℝ) : S1)
            rw [hf t₁, hshift]
            exact not_isUpper_coe_of_mem ⟨by linarith, by linarith [(abs_lt.mp hw).2]⟩
          · change ((Real.pi + Φ t₂ w : ℝ) : S1) = ((Real.pi + Φ t₁ w : ℝ) : S1)
            rw [hf t₁, hf t₂]
      · intro m
        have hΦ0 : ∀ w, |w| < 1 / 12 → Φ 0 w = w := fun w hw => by
          have hnw4 : |-w| < 1 / 4 := by rw [abs_neg]; linarith
          dsimp only [Φ]; rw [neg_zero, localFlow_zero (-w) hnw4, neg_neg]
        by_cases hm : isUpper m.2
        · let c0 := liftS1 (spiralClass m)
          refine ((countable_range (fun k : ℤ =>
              reebGInv (a₀ + c0 + k * (2 * Real.pi)) - Real.pi))).mono ?_
          rintro w ⟨hw, hmw⟩
          have hmem : (((a₀ : S1), ((Real.pi + w : ℝ) : S1)) : Torus2) ∈ reebF m := by
            have : e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, w]) =
                (((a₀ : S1), ((Real.pi + w : ℝ) : S1)) : Torus2) := by
              change (((a₀ + 0 : ℝ) : S1), ((Real.pi + Φ 0 w : ℝ) : S1)) = _
              rw [add_zero, hΦ0 w hw]
            rwa [← this]
          rcases hmem with ⟨_, hwu, hsc⟩ | ⟨hnm, _⟩
          · have hwneg : w < 0 := by
              by_contra hge
              have hshift : ((Real.pi + w : ℝ) : S1) = ((-Real.pi + w : ℝ) : S1) := by
                rw [eq_in_S1_iff]; refine ⟨1, ?_⟩; push_cast; ring
              rw [hshift] at hwu
              exact not_isUpper_coe_of_mem
                ⟨by linarith [not_lt.mp hge], by linarith [(abs_lt.mp hw).2]⟩ hwu
            have hI : Real.pi + w ∈ Ioo 0 Real.pi := ⟨by linarith [(abs_lt.mp hw).1], by linarith⟩
            rw [spiralClass_mk hI, ← coe_liftS1 (spiralClass m), eq_in_S1_iff] at hsc
            rcases hsc with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            dsimp only
            have : reebG (Real.pi + w) = a₀ + c0 + k * (2 * Real.pi) := by linarith
            rw [← this, reebGInv_reebG hI]; ring
          · exact absurd hm hnm
        · refine Set.Subsingleton.countable ?_
          rintro w₁ ⟨hw₁, hm₁⟩ w₂ ⟨hw₂, hm₂⟩
          have get2 : ∀ w, |w| < 1 / 12 →
              e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, w]) ∈ reebF m →
              ((Real.pi + w : ℝ) : S1) = m.2 := fun w hw hmw => by
            have hmem : (((a₀ : S1), ((Real.pi + w : ℝ) : S1)) : Torus2) ∈ reebF m := by
              have : e.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, w]) =
                  (((a₀ : S1), ((Real.pi + w : ℝ) : S1)) : Torus2) := by
                change (((a₀ + 0 : ℝ) : S1), ((Real.pi + Φ 0 w : ℝ) : S1)) = _
                rw [add_zero, hΦ0 w hw]
              rwa [← this]
            rcases hmem with ⟨hu, _⟩ | ⟨_, he⟩; exact absurd hu hm; exact he
          have h1 := eq_of_S1_eq_of_abs_sub_lt ((get2 w₁ hw₁ hm₁).trans (get2 w₂ hw₂ hm₂).symm)
            (by rw [abs_lt] at hw₁ hw₂ ⊢; constructor <;> linarith)
          linarith

/-! ### Part 4: Connected 1D smooth immersed leaf structures on each `reebF m` -/

/-- A preconnected subset of `ℝ` that is countable is a subsingleton. -/
lemma eq_of_mem_preconnected_countable {A : Set ℝ} (hpre : IsPreconnected A) (hcnt : A.Countable)
    {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) : a = b := by
  have not_cnt : ∀ {u v : ℝ}, u < v → ¬ (Ioo u v).Countable := by
    intro u v huv hc
    let emb : ℝ → ℝ := fun t => (u + v) / 2 + ((v - u) / Real.pi) * Real.arctan t
    have hmem : ∀ t : ℝ, emb t ∈ Ioo u v := fun t => by
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      have hpos : 0 < (v - u) / Real.pi := div_pos (sub_pos.mpr huv) Real.pi_pos
      have hm1 : ((v - u) / Real.pi) * (-(Real.pi / 2)) < ((v - u) / Real.pi) * Real.arctan t :=
        mul_lt_mul_of_pos_left h1 hpos
      have hm2 : ((v - u) / Real.pi) * Real.arctan t < ((v - u) / Real.pi) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left h2 hpos
      have he1 : ((v - u) / Real.pi) * (-(Real.pi / 2)) = -(v - u) / 2 := by
        field_simp [Real.pi_pos.ne']
      have he2 : ((v - u) / Real.pi) * (Real.pi / 2) = (v - u) / 2 := by
        field_simp [Real.pi_pos.ne']
      exact ⟨by dsimp [emb]; linarith, by dsimp [emb]; linarith⟩
    have hinj : Function.Injective emb := fun t₁ t₂ h => by
      have hne : (v - u) / Real.pi ≠ 0 := (div_pos (sub_pos.mpr huv) Real.pi_pos).ne'
      exact Real.arctan_strictMono.injective (mul_left_cancel₀ hne (by dsimp [emb] at h; linarith))
    have hR : (univ : Set ℝ).Countable :=
      (hc.preimage hinj).mono fun t _ => hmem t
    exact Cardinal.not_countable_real hR
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_cnt hlt (hcnt.mono (Ioo_subset_Icc_self.trans (hpre.ordConnected.out ha hb)))
  · exact not_cnt hgt (hcnt.mono (Ioo_subset_Icc_self.trans (hpre.ordConnected.out hb ha)))

/-- Pull back a `1`-manifold structure along a bijection `γ : X ≃ L` from a connected `1`-manifold
`X` that immerses smoothly into `Torus2`, and automatically deduce openness of flat-chart plaques. -/
lemma leaf_structure_of_equiv {m : Torus2} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (E 1) X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [IsManifold (𝓡 1) ∞ X]
    (γ : X ≃ reebF m)
    (hγ_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ (fun x : X => (γ x).1))
    (hγ_imm : ∀ x : X, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun y : X => (γ y).1) x)) :
    ∃ (tL : TopologicalSpace (reebF m)) (cL : @ChartedSpace (E 1) _ (reebF m) tL),
      letI : TopologicalSpace (reebF m) := tL
      letI : ChartedSpace (E 1) (reebF m) := cL
      T2Space (reebF m) ∧ SecondCountableTopology (reebF m) ∧ ConnectedSpace (reebF m) ∧
        IsManifold (𝓡 1) ∞ (reebF m) ∧
        ContMDiff (𝓡 1) (𝓡 2) ∞ (Subtype.val : reebF m → Torus2) ∧
        (∀ x : reebF m, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : reebF m → Torus2) x)) ∧
        ∀ e : OpenPartialHomeomorph Torus2 (E 2),
          IsFlatChartFor 2 1 reebF e →
          ∀ c : {i : Fin 2 // 1 ≤ i.1} → ℝ,
            IsOpen {x : reebF m | x.1 ∈ e.source ∧
              ∀ i : {i : Fin 2 // 1 ≤ i.1}, e x.1 i.1 = c i} := by
  let tX : TopologicalSpace X := inferInstance
  let tL : TopologicalSpace (reebF m) := TopologicalSpace.induced γ.symm tX
  let _ : TopologicalSpace (reebF m) := tL
  let hγ : X ≃ₜ reebF m :=
    { toEquiv := γ
      continuous_toFun := continuous_induced_rng.mpr (by
        change @Continuous X X tX tX (fun x => γ.symm (γ x))
        have h : (fun x : X => γ.symm (γ x)) = fun x => x := funext γ.symm_apply_apply
        rw [h]; exact @continuous_id' X tX)
      continuous_invFun := continuous_induced_dom }
  let cL : ChartedSpace (E 1) (reebF m) :=
    { atlas := {f | ∃ g ∈ atlas (E 1) X, f = hγ.symm.toOpenPartialHomeomorph.trans g}
      chartAt y := hγ.symm.toOpenPartialHomeomorph.trans (chartAt (E 1) (hγ.symm y))
      mem_chart_source y := ⟨trivial, mem_chart_source (E 1) (hγ.symm y)⟩
      chart_mem_atlas y := ⟨chartAt (E 1) (hγ.symm y), chart_mem_atlas _ _, rfl⟩ }
  let _ : ChartedSpace (E 1) (reebF m) := cL
  have hman : IsManifold (𝓡 1) ∞ (reebF m) :=
    { compatible := by
        rintro f₁ f₂ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
        have h12 := StructureGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 1)) hg₁ hg₂
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h12 ⊢
        refine ⟨?_, ?_⟩
        · convert h12.1 using 1 <;> (ext x; simp [hγ])
        · convert h12.2 using 1 <;> (ext x; simp [hγ]) }
  have hγ_mdiff : ContMDiff (𝓡 1) (𝓡 1) ∞ hγ := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨hγ.continuous.continuousAt, ?_⟩
    have hid : ContDiffWithinAt ℝ ∞ (id : E 1 → E 1) (range (𝓡 1)) (extChartAt (𝓡 1) x x) :=
      contDiff_id.contDiffAt.contDiffWithinAt
    refine hid.congr_of_eventuallyEq ?_ ?_
    · apply nhdsWithin_le_nhds
      filter_upwards [(chartAt (E 1) x).open_target.mem_nhds
        ((chartAt (E 1) x).map_source (mem_chart_source (E 1) x))] with z hz
      change chartAt (E 1) (hγ.symm (hγ x)) (hγ.symm (hγ ((chartAt (E 1) x).symm z))) = z
      simp only [Homeomorph.symm_apply_apply]
      exact (chartAt (E 1) x).right_inv hz
    · change chartAt (E 1) (hγ.symm (hγ x)) (hγ.symm (hγ ((chartAt (E 1) x).symm
        (chartAt (E 1) x x)))) = chartAt (E 1) x x
      simp only [Homeomorph.symm_apply_apply,
        (chartAt (E 1) x).left_inv (mem_chart_source (E 1) x)]
  have hγsymm_mdiff : ContMDiff (𝓡 1) (𝓡 1) ∞ hγ.symm := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨hγ.symm.continuous.continuousAt, ?_⟩
    have hid : ContDiffWithinAt ℝ ∞ (id : E 1 → E 1) (range (𝓡 1)) (extChartAt (𝓡 1) y y) :=
      contDiff_id.contDiffAt.contDiffWithinAt
    refine hid.congr_of_eventuallyEq ?_ ?_
    · apply nhdsWithin_le_nhds
      filter_upwards [(chartAt (E 1) (hγ.symm y)).open_target.mem_nhds
        ((chartAt (E 1) (hγ.symm y)).map_source (mem_chart_source (E 1) (hγ.symm y)))] with z hz
      change chartAt (E 1) (hγ.symm y) (hγ.symm (hγ ((chartAt (E 1) (hγ.symm y)).symm z))) = z
      rw [Homeomorph.symm_apply_apply, (chartAt (E 1) (hγ.symm y)).right_inv hz]
    · change chartAt (E 1) (hγ.symm y) (hγ.symm (hγ ((chartAt (E 1) (hγ.symm y)).symm
        (chartAt (E 1) (hγ.symm y) (hγ.symm y))))) = chartAt (E 1) (hγ.symm y) (hγ.symm y)
      rw [Homeomorph.symm_apply_apply,
        (chartAt (E 1) (hγ.symm y)).left_inv (mem_chart_source (E 1) (hγ.symm y))]
  have hval : ContMDiff (𝓡 1) (𝓡 2) ∞ (Subtype.val : reebF m → Torus2) := by
    have : (Subtype.val : reebF m → Torus2) = (fun x : X => (γ x).1) ∘ hγ.symm := by
      funext y; exact congrArg Subtype.val (γ.apply_symm_apply y).symm
    rw [this]; exact hγ_smooth.comp hγsymm_mdiff
  have himm : ∀ y : reebF m,
      Function.Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : reebF m → Torus2) y) := by
    intro y
    let x := hγ.symm y
    have hxy : hγ x = y := hγ.apply_symm_apply y
    have hcomp : mfderiv (𝓡 1) (𝓡 2) (fun z : X => (γ z).1) x =
        (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : reebF m → Torus2) (hγ x)).comp
          (mfderiv (𝓡 1) (𝓡 1) hγ x) := by
      have hfn : (fun z : X => (γ z).1) = (Subtype.val : reebF m → Torus2) ∘ hγ := rfl
      have hvy : MDifferentiableAt (𝓡 1) (𝓡 2) (Subtype.val : reebF m → Torus2) (hγ x) :=
        hxy.symm ▸ (hval y).mdifferentiableAt (by simp)
      exact hfn ▸ mfderiv_comp x hvy ((hγ_mdiff x).mdifferentiableAt (by simp))
    have hsurj : Function.Surjective (mfderiv (𝓡 1) (𝓡 1) hγ x) := by
      intro v
      refine ⟨mfderiv (𝓡 1) (𝓡 1) hγ.symm y v, ?_⟩
      have hgx : MDifferentiableAt (𝓡 1) (𝓡 1) hγ (hγ.symm y) :=
        (hγ_mdiff x).mdifferentiableAt (by simp)
      have hid : (mfderiv (𝓡 1) (𝓡 1) hγ x).comp
          (mfderiv (𝓡 1) (𝓡 1) hγ.symm y) = ContinuousLinearMap.id ℝ _ := by
        change (mfderiv (𝓡 1) (𝓡 1) hγ (hγ.symm y)).comp
          (mfderiv (𝓡 1) (𝓡 1) hγ.symm y) = _
        rw [← mfderiv_comp y hgx ((hγsymm_mdiff y).mdifferentiableAt (by simp))]
        have : (hγ : X → reebF m) ∘ (hγ.symm : reebF m → X) = id := funext hγ.apply_symm_apply
        rw [this, mfderiv_id]
      exact DFunLike.congr_fun hid v
    intro v₁ v₂ hv
    rcases hsurj v₁ with ⟨u₁, rfl⟩
    rcases hsurj v₂ with ⟨u₂, rfl⟩
    have h12 : mfderiv (𝓡 1) (𝓡 2) (fun z : X => (γ z).1) x u₁ =
        mfderiv (𝓡 1) (𝓡 2) (fun z : X => (γ z).1) x u₂ := by
      rw [hcomp]
      exact hxy ▸ hv
    rw [hγ_imm x h12]
  refine ⟨tL, cL, hγ.t2Space, hγ.symm.secondCountableTopology,
    hγ.surjective.connectedSpace hγ.continuous,
    hman, hval, himm, ?_⟩
  -- Openness of every flat-chart plaque in L (Baire category on the countable union of closed slices!)
  intro e ⟨⟨r, hr0, htarg⟩, he_sm, _, hflat⟩ c
  rw [isOpen_iff_mem_nhds]
  intro y₀ ⟨hy₀s, hy₀c⟩
  -- U := {y : reebF m | y.1 ∈ e.source} is open in reebF m, and f(y) := e y.1 1 is smooth
  -- with countable image C_m; a smooth function on a connected open interval in X with countable
  -- image is locally constant (Intermediate Value Theorem!!)!
  let U : Set (reebF m) := {y | y.1 ∈ e.source}
  have hU_open : IsOpen U := e.open_source.preimage hval.continuous
  have hf_cont : ContinuousOn (fun y : reebF m => e y.1 1) U :=
    ((EuclideanSpace.proj 1).continuous.comp_continuousOn he_sm.continuousOn).comp
      hval.continuous.continuousOn (fun y hy => hy)
  -- Pick a connected open neighborhood W ⊆ U of y₀ using chartAt (E 1) y₀
  let ch := chartAt (E 1) y₀
  have hch_nhds : ch.source ∩ U ∈ 𝓝 y₀ :=
    (ch.open_source.inter hU_open).mem_nhds ⟨mem_chart_source _ y₀, hy₀s⟩
  have himg_nhds : ch.target ∩ ch.symm ⁻¹' U ∈ 𝓝 (ch y₀) :=
    (ch.continuousOn_invFun.isOpen_inter_preimage ch.open_target hU_open).mem_nhds
      ⟨ch.map_source (mem_chart_source _ y₀),
       by show ch.symm (ch y₀) ∈ U; rw [ch.left_inv (mem_chart_source _ y₀)]; exact hy₀s⟩
  rcases Metric.mem_nhds_iff.mp himg_nhds with ⟨ε, hε0, hε⟩
  have hconn : IsConnected (Metric.ball (ch y₀) ε) :=
    (convex_ball (ch y₀) ε).isConnected (Metric.nonempty_ball.mpr hε0)
  let W : Set (reebF m) := ch.symm '' Metric.ball (ch y₀) ε
  have hW_sub_U : W ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; exact (hε hz).2
  have hW_nhds : W ∈ 𝓝 y₀ := by
    have hsub : ch.source ∩ ch ⁻¹' Metric.ball (ch y₀) ε ⊆ W := by
      intro y ⟨hys, hyb⟩
      exact ⟨ch y, hyb, ch.left_inv hys⟩
    exact Filter.mem_of_superset
      ((ch.continuousOn.isOpen_inter_preimage ch.open_source Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source _ y₀, Metric.mem_ball_self hε0⟩) hsub
  have hW_conn : IsConnected W :=
    hconn.image ch.symm (ch.continuousOn_invFun.mono fun z hz => (hε hz).1)
  -- The image (fun y => e y.1 1) '' W is connected (hence an interval) and countable, so singleton!
  have himg_conn : IsPreconnected ((fun y : reebF m => e y.1 1) '' W) :=
    hW_conn.isPreconnected.image _ (hf_cont.mono hW_sub_U)
  have himg_cnt : ((fun y : reebF m => e y.1 1) '' W).Countable := by
    let proj : ({i : Fin 2 // 1 ≤ i.1} → ℝ) → ℝ := fun d => d ⟨1, le_rfl⟩
    refine ((hflat m).2.image proj).mono ?_
    rintro _ ⟨y, hyW, rfl⟩
    refine ⟨fun i => e y.1 i.1, ⟨y.1, ⟨y.2, hW_sub_U hyW⟩, fun _ => rfl⟩, rfl⟩
  filter_upwards [hW_nhds] with y hyW
  refine ⟨hW_sub_U hyW, ?_⟩
  rintro ⟨i, hi⟩
  have hi1 : i = 1 := by omega
  subst hi1
  have hy₀W : y₀ ∈ W :=
    ⟨ch y₀, Metric.mem_ball_self hε0, ch.left_inv (mem_chart_source _ y₀)⟩
  have h1 : e y.1 1 ∈ (fun z : reebF m => e z.1 1) '' W := ⟨y, hyW, rfl⟩
  have h0 : e y₀.1 1 ∈ (fun z : reebF m => e z.1 1) '' W := ⟨y₀, hy₀W, rfl⟩
  rw [eq_of_mem_preconnected_countable himg_conn himg_cnt h1 h0, hy₀c ⟨1, le_rfl⟩]

/-- 1D smooth manifold structure on `S1` (for the compact circle leaves). -/
noncomputable def s1Chart (a₀ : ℝ) : OpenPartialHomeomorph S1 (E 1) :=
  let ec := circleChart a₀ (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
  have hec_t : ec.target = Ioo (-(Real.pi / 2)) (Real.pi / 2) := rfl
  { toFun := fun z => (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![ec z]
    invFun := fun x => ec.symm (x 0)
    source := ec.source
    target := {x : E 1 | |x 0| < Real.pi / 2}
    map_source' := fun z hz => abs_lt.mpr (hec_t ▸ ec.map_source hz)
    map_target' := fun x hx => ec.map_target (hec_t.symm ▸ abs_lt.mp hx)
    left_inv' := fun z hz => ec.left_inv hz
    right_inv' := fun x hx => by
      ext i; fin_cases i; exact ec.right_inv (hec_t.symm ▸ abs_lt.mp hx)
    open_source := ec.open_source
    open_target := isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const
    continuousOn_toFun :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn <|
        continuousOn_pi.mpr fun i => by fin_cases i; exact ec.continuousOn
    continuousOn_invFun := ec.continuousOn_invFun.comp
      (EuclideanSpace.proj 0).continuous.continuousOn (fun x hx => hec_t.symm ▸ abs_lt.mp hx) }

noncomputable instance instChartedS1 : ChartedSpace (E 1) S1 where
  atlas := {e | ∃ a : ℝ, e = s1Chart a}
  chartAt z := s1Chart (liftS1 z)
  mem_chart_source z := by
    simpa [s1Chart] using mem_circleChart_center (liftS1 z) (Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos])
  chart_mem_atlas z := ⟨liftS1 z, rfl⟩

instance instIsManifoldS1 : IsManifold (𝓡 1) ∞ S1 :=
  { compatible := by
      have aux : ∀ a₁ a₂ : ℝ, ContDiffOn ℝ ∞ ((s1Chart a₂) ∘ (s1Chart a₁).symm)
          ((s1Chart a₁).target ∩ (s1Chart a₁).symm ⁻¹' (s1Chart a₂).source) := by
        intro a₁ a₂
        rw [contDiffOn_piLp]; intro i; fin_cases i
        have htr := circleChart_transition_contDiffOn a₁ (Real.pi / 2) a₂ (Real.pi / 2)
          (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])
        refine (htr.comp (EuclideanSpace.proj 0).contDiff.contDiffOn ?_).congr ?_
        · rintro x ⟨hx1, hx2⟩
          exact ⟨hx2, abs_lt.mp (show |x 0| < Real.pi / 2 from hx1)⟩
        · intro x _; rfl
      rintro e₁ e₂ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      exact ⟨by simpa [contDiffPregroupoid, Function.comp_def] using aux a₁ a₂,
             by simpa [contDiffPregroupoid, Function.comp_def] using aux a₂ a₁⟩ }

instance instConnectedS1 : ConnectedSpace S1 :=
  Function.Surjective.connectedSpace (f := fun t : ℝ => (t : S1))
    (fun z => ⟨liftS1 z, coe_liftS1 z⟩) continuous_quotient_mk'

instance instSecondCountableS1 : SecondCountableTopology S1 := by
  let mk : ℝ → S1 := fun t => (t : S1)
  have hopen : IsOpenMap mk :=
    @QuotientAddGroup.isOpenMap_coe ℝ _ _ _ (AddSubgroup.zmultiples (2 * Real.pi))
  rcases TopologicalSpace.exists_countable_basis ℝ with ⟨B, hB_cnt, _, hB_basis⟩
  have hB_open : ∀ u ∈ B, IsOpen u := fun u hu => hB_basis.isOpen hu
  refine ⟨⟨(fun u : Set ℝ => mk '' u) '' B, hB_cnt.image _,
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hopen u (hB_open u hu)
  · intro z V hzV hV
    have hpre : mk ⁻¹' V ∈ 𝓝 (liftS1 z) :=
      (hV.preimage continuous_quotient_mk').mem_nhds
        (by show mk (liftS1 z) ∈ V; dsimp only [mk]; rwa [coe_liftS1])
    obtain ⟨u, huB, hzu, huV⟩ := hB_basis.mem_nhds_iff.mp hpre
    exact ⟨mk '' u, ⟨u, huB, rfl⟩, ⟨liftS1 z, hzu, coe_liftS1 z⟩, image_subset_iff.mpr huV⟩

lemma reebF_isRegularSmoothFoliation : IsRegularSmoothFoliation 2 1 reebF := by
  refine ⟨by decide, reebF_refl, fun _ _ h => reebF_eq_of_mem h, reebF_flat_charts, ?_⟩
  intro m
  by_cases hm : isUpper m.2
  · -- Noncompact spiral leaf parametrized by E 1 ≃ reebF m
    let c0 := liftS1 (spiralClass m)
    let f : E 1 → Torus2 := fun x => (((x 0 : ℝ) : S1), ((reebGInv (c0 + x 0) : ℝ) : S1))
    have hf_mem : ∀ x : E 1, f x ∈ reebF m := fun x => by
      refine Or.inl ⟨hm, isUpper_coe_of_mem (reebGInv_mem_Ioo _), ?_⟩
      dsimp [f]
      rw [spiralClass_mk (reebGInv_mem_Ioo _), reebG_reebGInv, add_sub_cancel_right, coe_liftS1]
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ h
      have h2 : ((reebGInv (c0 + x₁ 0) : ℝ) : S1) = ((reebGInv (c0 + x₂ 0) : ℝ) : S1) :=
        congrArg Prod.snd h
      have hI1 := reebGInv_mem_Ioo (c0 + x₁ 0)
      have hI2 := reebGInv_mem_Ioo (c0 + x₂ 0)
      have heq := eq_of_S1_eq_of_abs_sub_lt h2
        (by rw [abs_lt]; constructor <;> linarith [hI1.1, hI1.2, hI2.1, hI2.2])
      have := reebGInv_strictMono.injective heq
      ext i; fin_cases i
      change x₁ 0 = x₂ 0; linarith
    have hf_surj : ∀ q : reebF m, ∃ x : E 1, f x = q.1 := by
      rintro ⟨⟨qa, qb⟩, hqm⟩
      rcases hqm with ⟨_, hqu, hsc⟩ | ⟨hnm, _⟩
      · have hbI : repS1 qb ∈ Ioo 0 Real.pi := hqu
        have hq_eq : (qa, qb) = (qa, ((repS1 qb : ℝ) : S1)) :=
          Prod.ext rfl (coe_repS1 qb).symm
        let t : ℝ := reebG (repS1 qb) - c0
        refine ⟨(WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t], ?_⟩
        have hbt : reebGInv (c0 + t) = repS1 qb := by
          dsimp [t]; rw [add_sub_cancel, reebGInv_reebG hbI]
        have hat : ((t : ℝ) : S1) = qa := by
          have hsc' : ((reebG (repS1 qb) : ℝ) : S1) - qa = ((c0 : ℝ) : S1) := by
            dsimp only [c0]; rw [coe_liftS1]; simpa only [spiralClass] using hsc
          have ht_mk : ((t : ℝ) : S1) = ((reebG (repS1 qb) : ℝ) : S1) - ((c0 : ℝ) : S1) := rfl
          rw [ht_mk, ← hsc']; abel
        exact Prod.ext hat (by change ((reebGInv (c0 + t) : ℝ) : S1) = qb; rw [hbt, coe_repS1])
      · exact absurd hm hnm
    let γ : E 1 ≃ reebF m := Equiv.ofBijective (fun x => ⟨f x, hf_mem x⟩)
      ⟨fun x₁ x₂ h => hf_inj (congrArg Subtype.val h),
       fun q => let ⟨x, hx⟩ := hf_surj q; ⟨x, Subtype.ext hx⟩⟩
    have hf_sm : ContMDiff (𝓡 1) (𝓡 2) ∞ f :=
      contMDiff_mk_torus (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        (reebGInv_contDiff.comp
          (contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff))
    have hf_imm : ∀ x : E 1, Function.Injective (mfderiv (𝓡 1) (𝓡 2) f x) := by
      intro x
      -- Post-compose with smooth local first-coordinate chart around f x: recovers x 0 - x₀ 0!
      let ea := circleChart (x 0) (Real.pi / 2) (by positivity) (by linarith [Real.pi_pos])
      let ch := torusBoxChart (x 0) (reebGInv (c0 + x 0)) (Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
      have hfx : f x ∈ ch.source :=
        ⟨mem_circleChart_center _ _ _ _, mem_circleChart_center _ _ _ _⟩
      have hch_at : ContMDiffAt (𝓡 2) (𝓡 2) ∞ ch (f x) :=
        (torusBoxChart_contMDiffOn _ _ _ _ _ (f x) hfx).contMDiffAt (ch.open_source.mem_nhds hfx)
      have hproj : ContMDiffAt (𝓡 2) (𝓡 1) ∞
          (fun y : E 2 => (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![y 0]) (ch (f x)) := by
        have hcd : ContDiff ℝ ∞ (fun y : E 2 => (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![y 0]) := by
          rw [contDiff_piLp]; intro i; fin_cases i
          exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        exact hcd.contDiffAt.contMDiffAt
      let g : Torus2 → E 1 := fun p => (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![(ch p) 0]
      have hg_at : ContMDiffAt (𝓡 2) (𝓡 1) ∞ g (f x) := hproj.comp (f x) hch_at
      have hgf : g ∘ f =ᶠ[𝓝 x] (fun y : E 1 => y - x) := by
        have hnhds : {y : E 1 | |y 0 - x 0| < Real.pi / 2} ∈ 𝓝 x :=
          (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj 0).continuous.sub continuous_const))
            continuous_const).mem_nhds (by simp; positivity)
        filter_upwards [hnhds] with y hy
        ext i; fin_cases i
        change ea ((y 0 : ℝ) : S1) = y 0 - x 0
        have heq : (y 0 : ℝ) = x 0 + (y 0 - x 0) := by ring
        conv_lhs => rw [heq]
        have hy' : |y 0 - x 0| < Real.pi / 2 := hy
        exact circleChart_apply_coe (x 0) (Real.pi / 2) _ _ (abs_lt.mp hy')
      have hcomp : (mfderiv (𝓡 2) (𝓡 1) g (f x)).comp (mfderiv (𝓡 1) (𝓡 2) f x) =
          ContinuousLinearMap.id ℝ (E 1) := by
        rw [← mfderiv_comp x (hg_at.mdifferentiableAt (by simp))
          ((hf_sm x).mdifferentiableAt (by simp)),
          Filter.EventuallyEq.mfderiv_eq hgf]
        have hd : HasFDerivAt (fun y : E 1 => y - x) (ContinuousLinearMap.id ℝ (E 1)) x :=
          (hasFDerivAt_id x).sub_const x
        exact hd.hasMFDerivAt.mfderiv
      intro v₁ v₂ hv
      have h : ((mfderiv (𝓡 2) (𝓡 1) g (f x)).comp (mfderiv (𝓡 1) (𝓡 2) f x)) v₁ =
          ((mfderiv (𝓡 2) (𝓡 1) g (f x)).comp (mfderiv (𝓡 1) (𝓡 2) f x)) v₂ := by
        simp [hv]
      rwa [hcomp] at h
    exact leaf_structure_of_equiv γ hf_sm hf_imm
  · -- Compact horizontal circle leaf parametrized by S1 ≃ reebF m
    let f : S1 → Torus2 := fun z => (z, m.2)
    have hf_mem : ∀ z : S1, f z ∈ reebF m := fun z => Or.inr ⟨hm, rfl⟩
    let γ : S1 ≃ reebF m :=
      { toFun := fun z => ⟨f z, hf_mem z⟩
        invFun := fun q => q.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨qa, qb⟩, hq⟩ => by
          apply Subtype.ext
          rcases hq with ⟨hu, _⟩ | ⟨_, h2⟩
          · exact absurd hu hm
          · exact Prod.ext rfl h2.symm }
    have hf_sm : ContMDiff (𝓡 1) (𝓡 2) ∞ f := by
      intro z
      rw [contMDiffAt_iff]
      refine ⟨(continuous_id.prodMk continuous_const).continuousAt, ?_⟩
      have hcd : ContDiff ℝ ∞ (fun x : E 1 =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, (0 : ℝ)]) := by
        rw [contDiff_piLp]; intro i; fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact contDiff_const
      have hsub : ∀ x ∈ (chartAt (E 1) z).target,
          (extChartAt (𝓡 2) (f z) ∘ f ∘ (extChartAt (𝓡 1) z).symm) x =
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, (0 : ℝ)] := by
        intro x hx
        have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
        have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
        ext i; fin_cases i
        · change circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le
            ((circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le).symm (x 0)) = x 0
          have hx0' : |x 0| < Real.pi / 2 := hx
          exact (circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le).right_inv (abs_lt.mp hx0')
        · change circleChart (liftS1 m.2) (Real.pi / 2) hpi2 hpi2_le m.2 = 0
          conv_lhs => rw [← coe_liftS1 m.2]
          simpa using circleChart_apply_coe (liftS1 m.2) (Real.pi / 2) hpi2 hpi2_le (t := 0)
            ⟨neg_lt_zero.mpr hpi2, hpi2⟩
      have hx0 : extChartAt (𝓡 1) z z ∈ (chartAt (E 1) z).target :=
        (chartAt (E 1) z).map_source (mem_chart_source _ z)
      refine hcd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (Filter.mem_of_superset
          ((chartAt (E 1) z).open_target.mem_nhds hx0) hsub))
        (hsub _ hx0)
    have hf_imm : ∀ z : S1, Function.Injective (mfderiv (𝓡 1) (𝓡 2) f z) := by
      intro z
      let g : Torus2 → S1 := Prod.fst
      have hg_at : ContMDiffAt (𝓡 2) (𝓡 1) ∞ g (f z) := by
        rw [contMDiffAt_iff]
        refine ⟨continuous_fst.continuousAt, ?_⟩
        have hcd : ContDiff ℝ ∞ (fun y : E 2 => (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![y 0]) := by
          rw [contDiff_piLp]; intro i; fin_cases i
          exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        have hsub : ∀ y ∈ (chartAt (E 2) (f z)).target,
            (extChartAt (𝓡 1) (g (f z)) ∘ g ∘ (extChartAt (𝓡 2) (f z)).symm) y =
              (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![y 0] := by
          intro y hy
          have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
          have hpi2_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
          have hy0 : |y 0| < Real.pi / 2 := hy 0
          ext i; fin_cases i
          change circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le
            ((circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le).symm (y 0)) = y 0
          exact (circleChart (liftS1 z) (Real.pi / 2) hpi2 hpi2_le).right_inv (abs_lt.mp hy0)
        have hy0 : extChartAt (𝓡 2) (f z) (f z) ∈ (chartAt (E 2) (f z)).target :=
          (chartAt (E 2) (f z)).map_source (mem_chart_source _ (f z))
        exact hcd.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
          (nhdsWithin_le_nhds (Filter.mem_of_superset
            ((chartAt (E 2) (f z)).open_target.mem_nhds hy0) hsub))
          (hsub _ hy0)
      have hcomp : (mfderiv (𝓡 2) (𝓡 1) g (f z)).comp (mfderiv (𝓡 1) (𝓡 2) f z) =
          ContinuousLinearMap.id ℝ (E 1) := by
        rw [← mfderiv_comp z (hg_at.mdifferentiableAt (by simp))
          ((hf_sm z).mdifferentiableAt (by simp))]
        exact mfderiv_id
      intro v₁ v₂ hv
      have h : ((mfderiv (𝓡 2) (𝓡 1) g (f z)).comp (mfderiv (𝓡 1) (𝓡 2) f z)) v₁ =
          ((mfderiv (𝓡 2) (𝓡 1) g (f z)).comp (mfderiv (𝓡 1) (𝓡 2) f z)) v₂ := by
        simp [hv]
      rwa [hcomp] at h
    exact leaf_structure_of_equiv γ hf_sm hf_imm

/-! ### Part 5: `foliationGraph reebF` is NOT an immersed submanifold of `Torus2 × Torus2` -/

lemma mem_foliationGraph_iff (p : Torus2 × Torus2) :
    p ∈ foliationGraph reebF ↔ p.2 ∈ reebF p.1 := by
  simp [foliationGraph]

/-- A Lipschitz image of `[0, 1]^d` (`d ≤ 2`) in `Fin 3 → ℝ` has Lebesgue volume `0`. -/
lemma volume_lipschitz_cube_eq_zero {d : ℕ} (hd : d ≤ 2) {f : (Fin d → ℝ) → (Fin 3 → ℝ)}
    {K : NNReal} (hf : LipschitzWith K f) :
    volume (f '' {x : Fin d → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1}) = 0 := by
  let L : ℝ := (K : ℝ) + 1
  have hL : 0 < L := by positivity
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  -- Choose N ≥ 1 with (2 * L)^3 / N < ε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * L) ^ 3 / (ε : ℝ))
  have hN1 : 1 ≤ N := by
    by_cases h0 : N = 0
    · subst h0; simp at hN
      have : 0 < (2 * L) ^ 3 / (ε : ℝ) := by positivity
      linarith
    · omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- Subdivide [0, 1]^d into N^d cubes indexed by g : Fin d → Fin N
  let cell : (Fin d → Fin N) → Set (Fin d → ℝ) := fun g =>
    {x | ∀ i, x i ∈ Icc ((g i : ℝ) / N) (((g i : ℝ) + 1) / N)}
  have hcov : {x : Fin d → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1} ⊆ ⋃ g : Fin d → Fin N, cell g := by
    intro x hx
    simp only [mem_iUnion]
    have hchoose : ∀ i : Fin d, ∃ k : Fin N,
        x i ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
      intro i
      let m := min (⌊x i * N⌋₊) (N - 1)
      refine ⟨⟨m, by omega⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hNpos]
        by_cases hlt : ⌊x i * N⌋₊ ≤ N - 1
        · simp only [m, min_eq_left hlt]
          exact Nat.floor_le (mul_nonneg (hx i).1 hNpos.le)
        · simp only [m, min_eq_right (le_of_not_ge hlt)]
          have hge : N ≤ ⌊x i * N⌋₊ := by omega
          have h1 : (N : ℝ) ≤ x i * N :=
            (by exact_mod_cast hge : (N : ℝ) ≤ (⌊x i * N⌋₊ : ℝ)).trans
              (Nat.floor_le (mul_nonneg (hx i).1 hNpos.le))
          have : (↑(N - 1) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
          linarith
      · rw [le_div_iff₀ hNpos]
        by_cases hlt : ⌊x i * N⌋₊ ≤ N - 1
        · simp only [m, min_eq_left hlt]
          exact (Nat.lt_floor_add_one (x i * N)).le
        · simp only [m, min_eq_right (le_of_not_ge hlt)]
          have : (↑(N - 1) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN1
          rw [this]
          nlinarith [(hx i).2]
    choose g hg using hchoose
    exact ⟨g, hg⟩
  let center : (Fin d → Fin N) → (Fin d → ℝ) := fun g i => ((g i : ℝ) + 1 / 2) / N
  have hsub_box : ∀ g : Fin d → Fin N,
      f '' cell g ⊆ Set.pi univ (fun j : Fin 3 =>
        Icc (f (center g) j - L / N) (f (center g) j + L / N)) := by
    rintro g _ ⟨x, hx, rfl⟩ j _
    have hdist : dist x (center g) ≤ 1 / (2 * N) := by
      rw [dist_pi_le_iff (by positivity)]
      intro i
      rw [Real.dist_eq]
      have h1 := (hx i).1; have h2 := (hx i).2
      dsimp [center]
      rw [abs_le]; constructor <;>
        (field_simp at h1 h2 ⊢; linarith)
    have hfdist : dist (f x) (f (center g)) ≤ L / N := by
      calc dist (f x) (f (center g))
          ≤ (K : ℝ) * dist x (center g) := hf.dist_le_mul x (center g)
        _ ≤ (K : ℝ) * (1 / (2 * N)) := by gcongr
        _ ≤ L / N := by
            have hK : (0 : ℝ) ≤ K := K.2
            have : (K : ℝ) * (1 / (2 * N)) = ((K : ℝ) / 2) / N := by ring
            rw [this]; gcongr; dsimp [L]; linarith
    have hj : |f x j - f (center g) j| ≤ L / N :=
      (dist_le_pi_dist (f x) (f (center g)) j).trans hfdist
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩
  calc volume (f '' {x : Fin d → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) 1})
      ≤ volume (⋃ g : Fin d → Fin N, f '' cell g) :=
        measure_mono ((image_mono hcov).trans (by rw [image_iUnion]))
    _ ≤ ∑ g : Fin d → Fin N, volume (f '' cell g) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ g : Fin d → Fin N, volume (Set.pi univ (fun j : Fin 3 =>
          Icc (f (center g) j - L / N) (f (center g) j + L / N))) :=
        Finset.sum_le_sum fun g _ => measure_mono (hsub_box g)
    _ = (N ^ d : ℕ) * ENNReal.ofReal ((2 * L / N) ^ 3) := by
        have hvol : ∀ g : Fin d → Fin N,
            volume (Set.pi univ (fun j : Fin 3 =>
              Icc (f (center g) j - L / N) (f (center g) j + L / N))) =
              ENNReal.ofReal ((2 * L / N) ^ 3) := fun g => by
          rw [MeasureTheory.volume_pi, Measure.pi_pi]
          have hsub : ∀ j : Fin 3,
              volume (Icc (f (center g) j - L / N) (f (center g) j + L / N)) =
                ENNReal.ofReal (2 * L / N) := fun j => by
            rw [Real.volume_Icc]; congr 1; ring
          simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * L / N)]
        simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
    _ ≤ ENNReal.ofReal (ε : ℝ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hNd : ((N ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
          push_cast
          exact pow_le_pow_right₀ (by exact_mod_cast hN1) hd
        calc ((N ^ d : ℕ) : ℝ) * (2 * L / N) ^ 3
            ≤ (N : ℝ) ^ 2 * ((2 * L) ^ 3 / (N : ℝ) ^ 3) := by
              rw [div_pow]; gcongr
          _ = (2 * L) ^ 3 / N := by field_simp
          _ ≤ (ε : ℝ) := by
              rw [div_le_iff₀ hNpos]
              have := (div_lt_iff₀ hεr).mp hN
              linarith
    _ ≤ 0 + ε := by simp

/-- Coordinate representation of `Subtype.val : S → Torus2 × Torus2` around any point with
coordinates `(a₁, b₁, a₂, b₂)`. -/
noncomputable def prodCoordChart (a₁ b₁ a₂ b₂ : ℝ) :
    OpenPartialHomeomorph (Torus2 × Torus2) (Fin 4 → ℝ) :=
  let c1 := torusBoxChart a₁ b₁ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  let c2 := torusBoxChart a₂ b₂ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  { toFun := fun p => ![c1 p.1 0, c1 p.1 1, c2 p.2 0, c2 p.2 1]
    invFun := fun v =>
      (c1.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1]),
       c2.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 2, v 3]))
    source := c1.source ×ˢ c2.source
    target := {v : Fin 4 → ℝ | ∀ i, |v i| < 1}
    map_source' := by
      rintro ⟨p1, p2⟩ ⟨h1, h2⟩ i
      fin_cases i
      · exact c1.map_source h1 0
      · exact c1.map_source h1 1
      · exact c2.map_source h2 0
      · exact c2.map_source h2 1
    map_target' := by
      intro v hv
      refine ⟨c1.map_target fun i => by fin_cases i <;> simpa using hv _,
              c2.map_target fun i => by fin_cases i <;> simpa using hv _⟩
    left_inv' := by
      rintro ⟨p1, p2⟩ ⟨h1, h2⟩
      have he1 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![c1 p1 0, c1 p1 1] = c1 p1 := by
        ext i; fin_cases i <;> rfl
      have he2 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![c2 p2 0, c2 p2 1] = c2 p2 := by
        ext i; fin_cases i <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact Prod.ext (he1.symm ▸ c1.left_inv h1) (he2.symm ▸ c2.left_inv h2)
    right_inv' := by
      intro v hv
      have h1 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1] ∈ c1.target :=
        fun i => by fin_cases i <;> simpa using hv _
      have h2 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 2, v 3] ∈ c2.target :=
        fun i => by fin_cases i <;> simpa using hv _
      ext i; fin_cases i
      · exact congrArg (fun u : E 2 => u 0) (c1.right_inv h1)
      · exact congrArg (fun u : E 2 => u 1) (c1.right_inv h1)
      · exact congrArg (fun u : E 2 => u 0) (c2.right_inv h2)
      · exact congrArg (fun u : E 2 => u 1) (c2.right_inv h2)
    open_source := c1.open_source.prod c2.open_source
    open_target := by
      have h : {v : Fin 4 → ℝ | ∀ i : Fin 4, |v i| < 1} =
          ⋂ i : Fin 4, {v : Fin 4 → ℝ | |v i| < 1} := by ext v; simp
      rw [h]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
    continuousOn_toFun := continuousOn_pi.mpr fun i => by
      fin_cases i
      · exact ((EuclideanSpace.proj 0).continuous.comp_continuousOn c1.continuousOn).comp
          continuousOn_fst (fun _ h => h.1)
      · exact ((EuclideanSpace.proj 1).continuous.comp_continuousOn c1.continuousOn).comp
          continuousOn_fst (fun _ h => h.1)
      · exact ((EuclideanSpace.proj 0).continuous.comp_continuousOn c2.continuousOn).comp
          continuousOn_snd (fun _ h => h.2)
      · exact ((EuclideanSpace.proj 1).continuous.comp_continuousOn c2.continuousOn).comp
          continuousOn_snd (fun _ h => h.2)
    continuousOn_invFun := by
      have hm1 : Continuous (fun v : Fin 4 → ℝ =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1]) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> exact continuous_apply _)
      have hm2 : Continuous (fun v : Fin 4 → ℝ =>
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 2, v 3]) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> exact continuous_apply _)
      exact (c1.continuousOn_invFun.comp hm1.continuousOn
        (fun v hv i => by fin_cases i <;> simpa using hv _)).prodMk
        (c2.continuousOn_invFun.comp hm2.continuousOn
          (fun v hv i => by fin_cases i <;> simpa using hv _)) }

lemma prodCoordChart_contMDiffOn (a₁ b₁ a₂ b₂ : ℝ) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (prodCoordChart a₁ b₁ a₂ b₂) (prodCoordChart a₁ b₁ a₂ b₂).source := by
  let c1 := torusBoxChart a₁ b₁ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  let c2 := torusBoxChart a₂ b₂ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  have hc1 := (torusBoxChart_contMDiffOn a₁ b₁ 1 zero_lt_one (by linarith [Real.pi_gt_three])).comp
    (contMDiff_fst : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ Prod.fst).contMDiffOn
    (fun p (hp : p ∈ c1.source ×ˢ c2.source) => hp.1)
  have hc2 := (torusBoxChart_contMDiffOn a₂ b₂ 1 zero_lt_one (by linarith [Real.pi_gt_three])).comp
    (contMDiff_snd : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ Prod.snd).contMDiffOn
    (fun p (hp : p ∈ c1.source ×ˢ c2.source) => hp.2)
  have hlin : ContDiff ℝ ∞ (fun q : E 2 × E 2 =>
      (![q.1 0, q.1 1, q.2 0, q.2 1] : Fin 4 → ℝ)) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  intro p hp
  have hp' : p ∈ c1.source ×ˢ c2.source := hp
  have h1 := (hc1 p hp').contMDiffAt ((c1.open_source.prod c2.open_source).mem_nhds hp')
  have h2 := (hc2 p hp').contMDiffAt ((c1.open_source.prod c2.open_source).mem_nhds hp')
  exact (hlin.contDiffAt.contMDiffAt.comp p (h1.prodMk_space h2)).contMDiffWithinAt

lemma prodCoordChart_immersion {d : ℕ} {S : Set (Torus2 × Torus2)}
    [TopologicalSpace S] [ChartedSpace (E d) S] [IsManifold (𝓡 d) ∞ S]
    (hsm : ContMDiff (𝓡 d) ((𝓡 2).prod (𝓡 2)) ∞ (Subtype.val : S → Torus2 × Torus2))
    (himm : ∀ z : S, Function.Injective (mfderiv (𝓡 d) ((𝓡 2).prod (𝓡 2)) (Subtype.val : S → Torus2 × Torus2) z))
    (a₁ b₁ a₂ b₂ : ℝ) (z : S) (hz : z.1 ∈ (prodCoordChart a₁ b₁ a₂ b₂).source) :
    let P := prodCoordChart a₁ b₁ a₂ b₂
    let ch := chartAt (E d) z
    ContDiffAt ℝ ∞ (P ∘ Subtype.val ∘ ch.symm) (ch z) ∧
    Function.Injective (fderiv ℝ (P ∘ Subtype.val ∘ ch.symm) (ch z)) := by
  intro P ch
  have hz_ch : z ∈ ch.source := mem_chart_source (E d) z
  have hx_ch : ch z ∈ ch.target := ch.map_source hz_ch
  have hsymm : ContMDiffAt (𝓡 d) (𝓡 d) ∞ ch.symm (ch z) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hx_ch)
  have hP : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) ∞ P z.1 :=
    (prodCoordChart_contMDiffOn a₁ b₁ a₂ b₂ z.1 hz).contMDiffAt (P.open_source.mem_nhds hz)
  have hz_eq : ch.symm (ch z) = z := ch.left_inv hz_ch
  have hcomp : ContMDiffAt (𝓡 d) 𝓘(ℝ, Fin 4 → ℝ) ∞ (P ∘ Subtype.val ∘ ch.symm) (ch z) := by
    have hP' : ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) ∞ P (ch.symm (ch z)).1 :=
      hz_eq.symm ▸ hP
    have hsm' : ContMDiffAt (𝓡 d) ((𝓡 2).prod (𝓡 2)) ∞ Subtype.val (ch.symm (ch z)) :=
      hz_eq.symm ▸ hsm z
    exact hP'.comp (ch z) (hsm'.comp (ch z) hsymm)
  refine ⟨hcomp.contDiffAt, ?_⟩
  -- Also P.symm is smooth so mfderiv P is injective!
  let c1 := torusBoxChart a₁ b₁ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  let c2 := torusBoxChart a₂ b₂ 1 zero_lt_one (by linarith [Real.pi_gt_three])
  have hPsymm : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) ((𝓡 2).prod (𝓡 2)) ∞ P.symm (P z.1) := by
    have hv : ∀ i : Fin 4, |P z.1 i| < 1 := P.map_source hz
    have hl1 : ContDiff ℝ ∞ (fun v : Fin 4 → ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1]) := by
      rw [contDiff_piLp]; intro i; fin_cases i <;> exact contDiff_apply ℝ ℝ _
    have hl2 : ContDiff ℝ ∞ (fun v : Fin 4 → ℝ => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 2, v 3]) := by
      rw [contDiff_piLp]; intro i; fin_cases i <;> exact contDiff_apply ℝ ℝ _
    have h1 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![P z.1 0, P z.1 1] ∈ c1.target :=
      fun i => by fin_cases i <;> simpa using hv _
    have h2 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![P z.1 2, P z.1 3] ∈ c2.target :=
      fun i => by fin_cases i <;> simpa using hv _
    have hm1 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡 2) ∞
        (fun v : Fin 4 → ℝ => c1.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0, v 1])) (P z.1) :=
      ((torusBoxChart_symm_contMDiffOn a₁ b₁ 1 _ _ _ h1).contMDiffAt
        (c1.open_target.mem_nhds h1)).comp (P z.1) hl1.contDiffAt.contMDiffAt
    have hm2 : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) (𝓡 2) ∞
        (fun v : Fin 4 → ℝ => c2.symm ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 2, v 3])) (P z.1) :=
      ((torusBoxChart_symm_contMDiffOn a₂ b₂ 1 _ _ _ h2).contMDiffAt
        (c2.open_target.mem_nhds h2)).comp (P z.1) hl2.contDiffAt.contMDiffAt
    exact hm1.prodMk hm2
  have hP_inj : Function.Injective (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P z.1) := by
    have hev : P.symm ∘ P =ᶠ[𝓝 z.1] id := by
      filter_upwards [P.open_source.mem_nhds hz] with q hq
      exact P.left_inv hq
    have hid : (mfderiv 𝓘(ℝ, Fin 4 → ℝ) ((𝓡 2).prod (𝓡 2)) P.symm (P z.1)).comp
        (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P z.1) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp z.1 (hPsymm.mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp)),
        hev.mfderiv_eq, mfderiv_id]
    intro u₁ u₂ hu
    have h : ((mfderiv 𝓘(ℝ, Fin 4 → ℝ) ((𝓡 2).prod (𝓡 2)) P.symm (P z.1)).comp
        (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P z.1)) u₁ =
        ((mfderiv 𝓘(ℝ, Fin 4 → ℝ) ((𝓡 2).prod (𝓡 2)) P.symm (P z.1)).comp
        (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P z.1)) u₂ := by simp [hu]
    rwa [hid] at h
  have hch_inj : Function.Injective (mfderiv (𝓡 d) (𝓡 d) ch.symm (ch z)) := by
    have hchat : ContMDiffAt (𝓡 d) (𝓡 d) ∞ ch z := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hev : ch ∘ ch.symm =ᶠ[𝓝 (ch z)] id := by
      filter_upwards [ch.open_target.mem_nhds hx_ch] with y hy
      exact ch.right_inv hy
    have hch_md : MDifferentiableAt (𝓡 d) (𝓡 d) ch (ch.symm (ch z)) :=
      hz_eq.symm ▸ hchat.mdifferentiableAt (by simp)
    have hid : (mfderiv (𝓡 d) (𝓡 d) ch (ch.symm (ch z))).comp
        (mfderiv (𝓡 d) (𝓡 d) ch.symm (ch z)) = ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp (ch z) hch_md (hsymm.mdifferentiableAt (by simp)),
        hev.mfderiv_eq, mfderiv_id]
    intro u₁ u₂ hu
    have h := congrArg (mfderiv (𝓡 d) (𝓡 d) ch (ch.symm (ch z))) hu
    change ((mfderiv (𝓡 d) (𝓡 d) ch (ch.symm (ch z))).comp
        (mfderiv (𝓡 d) (𝓡 d) ch.symm (ch z))) u₁ =
      ((mfderiv (𝓡 d) (𝓡 d) ch (ch.symm (ch z))).comp
        (mfderiv (𝓡 d) (𝓡 d) ch.symm (ch z))) u₂ at h
    rwa [hid] at h
  have hmf : mfderiv (𝓡 d) 𝓘(ℝ, Fin 4 → ℝ) (P ∘ Subtype.val ∘ ch.symm) (ch z) =
      fderiv ℝ (P ∘ Subtype.val ∘ ch.symm) (ch z) := by
    simpa using (hcomp.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mfderiv
  have hsm_md : MDifferentiableAt (𝓡 d) ((𝓡 2).prod (𝓡 2)) Subtype.val (ch.symm (ch z)) :=
    hz_eq.symm ▸ (hsm z).mdifferentiableAt (by simp)
  have hP_md : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P (ch.symm (ch z)).1 :=
    hz_eq.symm ▸ hP.mdifferentiableAt (by simp)
  have hP_inj' : Function.Injective
      (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, Fin 4 → ℝ) P (ch.symm (ch z)).1) :=
    hz_eq.symm ▸ hP_inj
  have himm' : Function.Injective
      (mfderiv (𝓡 d) ((𝓡 2).prod (𝓡 2)) (Subtype.val : S → Torus2 × Torus2) (ch.symm (ch z))) :=
    hz_eq.symm ▸ himm z
  rw [← hmf, mfderiv_comp (ch z) hP_md (hsm_md.comp (ch z) (hsymm.mdifferentiableAt (by simp))),
    mfderiv_comp (ch z) hsm_md (hsymm.mdifferentiableAt (by simp))]
  intro u₁ u₂ hu
  exact hch_inj (himm' (hP_inj' hu))

/-- Key tangent-plane identity along the critical torus `([0], [0]) × ([θ], [0])`: any `C¹` map
`ψ : E 3 → (Fin 4 → ℝ)` sending `0 ↦ 0` and preserving `u ≤ 0 → v = u` and `u > 0 → v > 0` near `0`
satisfies `(fderiv ℝ ψ 0 w) 3 = (fderiv ℝ ψ 0 w) 1` for every `w : E 3`. -/
lemma tangent_eq_one_three {ψ : E 3 → Fin 4 → ℝ}
    (hψ : DifferentiableAt ℝ ψ 0)
    (hneg : ∀ᶠ x in 𝓝 (0 : E 3), ψ x 1 ≤ 0 → ψ x 3 = ψ x 1)
    (hpos : ∀ᶠ x in 𝓝 (0 : E 3), 0 < ψ x 1 → 0 < ψ x 3)
    (h0 : ψ 0 = 0) :
    ∀ w : E 3, fderiv ℝ ψ 0 w 3 = fderiv ℝ ψ 0 w 1 := by
  let L := fderiv ℝ ψ 0
  have hcoord : ∀ i : Fin 4, ∀ w : E 3, HasDerivAt (fun t : ℝ => ψ (t • w) i) (L w i) 0 := by
    intro i w
    let pi_i : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have h1 : HasFDerivAt (pi_i ∘ ψ) (pi_i.comp L) 0 :=
      pi_i.hasFDerivAt.comp 0 hψ.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h1' : HasFDerivAt (pi_i ∘ ψ) (pi_i.comp L) ((0 : ℝ) • w) := by simpa using h1
    simpa [pi_i, Function.comp_def] using h1'.comp_hasDerivAt 0 h2
  have h_of_neg : ∀ w : E 3, L w 1 < 0 → L w 3 = L w 1 := by
    intro w hw
    have hd1 := hcoord 1 w
    have hd3 := hcoord 3 w
    -- For small t > 0, ψ (t • w) 1 < 0 so ψ (t • w) 3 = ψ (t • w) 1
    have hsl : Tendsto (fun t : ℝ => (ψ (t • w) 1 - ψ 0 1) / t) (𝓝[>] 0) (𝓝 (L w 1)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono 0 fun _ (ht : 0 < _) => ne_of_gt ht)
      refine h.congr fun t => ?_
      simp [slope_def_field]
    have hsl3 : Tendsto (fun t : ℝ => (ψ (t • w) 3 - ψ 0 3) / t) (𝓝[>] 0) (𝓝 (L w 3)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd3).mono_left
        (nhdsWithin_mono 0 fun _ (ht : 0 < _) => ne_of_gt ht)
      refine h.congr fun t => ?_
      simp [slope_def_field]
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (t • w) 1 - ψ 0 1) / t < 0 :=
      hsl.eventually (gt_mem_nhds hw)
    have hcont : ContinuousAt (fun t : ℝ => t • w) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hneg_t : ∀ᶠ t : ℝ in 𝓝[>] 0, ψ (t • w) 1 ≤ 0 → ψ (t • w) 3 = ψ (t • w) 1 :=
      (hcont.eventually (by simpa using hneg)).filter_mono nhdsWithin_le_nhds
    have heq : (fun t : ℝ => (ψ (t • w) 3 - ψ 0 3) / t) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => (ψ (t • w) 1 - ψ 0 1) / t) := by
      filter_upwards [hlt, hneg_t, self_mem_nhdsWithin] with t ht hn htpos
      simp only [h0, Pi.zero_apply, sub_zero] at ht ⊢
      have h1neg : ψ (t • w) 1 < 0 := by
        have := mul_neg_of_neg_of_pos ht htpos
        rwa [div_mul_cancel₀ _ htpos.ne'] at this
      rw [hn h1neg.le]
    exact tendsto_nhds_unique (hsl3.congr' heq) hsl
  have h_of_ne : ∀ w : E 3, L w 1 ≠ 0 → L w 3 = L w 1 := by
    intro w hw
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact h_of_neg w hlt
    · have : L (-w) 1 < 0 := by simp; exact hgt
      have h := h_of_neg (-w) this
      simp only [map_neg, Pi.neg_apply, neg_inj] at h
      exact h
  by_cases hex : ∃ w₀ : E 3, L w₀ 1 ≠ 0
  · rcases hex with ⟨w₀, hw₀⟩
    intro w
    by_cases hw : L w 1 = 0
    · have hww₀ : L (w + w₀) 1 ≠ 0 := by simp [hw, hw₀]
      have h1 := h_of_ne (w + w₀) hww₀
      have h2 := h_of_ne w₀ hw₀
      simp only [map_add, Pi.add_apply] at h1
      linarith
    · exact h_of_ne w hw
  · push Not at hex
    intro w
    rw [hex w]
    by_contra hw3
    have hw3' : ∃ u : E 3, L u 3 < 0 := by
      rcases lt_or_gt_of_ne hw3 with hlt | hgt
      · exact ⟨w, hlt⟩
      · exact ⟨-w, by simp; exact hgt⟩
    rcases hw3' with ⟨u, hu⟩
    have hd1 := hcoord 1 u
    have hd3 := hcoord 3 u
    have hsl1 : Tendsto (fun t : ℝ => (ψ (t • u) 1 - ψ 0 1) / t) (𝓝[>] 0) (𝓝 (L u 1)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono 0 fun _ (ht : 0 < _) => ne_of_gt ht)
      refine h.congr fun t => ?_
      simp [slope_def_field]
    have hsl3 : Tendsto (fun t : ℝ => (ψ (t • u) 3 - ψ 0 3) / t) (𝓝[>] 0) (𝓝 (L u 3)) := by
      have h := (hasDerivAt_iff_tendsto_slope.mp hd3).mono_left
        (nhdsWithin_mono 0 fun _ (ht : 0 < _) => ne_of_gt ht)
      refine h.congr fun t => ?_
      simp [slope_def_field]
    have hcont : ContinuousAt (fun t : ℝ => t • u) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have heq : (fun t : ℝ => (ψ (t • u) 1 - ψ 0 1) / t) =ᶠ[𝓝[>] 0]
        (fun t : ℝ => (ψ (t • u) 3 - ψ 0 3) / t) := by
      filter_upwards [hsl3.eventually (gt_mem_nhds hu),
        (hcont.eventually (by simpa using hneg)).filter_mono nhdsWithin_le_nhds,
        (hcont.eventually (by simpa using hpos)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht hn hp htpos
      simp only [h0, Pi.zero_apply, sub_zero] at ht ⊢
      have h3neg : ψ (t • u) 3 < 0 := by
        have := mul_neg_of_neg_of_pos ht htpos
        rwa [div_mul_cancel₀ _ htpos.ne'] at this
      have h1le : ψ (t • u) 1 ≤ 0 := by
        by_contra h1pos; linarith [hp (not_le.mp h1pos)]
      rw [hn h1le]
    have := tendsto_nhds_unique (hsl1.congr' heq) hsl3
    linarith [hex u]

/-- Dimension of any immersed manifold structure on `foliationGraph reebF` must be `3`. -/
lemma reeb_graph_dim_eq_three {d : ℕ}
    (h : IsImmersedSubmanifoldOf ((𝓡 2).prod (𝓡 2)) (foliationGraph reebF) d) : d = 3 := by
  rcases h with ⟨tS, cS, hT2, hSC, hMan, hsm, himm⟩
  let _ : TopologicalSpace (foliationGraph reebF) := tS
  let _ : ChartedSpace (E d) (foliationGraph reebF) := cS
  -- Step A: d ≤ 3 (at z₀ = (([0],[0]), ([0],[0])), injective fderiv E d → Fin 4 → ℝ gives d ≤ 4,
  -- and d = 4 would make foliationGraph open near z₀)
  let p₀ : Torus2 × Torus2 := ((((0 : ℝ) : S1), ((0 : ℝ) : S1)), (((0 : ℝ) : S1), ((0 : ℝ) : S1)))
  have hp₀ : p₀ ∈ foliationGraph reebF := (mem_foliationGraph_iff p₀).mpr (reebF_refl _)
  let z₀ : foliationGraph reebF := ⟨p₀, hp₀⟩
  let P₀ := prodCoordChart 0 0 0 0
  have h1le : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hz₀P : z₀.1 ∈ P₀.source := by
    show p₀ ∈ (torusBoxChart 0 0 1 zero_lt_one h1le).source ×ˢ
              (torusBoxChart 0 0 1 zero_lt_one h1le).source
    exact ⟨⟨mem_circleChart_center 0 1 zero_lt_one h1le,
            mem_circleChart_center 0 1 zero_lt_one h1le⟩,
           ⟨mem_circleChart_center 0 1 zero_lt_one h1le,
            mem_circleChart_center 0 1 zero_lt_one h1le⟩⟩
  obtain ⟨hdiff₀, hinj₀⟩ := prodCoordChart_immersion hsm himm 0 0 0 0 z₀ hz₀P
  have hd_le_4 : d ≤ 4 := by
    have hfr := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ (P₀ ∘ Subtype.val ∘ (chartAt (E d) z₀).symm) (chartAt (E d) z₀ z₀)).toLinearMap) hinj₀
    simpa [finrank_euclideanSpace] using hfr
  have hd_ne_4 : d ≠ 4 := by
    rintro rfl
    let φ := P₀ ∘ (Subtype.val : foliationGraph reebF → Torus2 × Torus2) ∘ (chartAt (E 4) z₀).symm
    let x₀ := chartAt (E 4) z₀ z₀
    let L := fderiv ℝ φ x₀
    have hsurj : Function.Surjective L.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [finrank_euclideanSpace])).mp hinj₀
    let eL : E 4 ≃L[ℝ] (Fin 4 → ℝ) :=
      (LinearEquiv.ofBijective L.toLinearMap ⟨hinj₀, hsurj⟩).toContinuousLinearEquiv
    have heL : (eL : E 4 →L[ℝ] Fin 4 → ℝ) = L := by ext u; rfl
    have hstrict : HasStrictFDerivAt φ (eL : E 4 →L[ℝ] Fin 4 → ℝ) x₀ := by
      rw [heL]; exact hdiff₀.hasStrictFDerivAt (by simp)
    have hmap : Filter.map φ (𝓝 x₀) = 𝓝 (φ x₀) := hstrict.map_nhds_eq_of_equiv
    have hφx₀ : φ x₀ = 0 := by
      change P₀ ((chartAt (E 4) z₀).symm (chartAt (E 4) z₀ z₀)).1 = 0
      rw [(chartAt (E 4) z₀).left_inv (mem_chart_source _ z₀)]
      ext i; fin_cases i <;>
        (simpa [P₀, prodCoordChart, torusBoxChart, z₀, p₀] using
          circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (t := 0)
            ⟨by norm_num, by norm_num⟩)
    have hmem_nhds2 : φ '' ((chartAt (E 4) z₀).target ∩
        (chartAt (E 4) z₀).symm ⁻¹' (Subtype.val ⁻¹' P₀.source)) ∈ 𝓝 (0 : Fin 4 → ℝ) := by
      rw [← hφx₀, ← hmap]
      apply Filter.image_mem_map
      have hopen : IsOpen ((chartAt (E 4) z₀).target ∩
          (chartAt (E 4) z₀).symm ⁻¹' (Subtype.val ⁻¹' P₀.source)) :=
        (chartAt (E 4) z₀).continuousOn_invFun.isOpen_inter_preimage
          (chartAt (E 4) z₀).open_target (P₀.open_source.preimage hsm.continuous)
      exact hopen.mem_nhds
        ⟨(chartAt (E 4) z₀).map_source (mem_chart_source _ z₀),
         by show ((chartAt (E 4) z₀).symm x₀).1 ∈ P₀.source
            rw [(chartAt (E 4) z₀).left_inv (mem_chart_source _ z₀)]; exact hz₀P⟩
    rcases Metric.mem_nhds_iff.mp hmem_nhds2 with ⟨ε', hε'0, hε'⟩
    let δ' := min (ε' / 2) (1 / 2)
    have hδ'0 : 0 < δ' := lt_min (by positivity) (by norm_num)
    have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let v' : Fin 4 → ℝ := ![0, 0, 0, -δ']
    have hv'_ball : v' ∈ Metric.ball (0 : Fin 4 → ℝ) ε' := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε'0]
      intro i; fin_cases i <;> simp [v', abs_of_pos hδ'0, hε'0]
      exact (min_le_left _ _).trans_lt (by linarith)
    rcases hε' hv'_ball with ⟨x', ⟨_, hx'P⟩, hx'φ⟩
    have hq_eq : ((chartAt (E 4) z₀).symm x').1 = P₀.symm v' := by
      rw [← hx'φ]; exact (P₀.left_inv hx'P).symm
    have hfg : P₀.symm v' ∈ foliationGraph reebF := hq_eq ▸ ((chartAt (E 4) z₀).symm x').2
    rw [mem_foliationGraph_iff] at hfg
    have hfg' : ((((0 : ℝ) : S1), ((-δ' : ℝ) : S1)) : Torus2) ∈
        reebF (((0 : ℝ) : S1), ((0 : ℝ) : S1)) := by
      simpa [P₀, prodCoordChart, torusBoxChart, v'] using hfg
    rw [mem_reebF_mk_of_nonpos ⟨by norm_num, le_rfl⟩ ⟨by linarith, by linarith⟩] at hfg'
    linarith
  have hd_le_3 : d ≤ 3 := by omega
  -- Step B: ¬ (d ≤ 2), via positive 3D Lebesgue volume of the lower-half sheet
  by_contra hd_ne_3
  have hd_le_2 : d ≤ 2 := by omega
  let P₁ := prodCoordChart 0 (-(Real.pi / 2)) 0 (-(Real.pi / 2))
  let U : Set (foliationGraph reebF) := Subtype.val ⁻¹' P₁.source
  have hU_open : IsOpen U := P₁.open_source.preimage hsm.continuous
  let proj3 : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun v => ![v 0, v 1, v 2]
  have hproj3_diff : ContDiff ℝ ∞ proj3 :=
    contDiff_pi.mpr fun j => by fin_cases j <;> exact contDiff_apply ℝ ℝ _
  -- Around each z ∈ U, find an open neighborhood V_z ⊆ U whose image under proj3 ∘ P₁ ∘ val
  -- has 3D Lebesgue measure 0
  have hlocal : ∀ z ∈ U, ∃ V : Set (foliationGraph reebF),
      IsOpen V ∧ z ∈ V ∧ volume ((proj3 ∘ P₁ ∘ Subtype.val) '' V) = 0 := by
    intro z hz
    let ch := chartAt (E d) z
    have hcd : ContDiffAt ℝ ∞ (proj3 ∘ P₁ ∘ Subtype.val ∘ ch.symm) (ch z) :=
      hproj3_diff.contDiffAt.comp (ch z) (prodCoordChart_immersion hsm himm _ _ _ _ z hz).1
    obtain ⟨K, s, hs, hlip⟩ := (hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    have ht_nhds : s ∩ (ch.target ∩ ch.symm ⁻¹' U) ∈ 𝓝 (ch z) :=
      Filter.inter_mem hs
        ((ch.continuousOn_invFun.isOpen_inter_preimage ch.open_target hU_open).mem_nhds
          ⟨ch.map_source (mem_chart_source _ z),
           by simpa [ch.left_inv (mem_chart_source _ z)] using hz⟩)
    rw [Metric.mem_nhds_iff] at ht_nhds
    rcases ht_nhds with ⟨ε, hε0, hε⟩
    let r := ε / (2 * ((d : ℝ) + 1))
    have hr0 : 0 < r := by positivity
    -- Map [0, 1]^d onto closed cube [ch z i - r, ch z i + r] ⊆ ball (ch z) ε
    let cubeMap : (Fin d → ℝ) → E d := fun u =>
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => ch z i + r * (2 * u i - 1)
    let Kc : NNReal := ⟨2 * r * Real.sqrt d, by positivity⟩
    have hcube_lip : LipschitzWith Kc cubeMap :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
        rw [EuclideanSpace.dist_eq]
        have hsum : ∑ i : Fin d, dist (cubeMap u₁ i) (cubeMap u₂ i) ^ 2 ≤
            d * (2 * r * dist u₁ u₂) ^ 2 := by
          calc ∑ i : Fin d, dist (cubeMap u₁ i) (cubeMap u₂ i) ^ 2
              ≤ ∑ _i : Fin d, (2 * r * dist u₁ u₂) ^ 2 := by
                apply Finset.sum_le_sum; intro i _
                have hdi : dist (cubeMap u₁ i) (cubeMap u₂ i) = 2 * r * dist (u₁ i) (u₂ i) := by
                  simp only [cubeMap, Real.dist_eq, WithLp.equiv_symm_apply]
                  have : ch z i + r * (2 * u₁ i - 1) - (ch z i + r * (2 * u₂ i - 1)) =
                      2 * r * (u₁ i - u₂ i) := by ring
                  rw [this, abs_mul, abs_of_pos (by positivity)]
                rw [hdi]; gcongr; exact dist_le_pi_dist u₁ u₂ i
            _ = d * (2 * r * dist u₁ u₂) ^ 2 := by simp
        calc Real.sqrt (∑ i : Fin d, dist (cubeMap u₁ i) (cubeMap u₂ i) ^ 2)
            ≤ Real.sqrt (d * (2 * r * dist u₁ u₂) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = (Kc : ℝ) * dist u₁ u₂ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
              show Real.sqrt d * (2 * r * dist u₁ u₂) = (2 * r * Real.sqrt d) * dist u₁ u₂
              ring
    have hcube_in : ∀ u : Fin d → ℝ, (∀ i, u i ∈ Icc (0 : ℝ) 1) →
        cubeMap u ∈ Metric.ball (ch z) ε := by
      intro u hu
      rw [Metric.mem_ball, EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin d, dist (cubeMap u i) (ch z i) ^ 2 ≤ d * r ^ 2 := by
        calc ∑ i : Fin d, dist (cubeMap u i) (ch z i) ^ 2
            ≤ ∑ _i : Fin d, r ^ 2 := by
              apply Finset.sum_le_sum; intro i _
              have : |2 * u i - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
              have hd1 : dist (cubeMap u i) (ch z i) ≤ r := by
                simp only [cubeMap, Real.dist_eq, WithLp.equiv_symm_apply, add_sub_cancel_left,
                  abs_mul, abs_of_pos hr0]
                nlinarith
              nlinarith [dist_nonneg (x := cubeMap u i) (y := ch z i)]
          _ = d * r ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin d, dist (cubeMap u i) (ch z i) ^ 2)
          ≤ Real.sqrt (d * r ^ 2) := Real.sqrt_le_sqrt hsum
        _ ≤ ((d : ℝ) + 1) * r := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr0.le]
            gcongr
            have : Real.sqrt d ≤ d + 1 := by
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            exact this
        _ = ε / 2 := by dsimp [r]; field_simp
        _ < ε := by linarith
    let openBox : Set (E d) := {y : E d | ∀ i, |y i - ch z i| < r}
    have hopenBox : IsOpen openBox := by
      have : openBox = ⋂ i : Fin d, {y : E d | |y i - ch z i| < r} := by ext y; simp [openBox]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (((EuclideanSpace.proj i).continuous).sub continuous_const))
          continuous_const
    let V : Set (foliationGraph reebF) := ch.source ∩ ch ⁻¹' openBox
    have hV_open : IsOpen V := ch.continuousOn.isOpen_inter_preimage ch.open_source hopenBox
    have hzV : z ∈ V := ⟨mem_chart_source _ z, fun i => by simp [hr0]⟩
    -- Extend the Lipschitz restriction from [0, 1]^d to all of (Fin d → ℝ) via clamp [0, 1]
    let clamp : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => max 0 (min 1 (u i))
    have hclamp_lip : LipschitzWith 1 clamp :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
        rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
        intro i
        have h1d : dist (clamp u₁ i) (clamp u₂ i) ≤ dist (u₁ i) (u₂ i) := by
          simpa [clamp] using
            ((LipschitzWith.id.const_min (1 : ℝ)).const_max (0 : ℝ)).dist_le_mul (u₁ i) (u₂ i)
        exact h1d.trans (dist_le_pi_dist u₁ u₂ i)
    have hclamp_mem : ∀ u, ∀ i, clamp u i ∈ Icc (0 : ℝ) 1 := fun u i => by
      simp [clamp]
    let F : (Fin d → ℝ) → (Fin 3 → ℝ) :=
      (proj3 ∘ P₁ ∘ Subtype.val ∘ ch.symm) ∘ cubeMap ∘ clamp
    have hF_lip : LipschitzWith (K * (Kc * 1)) F :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ =>
        calc dist (F u₁) (F u₂)
            ≤ (K : ℝ) * dist (cubeMap (clamp u₁)) (cubeMap (clamp u₂)) :=
              hlip.dist_le_mul _ (hε (hcube_in _ (hclamp_mem u₁))).1
                _ (hε (hcube_in _ (hclamp_mem u₂))).1
          _ ≤ (K : ℝ) * (((Kc * 1 : NNReal) : ℝ) * dist u₁ u₂) :=
              mul_le_mul_of_nonneg_left ((hcube_lip.comp hclamp_lip).dist_le_mul u₁ u₂) K.coe_nonneg
          _ = ((K * (Kc * 1) : NNReal) : ℝ) * dist u₁ u₂ := by push_cast; ring
    have hsub_img : (proj3 ∘ P₁ ∘ Subtype.val) '' V ⊆
        F '' {u : Fin d → ℝ | ∀ i, u i ∈ Icc (0 : ℝ) 1} := by
      rintro _ ⟨w, ⟨hws, hwb⟩, rfl⟩
      let u : Fin d → ℝ := fun i => ((ch w i - ch z i) / r + 1) / 2
      have hu : ∀ i, u i ∈ Icc (0 : ℝ) 1 := fun i => by
        have hi := abs_lt.mp (hwb i)
        have h1 : -1 < (ch w i - ch z i) / r := by rw [lt_div_iff₀ hr0]; linarith
        have h2 : (ch w i - ch z i) / r < 1 := by rw [div_lt_iff₀ hr0]; linarith
        exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      refine ⟨u, hu, ?_⟩
      have hcl : clamp u = u := by
        ext i; dsimp [clamp]
        rw [min_eq_right (hu i).2, max_eq_right (hu i).1]
      have hcm : cubeMap u = ch w := by
        ext i; dsimp [cubeMap, u]; field_simp; ring
      change proj3 (P₁ (ch.symm (cubeMap (clamp u))).1) = proj3 (P₁ w.1)
      rw [hcl, hcm, ch.left_inv hws]
    refine ⟨V, hV_open, hzV, measure_mono_null hsub_img (volume_lipschitz_cube_eq_zero hd_le_2 hF_lip)⟩
  -- By Lindelöf (SecondCountableTopology), cover U by countably many such V_z
  choose V hVopen hzV hVzero using fun z : U => hlocal z.1 z.2
  have hvolU : volume ((proj3 ∘ P₁ ∘ Subtype.val) '' U) = 0 := by
    obtain ⟨t, ht_cnt, ht_eq⟩ := TopologicalSpace.isOpen_iUnion_countable V hVopen
    have hUsub : U ⊆ ⋃ z ∈ t, V z := by
      intro w hw
      have : w ∈ ⋃ z : U, V z := mem_iUnion.mpr ⟨⟨w, hw⟩, hzV ⟨w, hw⟩⟩
      rwa [← ht_eq] at this
    have himg : (proj3 ∘ P₁ ∘ Subtype.val) '' U ⊆
        ⋃ z ∈ t, (proj3 ∘ P₁ ∘ Subtype.val) '' V z :=
      (image_mono hUsub).trans (by simp [image_iUnion])
    exact measure_mono_null himg ((measure_biUnion_null_iff ht_cnt).mpr fun z _ => hVzero z)
  -- Yet (-1/2, 1/2)^3 ⊆ (proj3 ∘ P₁ ∘ Subtype.val) '' U has volume 1 > 0!
  let box3 : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Ioo (-1 / 2 : ℝ) (1 / 2))
  have hbox_sub : box3 ⊆ (proj3 ∘ P₁ ∘ Subtype.val) '' U := by
    intro w hw
    let v : Fin 4 → ℝ := ![w 0, w 1, w 2, w 1]
    have hv : v ∈ P₁.target := by
      show ∀ i : Fin 4, |v i| < 1
      intro i
      have h0 := hw 0 trivial; have h1 := hw 1 trivial; have h2 := hw 2 trivial
      have h0' : -1 / 2 < w 0 ∧ w 0 < 1 / 2 := h0
      have h1' : -1 / 2 < w 1 ∧ w 1 < 1 / 2 := h1
      have h2' : -1 / 2 < w 2 ∧ w 2 < 1 / 2 := h2
      fin_cases i
      · exact abs_lt.mpr ⟨by change -1 < w 0; linarith, by change w 0 < 1; linarith⟩
      · exact abs_lt.mpr ⟨by change -1 < w 1; linarith, by change w 1 < 1; linarith⟩
      · exact abs_lt.mpr ⟨by change -1 < w 2; linarith, by change w 2 < 1; linarith⟩
      · exact abs_lt.mpr ⟨by change -1 < w 1; linarith, by change w 1 < 1; linarith⟩
    let p := P₁.symm v
    have hp_fg : p ∈ foliationGraph reebF := by
      rw [mem_foliationGraph_iff]
      have h1 := hw 1 trivial
      have hbw : -(Real.pi / 2) + w 1 ∈ Icc (-Real.pi) 0 :=
        ⟨by linarith [Real.pi_gt_three, h1.1], by linarith [Real.pi_gt_three, h1.2]⟩
      have hp12 : p.1.2 = ((-(Real.pi / 2) + w 1 : ℝ) : S1) := rfl
      have hp22 : p.2.2 = p.1.2 := rfl
      exact Or.inr ⟨hp12 ▸ not_isUpper_coe_of_mem hbw, hp22⟩
    refine ⟨⟨p, hp_fg⟩, P₁.map_target hv, ?_⟩
    change proj3 (P₁ (P₁.symm v)) = w
    rw [P₁.right_inv hv]
    ext j; fin_cases j <;> rfl
  have hbox_vol : volume box3 = 1 := by
    dsimp [box3]
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Ioo]
    norm_num
  have : volume box3 = 0 := measure_mono_null hbox_sub hvolU
  rw [hbox_vol] at this
  exact one_ne_zero this

/-- Main theorem: `foliationGraph reebF` does NOT admit any immersed submanifold structure in
`Torus2 × Torus2`. -/
theorem not_isImmersedSubmanifold_reebGraph :
    ¬ IsImmersedSubmanifold ((𝓡 2).prod (𝓡 2)) (foliationGraph reebF) := by
  rintro ⟨d, hd⟩
  have hd3 : d = 3 := reeb_graph_dim_eq_three hd
  subst hd3
  rcases hd with ⟨tS, cS, hT2, hSC, hMan, hsm, himm⟩
  let _ : TopologicalSpace (foliationGraph reebF) := tS
  let _ : ChartedSpace (E 3) (foliationGraph reebF) := cS
  -- Curve of critical points z(θ) = (([0], [0]), ([θ], [0])) ∈ foliationGraph reebF
  let z : ℝ → foliationGraph reebF := fun θ =>
    ⟨((((0 : ℝ) : S1), ((0 : ℝ) : S1)), (((θ : ℝ) : S1), ((0 : ℝ) : S1))),
     (mem_foliationGraph_iff _).mpr
       (Or.inr ⟨not_isUpper_coe_of_mem ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩)⟩
  let π3 : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin 3 =>
      ContinuousLinearMap.proj (j.castSucc)
  -- Local graph lemma at every θ₀ : ℝ
  have hgraph : ∀ θ₀ : ℝ,
      ∃ (W : Set (foliationGraph reebF)) (δ : ℝ) (σ : (Fin 3 → ℝ) → foliationGraph reebF)
        (g : (Fin 3 → ℝ) → ℝ) (k : ℤ),
        IsOpen W ∧ z θ₀ ∈ W ∧ 0 < δ ∧ δ < 1 ∧
        ContinuousOn σ {w | ∀ j, |w j| < δ} ∧
        ContinuousOn g {w | ∀ j, |w j| < δ} ∧
        (∀ w, (∀ j, |w j| < δ) → σ w ∈ W ∧ |g w| < 1 ∧
          (σ w).1 = ((((w 0 : ℝ) : S1), ((w 1 : ℝ) : S1)),
                     (((θ₀ + w 2 : ℝ) : S1), ((g w : ℝ) : S1)))) ∧
        (∀ q ∈ W, ∀ w : Fin 3 → ℝ, ∀ v : ℝ,
          (∀ j, |w j| < δ) → |v| < 1 →
          q.1 = ((((w 0 : ℝ) : S1), ((w 1 : ℝ) : S1)),
                 (((θ₀ + w 2 : ℝ) : S1), ((v : ℝ) : S1))) →
          q = σ w ∧ v = g w) ∧
        (∀ β, |β| < δ → σ ![0, 0, β] = z (θ₀ + β)) ∧
        (∀ w, (∀ j, |w j| < δ) → 0 < w 1 →
          0 < g w ∧ reebG (g w) - reebG (w 1) = (θ₀ + w 2 - w 0) + k * (2 * Real.pi)) := by
    intro θ₀
    let P := prodCoordChart 0 0 θ₀ 0
    have h1le : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hzP : (z θ₀).1 ∈ P.source := by
      show (z θ₀).1 ∈ (torusBoxChart 0 0 1 zero_lt_one h1le).source ×ˢ
                      (torusBoxChart θ₀ 0 1 zero_lt_one h1le).source
      exact ⟨⟨mem_circleChart_center 0 1 zero_lt_one h1le,
              mem_circleChart_center 0 1 zero_lt_one h1le⟩,
             ⟨mem_circleChart_center θ₀ 1 zero_lt_one h1le,
              mem_circleChart_center 0 1 zero_lt_one h1le⟩⟩
    let ch := chartAt (E 3) (z θ₀)
    let x₀ := ch (z θ₀)
    obtain ⟨hdiff, hinj⟩ := prodCoordChart_immersion hsm himm 0 0 θ₀ 0 (z θ₀) hzP
    -- Shift to 0 in E 3: ψ y := P ((ch.symm (x₀ + y)).1)
    let ψ : E 3 → Fin 4 → ℝ := fun y => P (ch.symm (x₀ + y)).1
    have hψ_diff : ContDiffAt ℝ ∞ ψ 0 := by
      have : ContDiffAt ℝ ∞ (P ∘ Subtype.val ∘ ch.symm) (x₀ + 0) := by simpa using hdiff
      exact this.comp 0 (contDiffAt_const.add contDiffAt_id)
    have hψ_fderiv : fderiv ℝ ψ 0 = fderiv ℝ (P ∘ Subtype.val ∘ ch.symm) x₀ := by
      have hd1 : HasFDerivAt (P ∘ Subtype.val ∘ ch.symm)
          (fderiv ℝ (P ∘ Subtype.val ∘ ch.symm) x₀) (x₀ + 0) := by
        simpa using (hdiff.differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fun y : E 3 => x₀ + y) (ContinuousLinearMap.id ℝ (E 3)) 0 :=
        (hasFDerivAt_id (0 : E 3)).const_add x₀
      have hfn : ψ = (P ∘ Subtype.val ∘ ch.symm) ∘ (fun y : E 3 => x₀ + y) := rfl
      rw [hfn, (hd1.comp (0 : E 3) hd2).fderiv, ContinuousLinearMap.comp_id]
    have hψ0 : ψ 0 = 0 := by
      change P (ch.symm (x₀ + 0)).1 = 0
      rw [add_zero, ch.left_inv (mem_chart_source _ (z θ₀))]
      ext i; fin_cases i
      · simpa [P, prodCoordChart, torusBoxChart, z] using
          circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (t := 0) ⟨by norm_num, by norm_num⟩
      · simpa [P, prodCoordChart, torusBoxChart, z] using
          circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (t := 0) ⟨by norm_num, by norm_num⟩
      · simpa [P, prodCoordChart, torusBoxChart, z] using
          circleChart_apply_coe θ₀ 1 zero_lt_one (by linarith [Real.pi_gt_three]) (t := 0) ⟨by norm_num, by norm_num⟩
      · simpa [P, prodCoordChart, torusBoxChart, z] using
          circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (t := 0) ⟨by norm_num, by norm_num⟩
    have hdom_open : IsOpen (ch.target ∩ ch.symm ⁻¹' (Subtype.val ⁻¹' P.source)) :=
      ch.continuousOn_invFun.isOpen_inter_preimage ch.open_target
        (P.open_source.preimage hsm.continuous)
    have hx₀_dom : x₀ ∈ ch.target ∩ ch.symm ⁻¹' (Subtype.val ⁻¹' P.source) :=
      ⟨ch.map_source (mem_chart_source _ (z θ₀)),
       by simpa [x₀, ch.left_inv (mem_chart_source _ (z θ₀))] using hzP⟩
    have hy_dom : ∀ᶠ y : E 3 in 𝓝 0, x₀ + y ∈ ch.target ∩ ch.symm ⁻¹' (Subtype.val ⁻¹' P.source) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using hdom_open.mem_nhds hx₀_dom)
    have hrel : ∀ y : E 3, x₀ + y ∈ ch.target ∩ ch.symm ⁻¹' (Subtype.val ⁻¹' P.source) →
        (∀ i, |ψ y i| < 1) ∧
        (ch.symm (x₀ + y)).1 =
          ((((ψ y 0 : ℝ) : S1), ((ψ y 1 : ℝ) : S1)),
           (((θ₀ + ψ y 2 : ℝ) : S1), ((ψ y 3 : ℝ) : S1))) ∧
        (ψ y 1 ≤ 0 → ψ y 3 = ψ y 1) ∧
        (0 < ψ y 1 → 0 < ψ y 3 ∧
          ∃ k : ℤ, reebG (ψ y 3) - reebG (ψ y 1) = (θ₀ + ψ y 2 - ψ y 0) + k * (2 * Real.pi)) := by
      intro y ⟨_, hyP⟩
      have hbd : ∀ i : Fin 4, |ψ y i| < 1 := show P (ch.symm (x₀ + y)).1 ∈ P.target from P.map_source hyP
      have hq : (ch.symm (x₀ + y)).1 =
          ((((ψ y 0 : ℝ) : S1), ((ψ y 1 : ℝ) : S1)),
           (((θ₀ + ψ y 2 : ℝ) : S1), ((ψ y 3 : ℝ) : S1))) := by
        have := (P.left_inv hyP).symm
        simpa [P, prodCoordChart, torusBoxChart, ψ] using this
      have hfg : ((((θ₀ + ψ y 2 : ℝ) : S1), ((ψ y 3 : ℝ) : S1)) : Torus2) ∈
          reebF (((ψ y 0 : ℝ) : S1), ((ψ y 1 : ℝ) : S1)) := by
        have h1 := (mem_foliationGraph_iff _).mp (ch.symm (x₀ + y)).2
        rwa [hq] at h1
      refine ⟨hbd, hq, ?_, ?_⟩
      · intro hle
        exact (mem_reebF_mk_of_nonpos ⟨(abs_lt.mp (hbd 1)).1.le, hle⟩
          (abs_lt.mp (hbd 3))).mp hfg
      · intro hgt
        exact (mem_reebF_mk_of_pos ⟨hgt, (abs_lt.mp (hbd 1)).2⟩
          (abs_lt.mp (hbd 3))).mp hfg
    have htan : ∀ u : E 3, fderiv ℝ ψ 0 u 3 = fderiv ℝ ψ 0 u 1 :=
      tangent_eq_one_three (hψ_diff.differentiableAt (by simp))
        (hy_dom.mono fun y hy => (hrel y hy).2.2.1)
        (hy_dom.mono fun y hy h1 => ((hrel y hy).2.2.2 h1).1) hψ0
    -- Therefore π3 ∘ fderiv ℝ ψ 0 : E 3 →L[ℝ] (Fin 3 → ℝ) is a linear isomorphism!
    let M : E 3 →L[ℝ] (Fin 3 → ℝ) := π3.comp (fderiv ℝ ψ 0)
    have hM_inj : Function.Injective M := by
      intro u₁ u₂ hu
      have hsub : M (u₁ - u₂) = 0 := by simp [map_sub, hu]
      have h0 : fderiv ℝ ψ 0 (u₁ - u₂) 0 = 0 := congrFun hsub 0
      have h1 : fderiv ℝ ψ 0 (u₁ - u₂) 1 = 0 := congrFun hsub 1
      have h2 : fderiv ℝ ψ 0 (u₁ - u₂) 2 = 0 := congrFun hsub 2
      have h3 : fderiv ℝ ψ 0 (u₁ - u₂) 3 = 0 := (htan (u₁ - u₂)).trans h1
      have hall : fderiv ℝ ψ 0 (u₁ - u₂) = 0 := by ext i; fin_cases i <;> assumption
      rw [hψ_fderiv] at hall
      exact sub_eq_zero.mp (hinj (by simpa using hall))
    have hM_surj : Function.Surjective M.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [finrank_euclideanSpace])).mp hM_inj
    let eM : E 3 ≃L[ℝ] (Fin 3 → ℝ) :=
      (LinearEquiv.ofBijective M.toLinearMap ⟨hM_inj, hM_surj⟩).toContinuousLinearEquiv
    have heM : (eM : E 3 →L[ℝ] Fin 3 → ℝ) = M := by ext u; rfl
    have hstrict : HasStrictFDerivAt (π3 ∘ ψ) (eM : E 3 →L[ℝ] Fin 3 → ℝ) 0 := by
      rw [heM]
      exact π3.hasStrictFDerivAt.comp 0 (hψ_diff.hasStrictFDerivAt (by simp))
    let loc := hstrict.toOpenPartialHomeomorph (π3 ∘ ψ)
    have h0_src : (0 : E 3) ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
    have hloc0 : loc 0 = 0 := by change π3 (ψ 0) = 0; simp [hψ0]
    -- Shrink loc.source inside hy_dom
    let U0 : Set (E 3) := loc.source ∩ {y | x₀ + y ∈ ch.target ∩ ch.symm ⁻¹' (Subtype.val ⁻¹' P.source)}
    have hU0_open : IsOpen U0 :=
      loc.open_source.inter (hdom_open.preimage (continuous_const.add continuous_id))
    have h0_U0 : (0 : E 3) ∈ U0 := ⟨h0_src, by simpa using hx₀_dom⟩
    have himg_open : IsOpen (loc.target ∩ loc.symm ⁻¹' U0) :=
      loc.continuousOn_invFun.isOpen_inter_preimage loc.open_target hU0_open
    have h0_img : (0 : Fin 3 → ℝ) ∈ loc.target ∩ loc.symm ⁻¹' U0 :=
      ⟨hloc0 ▸ loc.map_source h0_src, by simpa [← hloc0, loc.left_inv h0_src] using h0_U0⟩
    rcases Metric.mem_nhds_iff.mp (himg_open.mem_nhds h0_img) with ⟨ε, hε0, hε⟩
    let δ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let box : Set (Fin 3 → ℝ) := {w | ∀ j, |w j| < δ}
    have hbox_open : IsOpen box := by
      have : box = ⋂ j : Fin 3, {w : Fin 3 → ℝ | |w j| < δ} := by ext w; simp [box]
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
    have hbox_sub : box ⊆ loc.target ∩ loc.symm ⁻¹' U0 := fun w hw => by
      apply hε
      rw [Metric.mem_ball, dist_pi_lt_iff hε0]
      intro j; simpa using (hw j).trans ((min_le_left _ _).trans_lt (by linarith))
    let U1 : Set (E 3) := U0 ∩ loc ⁻¹' box
    have hU1_open : IsOpen U1 :=
      (loc.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hU0_open hbox_open
    have h0_U1 : (0 : E 3) ∈ U1 := ⟨h0_U0, by simp [box, hloc0, hδ0]⟩
    -- Define W in S
    let W : Set (foliationGraph reebF) := ch.source ∩ ch ⁻¹' ((fun y => y - x₀) ⁻¹' U1)
    have hW_open : IsOpen W := ch.continuousOn.isOpen_inter_preimage ch.open_source
      (hU1_open.preimage (continuous_id.sub continuous_const))
    have hzW : z θ₀ ∈ W := ⟨mem_chart_source _ (z θ₀), by simpa [x₀] using h0_U1⟩
    let σ : (Fin 3 → ℝ) → foliationGraph reebF := fun w => ch.symm (x₀ + loc.symm w)
    let g : (Fin 3 → ℝ) → ℝ := fun w => ψ (loc.symm w) 3
    have hσ_cont : ContinuousOn σ box :=
      ch.continuousOn_invFun.comp
        (continuousOn_const.add (loc.continuousOn_invFun.mono (fun w hw => (hbox_sub hw).1)))
        (fun w hw => (hbox_sub hw).2.2.1)
    have hg_cont : ContinuousOn g box := by
      have hP_cont : ContinuousOn (fun w : Fin 3 → ℝ => P (σ w).1) box :=
        P.continuousOn.comp (hsm.continuous.comp_continuousOn hσ_cont)
          (fun w hw => (hbox_sub hw).2.2.2)
      exact (continuous_apply 3).comp_continuousOn hP_cont
    have hπ_id : ∀ w ∈ box, ∀ j : Fin 3, ψ (loc.symm w) j.castSucc = w j := by
      intro w hw j
      have := loc.right_inv (hbox_sub hw).1
      exact congrFun this j
    have hσ_prop : ∀ w ∈ box, σ w ∈ W ∧ |g w| < 1 ∧
        (σ w).1 = ((((w 0 : ℝ) : S1), ((w 1 : ℝ) : S1)),
                   (((θ₀ + w 2 : ℝ) : S1), ((g w : ℝ) : S1))) := by
      intro w hw
      have hyU0 : loc.symm w ∈ U0 := (hbox_sub hw).2
      have hr := hrel (loc.symm w) hyU0.2
      refine ⟨⟨ch.map_target hyU0.2.1, ?_⟩, hr.1 3, ?_⟩
      · change ch (ch.symm (x₀ + loc.symm w)) - x₀ ∈ U1
        rw [ch.right_inv hyU0.2.1, add_sub_cancel_left]
        exact ⟨hyU0, by show loc (loc.symm w) ∈ box; rw [loc.right_inv (hbox_sub hw).1]; exact hw⟩
      · have h0 : ψ (loc.symm w) 0 = w 0 := hπ_id w hw 0
        have h1 : ψ (loc.symm w) 1 = w 1 := hπ_id w hw 1
        have h2 : ψ (loc.symm w) 2 = w 2 := hπ_id w hw 2
        have hq := hr.2.1
        rw [h0, h1, h2] at hq
        exact hq
    have huniq : ∀ q ∈ W, ∀ w ∈ box, ∀ v : ℝ, |v| < 1 →
        q.1 = ((((w 0 : ℝ) : S1), ((w 1 : ℝ) : S1)),
               (((θ₀ + w 2 : ℝ) : S1), ((v : ℝ) : S1))) →
        q = σ w ∧ v = g w := by
      intro q ⟨hqs, hqU1⟩ w hw v hv hq1
      set y := ch q - x₀
      have hxy : x₀ + y = ch q := add_sub_cancel x₀ (ch q)
      have hchq : ch.symm (x₀ + y) = q := by rw [hxy]; exact ch.left_inv hqs
      have hψy : ψ y = ![w 0, w 1, w 2, v] := by
        change P (ch.symm (x₀ + y)).1 = _
        rw [hchq, hq1]
        have hw0 : |w 0| < 1 := (hw 0).trans hδ1
        have hw1 : |w 1| < 1 := (hw 1).trans hδ1
        have hw2 : |w 2| < 1 := (hw 2).trans hδ1
        ext i; fin_cases i
        · simpa [P, prodCoordChart, torusBoxChart] using
            circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (abs_lt.mp hw0)
        · simpa [P, prodCoordChart, torusBoxChart] using
            circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (abs_lt.mp hw1)
        · simpa [P, prodCoordChart, torusBoxChart] using
            circleChart_apply_coe θ₀ 1 zero_lt_one (by linarith [Real.pi_gt_three]) (abs_lt.mp hw2)
        · simpa [P, prodCoordChart, torusBoxChart] using
            circleChart_apply_coe 0 1 zero_lt_one (by linarith [Real.pi_gt_three]) (abs_lt.mp hv)
      have hlocy : loc y = w := by
        change π3 (ψ y) = w; rw [hψy]; ext j; fin_cases j <;> rfl
      have hyeq : y = loc.symm w := by
        rw [← hlocy]; exact (loc.left_inv hqU1.1.1).symm
      refine ⟨?_, ?_⟩
      · dsimp [σ]; rw [← hyeq, hchq]
      · dsimp [g]; rw [← hyeq, hψy]; rfl
    have hσ_z : ∀ β, |β| < δ → σ ![0, 0, β] = z (θ₀ + β) := by
      intro β hβ
      have hw : (![0, 0, β] : Fin 3 → ℝ) ∈ box := fun j => by
        fin_cases j <;> simp [hδ0, hβ]
      have hyU0 : loc.symm ![0, 0, β] ∈ U0 := (hbox_sub hw).2
      have h1 : ψ (loc.symm ![0, 0, β]) 1 = 0 := by simpa using hπ_id _ hw 1
      have hg0 : g ![0, 0, β] = 0 :=
        ((hrel _ hyU0.2).2.2.1 h1.le).trans h1
      apply Subtype.ext
      rw [(hσ_prop _ hw).2.2, hg0]
      simp [z]
    -- Constancy of the integer k on the convex (connected!) positive half-box B_+
    let Bpos : Set (Fin 3 → ℝ) := {w ∈ box | 0 < w 1}
    have hBpos_conv : Convex ℝ Bpos := by
      intro w₁ ⟨hw₁, hp₁⟩ w₂ ⟨hw₂, hp₂⟩ a b ha hb hab
      refine ⟨fun j => ?_, by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hp₂
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp₁) (mul_nonneg hb hp₂.le)⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * w₁ j + b * w₂ j|
          ≤ |a * w₁ j| + |b * w₂ j| := abs_add_le _ _
        _ = a * |w₁ j| + b * |w₂ j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * δ + b * δ := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp at hab; subst hab; simp [hw₂ j]
            · have h1 : a * |w₁ j| < a * δ := mul_lt_mul_of_pos_left (hw₁ j) ha'
              have h2 : b * |w₂ j| ≤ b * δ := mul_le_mul_of_nonneg_left (hw₂ j).le hb
              linarith
        _ = δ := by rw [← add_mul, hab, one_mul]
    have hw₀_mem : (![0, δ / 2, 0] : Fin 3 → ℝ) ∈ Bpos :=
      ⟨fun j => by fin_cases j <;> simp [hδ0, abs_of_pos (half_pos hδ0), half_lt_self hδ0],
       by simp [hδ0]⟩
    have hgw_pos : ∀ w ∈ Bpos, 0 < g w ∧
        ∃ k : ℤ, reebG (g w) - reebG (w 1) = (θ₀ + w 2 - w 0) + k * (2 * Real.pi) := by
      intro w ⟨hw, hp⟩
      have hyU0 : loc.symm w ∈ U0 := (hbox_sub hw).2
      have h0 : ψ (loc.symm w) 0 = w 0 := hπ_id w hw 0
      have h1 : ψ (loc.symm w) 1 = w 1 := hπ_id w hw 1
      have h2 : ψ (loc.symm w) 2 = w 2 := hπ_id w hw 2
      have hr := (hrel (loc.symm w) hyU0.2).2.2.2 (by rw [h1]; exact hp)
      rw [h0, h1, h2] at hr
      exact hr
    let κ : (Fin 3 → ℝ) → ℝ := fun w =>
      (reebG (g w) - reebG (w 1) - (θ₀ + w 2 - w 0)) / (2 * Real.pi)
    have hκ_int : ∀ w ∈ Bpos, ∃ k : ℤ, κ w = k := by
      intro w hw
      rcases (hgw_pos w hw).2 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      dsimp [κ]
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'
      field_simp
      linarith
    have hκ_cont : ContinuousOn κ Bpos := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hGg : ContinuousOn (fun w => reebG (g w)) Bpos :=
        reebG_contDiffOn.continuousOn.comp (hg_cont.mono fun _ h => h.1)
          fun w hw => ⟨(hgw_pos w hw).1,
            by linarith [(abs_lt.mp (hσ_prop w hw.1).2.1).2]⟩
      have hGw : ContinuousOn (fun w : Fin 3 → ℝ => reebG (w 1)) Bpos :=
        reebG_contDiffOn.continuousOn.comp (continuous_apply 1).continuousOn
          fun w ⟨hw, hp⟩ => ⟨hp, by linarith [(abs_lt.mp (hw 1)).2, hδ1]⟩
      have hlin : ContinuousOn (fun w : Fin 3 → ℝ => θ₀ + w 2 - w 0) Bpos :=
        ((continuous_const.add (continuous_apply 2)).sub (continuous_apply 0)).continuousOn
      exact ((hGg.sub hGw).sub hlin).div_const _
    rcases hκ_int ![0, δ / 2, 0] hw₀_mem with ⟨k₀, hk₀⟩
    have hκ_const : ∀ w ∈ Bpos, κ w = k₀ := by
      intro w hw
      have hpre : IsPreconnected (κ '' Bpos) := hBpos_conv.isPreconnected.image κ hκ_cont
      have hcnt : (κ '' Bpos).Countable := by
        refine (countable_range (fun k : ℤ => (k : ℝ))).mono ?_
        rintro _ ⟨w', hw', rfl⟩
        rcases hκ_int w' hw' with ⟨k, hk⟩
        exact ⟨k, hk.symm⟩
      exact eq_of_mem_preconnected_countable hpre hcnt ⟨w, hw, rfl⟩ ⟨![0, δ / 2, 0], hw₀_mem, hk₀⟩
    refine ⟨W, δ, σ, g, k₀, hW_open, hzW, hδ0, hδ1, hσ_cont, hg_cont,
      fun w hw => hσ_prop w hw, fun q hq w v hw hv => huniq q hq w hw v hv, hσ_z, ?_⟩
    intro w hw hp
    refine ⟨(hgw_pos w ⟨hw, hp⟩).1, ?_⟩
    have hc := hκ_const w ⟨hw, hp⟩
    dsimp [κ] at hc
    rw [div_eq_iff two_pi_pos.ne'] at hc
    linarith
  choose W δ σ g k hW_open hzW hδ0 hδ1 hσ_cont hg_cont hσ_prop huniq hσ_z hk_eq using hgraph
  -- k : ℝ → ℤ is locally constant!
  have hk_loc : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ₀
    filter_upwards [Ioo_mem_nhds (by linarith [hδ0 θ₀] : θ₀ - δ θ₀ < θ₀)
      (by linarith [hδ0 θ₀] : θ₀ < θ₀ + δ θ₀)] with θ hθ
    let β := θ - θ₀
    have hβ : |β| < δ θ₀ := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hθ_eq : θ₀ + β = θ := by ring
    -- σ θ ![0, 0, 0] = z θ ∈ W θ₀
    have h0_in : σ θ ![0, 0, 0] ∈ W θ₀ := by
      rw [hσ_z θ 0 (by simp [hδ0 θ]), add_zero, ← hθ_eq]
      exact (hσ_z θ₀ β hβ) ▸ (hσ_prop θ₀ ![0, 0, β]
        (fun j => by fin_cases j <;> simp [hδ0 θ₀, hβ])).1
    have hcont_u : ContinuousAt (fun u : ℝ => σ θ ![0, u, 0]) 0 := by
      have hc1 : Continuous (fun u : ℝ => (![0, u, 0] : Fin 3 → ℝ)) :=
        continuous_pi fun j => by fin_cases j <;> fun_prop
      have hbox_open : IsOpen {w : Fin 3 → ℝ | ∀ j, |w j| < δ θ} := by
        have : {w : Fin 3 → ℝ | ∀ j, |w j| < δ θ} = ⋂ j, {w : Fin 3 → ℝ | |w j| < δ θ} := by
          ext w; simp
        rw [this]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
      exact ContinuousAt.comp (f := fun u : ℝ => (![0, u, 0] : Fin 3 → ℝ))
        ((hσ_cont θ ![0, 0, 0] (fun j => by fin_cases j <;> simp [hδ0 θ])).continuousAt
          (hbox_open.mem_nhds (fun j => by fin_cases j <;> simp [hδ0 θ])))
        hc1.continuousAt
    have hev : ∀ᶠ u : ℝ in 𝓝 0, σ θ ![0, u, 0] ∈ W θ₀ :=
      hcont_u.preimage_mem_nhds ((hW_open θ₀).mem_nhds h0_in)
    rcases Metric.mem_nhds_iff.mp hev with ⟨η, hη0, hη⟩
    let u := min (η / 2) (min (δ θ / 2) (δ θ₀ / 2))
    have hu0 : 0 < u := lt_min (half_pos hη0) (lt_min (half_pos (hδ0 θ)) (half_pos (hδ0 θ₀)))
    have huη : u < η := (min_le_left _ _).trans_lt (by linarith)
    have hu_dθ : u < δ θ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [hδ0 θ])
    have hu_dθ₀ : u < δ θ₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [hδ0 θ₀])
    have hmemW : σ θ ![0, u, 0] ∈ W θ₀ :=
      hη (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]; exact huη)
    have hwθ : ∀ j : Fin 3, |((![0, u, 0] : Fin 3 → ℝ) j)| < δ θ := fun j => by
      fin_cases j <;> simp [hδ0 θ, abs_of_pos hu0, hu_dθ]
    have hwθ₀ : ∀ j : Fin 3, |((![0, u, β] : Fin 3 → ℝ) j)| < δ θ₀ := fun j => by
      fin_cases j <;> simp [hδ0 θ₀, abs_of_pos hu0, hu_dθ₀, hβ]
    have hpr := hσ_prop θ ![0, u, 0] hwθ
    have hge : g θ ![0, u, 0] = g θ₀ ![0, u, β] := by
      refine (huniq θ₀ (σ θ ![0, u, 0]) hmemW ![0, u, β] (g θ ![0, u, 0]) hwθ₀ hpr.2.1 ?_).2
      simpa [hθ_eq] using hpr.2.2
    have h1 := (hk_eq θ ![0, u, 0] hwθ (by simp [hu0])).2
    have h2 := (hk_eq θ₀ ![0, u, β] hwθ₀ (by simp [hu0])).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_zero, sub_zero, hθ_eq] at h1 h2
    rw [hge] at h1
    have hmul : (k θ : ℝ) * (2 * Real.pi) = (k θ₀ : ℝ) * (2 * Real.pi) := by linarith
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' hmul
  -- Hence k (2π) = k 0!
  have hk_2pi : k (2 * Real.pi) = k 0 := hk_loc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ _) (mem_univ _)
  -- Compare θ = 2π and θ = 0 at the SAME point z (2π) = z 0!
  have hz_per : z (2 * Real.pi) = z 0 := by
    apply Subtype.ext
    have hS : (((2 * Real.pi : ℝ) : S1)) = ((0 : ℝ) : S1) := by
      rw [eq_in_S1_iff]; refine ⟨1, ?_⟩; push_cast; ring
    simp [z, hS]
  have h0_in : σ (2 * Real.pi) ![0, 0, 0] ∈ W 0 := by
    rw [hσ_z (2 * Real.pi) 0 (by simp [hδ0 _]), add_zero, hz_per]
    exact hzW 0
  have hcont_u : ContinuousAt (fun u : ℝ => σ (2 * Real.pi) ![0, u, 0]) 0 := by
    have hc1 : Continuous (fun u : ℝ => (![0, u, 0] : Fin 3 → ℝ)) :=
      continuous_pi fun j => by fin_cases j <;> fun_prop
    have hbox_open : IsOpen {w : Fin 3 → ℝ | ∀ j, |w j| < δ (2 * Real.pi)} := by
      have : {w : Fin 3 → ℝ | ∀ j, |w j| < δ (2 * Real.pi)} =
          ⋂ j, {w : Fin 3 → ℝ | |w j| < δ (2 * Real.pi)} := by ext w; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const
    exact ContinuousAt.comp (f := fun u : ℝ => (![0, u, 0] : Fin 3 → ℝ))
      ((hσ_cont (2 * Real.pi) ![0, 0, 0]
        (fun j => by fin_cases j <;> simp [hδ0 _])).continuousAt
        (hbox_open.mem_nhds (fun j => by fin_cases j <;> simp [hδ0 _])))
      hc1.continuousAt
  rcases Metric.mem_nhds_iff.mp (hcont_u.preimage_mem_nhds ((hW_open 0).mem_nhds h0_in))
    with ⟨η, hη0, hη⟩
  let u := min (η / 2) (min (δ (2 * Real.pi) / 2) (δ 0 / 2))
  have hu0 : 0 < u := lt_min (half_pos hη0) (lt_min (half_pos (hδ0 (2 * Real.pi))) (half_pos (hδ0 0)))
  have huη : u < η := (min_le_left _ _).trans_lt (by linarith)
  have hu_1 : u < δ (2 * Real.pi) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith [hδ0 (2 * Real.pi)])
  have hu_0 : u < δ 0 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [hδ0 0])
  have hmemW : σ (2 * Real.pi) ![0, u, 0] ∈ W 0 :=
    hη (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]; exact huη)
  have hw1 : ∀ j : Fin 3, |((![0, u, 0] : Fin 3 → ℝ) j)| < δ (2 * Real.pi) := fun j => by
    fin_cases j <;> simp [hδ0 _, abs_of_pos hu0, hu_1]
  have hw0 : ∀ j : Fin 3, |((![0, u, 0] : Fin 3 → ℝ) j)| < δ 0 := fun j => by
    fin_cases j <;> simp [hδ0 0, abs_of_pos hu0, hu_0]
  have hpr := hσ_prop (2 * Real.pi) ![0, u, 0] hw1
  have hS : (((2 * Real.pi : ℝ) : S1)) = ((0 : ℝ) : S1) := by
    rw [eq_in_S1_iff]; refine ⟨1, ?_⟩; push_cast; ring
  have hge : g (2 * Real.pi) ![0, u, 0] = g 0 ![0, u, 0] := by
    refine (huniq 0 (σ (2 * Real.pi) ![0, u, 0]) hmemW ![0, u, 0]
      (g (2 * Real.pi) ![0, u, 0]) hw0 hpr.2.1 ?_).2
    simpa [hS] using hpr.2.2
  have he1 := (hk_eq (2 * Real.pi) ![0, u, 0] hw1 (by simp [hu0])).2
  have he0 := (hk_eq 0 ![0, u, 0] hw0 (by simp [hu0])).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero, sub_zero] at he1 he0
  rw [hge, hk_2pi] at he1
  linarith [two_pi_pos]

end Mo433051Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433051.main) := by
  intro h
  exact Mo433051Proof.not_isImmersedSubmanifold_reebGraph
    (h 2 1 Mo433051Proof.Torus2 Mo433051Proof.reebF
      Mo433051Proof.reebF_isRegularSmoothFoliation)
