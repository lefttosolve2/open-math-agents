import OMAStatements.S_mo_488481

namespace Slot15.MO488481

noncomputable section

open Filter Set Topology

abbrev Space := ℝ × ℝ × ℝ

structure Deck where
  a : ℤ
  b : ℤ
  c : ℤ

theorem deck_ext {d e : Deck} (ha : d.a = e.a) (hb : d.b = e.b) (hc : d.c = e.c) :
    d = e := by
  cases d
  cases e
  cases ha
  cases hb
  cases hc
  rfl

def deckMul (d e : Deck) : Deck := ⟨d.a + e.a - d.c * e.b, d.b + e.b, d.c + e.c⟩

def deckOne : Deck := ⟨0, 0, 0⟩

def deckInv (d : Deck) : Deck := ⟨-d.a - d.c * d.b, -d.b, -d.c⟩

instance : Group Deck where
  one := deckOne
  mul := deckMul
  inv := deckInv
  mul_assoc d e f := by
    change deckMul (deckMul d e) f = deckMul d (deckMul e f)
    apply deck_ext <;> simp [deckMul] <;> ring
  one_mul d := by
    change deckMul deckOne d = d
    apply deck_ext <;> simp [deckMul, deckOne]
  mul_one d := by
    change deckMul d deckOne = d
    apply deck_ext <;> simp [deckMul, deckOne]
  inv_mul_cancel d := by
    change deckMul (deckInv d) d = deckOne
    apply deck_ext <;> simp [deckMul, deckInv, deckOne] <;> ring

def shiftV (c : ℝ) : ℝ := c * (c - 1) / 2

def shiftU (c : ℝ) : ℝ := c * (c - 1) * (2 * c - 1) / 12

def deckMap (d : Deck) (p : Space) : Space :=
  (p.1 + d.a - d.c * p.2.1 - (d.c : ℝ) ^ 2 * p.2.2 / 2 - shiftU d.c,
    p.2.1 + d.b + d.c * p.2.2 + shiftV d.c,
    p.2.2 + d.c)

instance : MulAction Deck Space where
  smul := deckMap
  one_smul p := by
    change deckMap ⟨0, 0, 0⟩ p = p
    rcases p with ⟨u, v, w⟩
    simp [deckMap, shiftU, shiftV]
  mul_smul d e p := by
    change deckMap ⟨d.a + e.a - d.c * e.b, d.b + e.b, d.c + e.c⟩ p =
      deckMap d (deckMap e p)
    simp only [deckMap, Int.cast_add, Int.cast_sub, Int.cast_mul, Prod.mk.injEq]
    unfold shiftU shiftV
    exact ⟨by ring, by ring, by ring⟩

instance : ContinuousConstSMul Deck Space where
  continuous_const_smul d := by
    change Continuous (deckMap d)
    unfold deckMap shiftU shiftV
    fun_prop

def minkowski (p q : Space) : ℝ :=
  p.1 * q.2.2 + p.2.1 * q.2.1 + p.2.2 * q.1

def deckLinear (c : ℝ) (p : Space) : Space :=
  (p.1 - c * p.2.1 - c ^ 2 * p.2.2 / 2, p.2.1 + c * p.2.2, p.2.2)

theorem deckMap_isAffine (d : Deck) (p : Space) :
    deckMap d p = deckLinear d.c p + deckMap d 0 := by
  simp only [deckMap, deckLinear, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk, mul_zero,
    zero_add, sub_zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem deckLinear_preserves_minkowski (c : ℝ) (p q : Space) :
    minkowski (deckLinear c p) (deckLinear c q) = minkowski p q := by
  simp only [minkowski, deckLinear]
  ring

theorem minkowski_nondegenerate (p : Space) (hp : ∀ q, minkowski p q = 0) : p = 0 := by
  have hu := hp (0, 0, 1)
  have hv := hp (0, 1, 0)
  have hw := hp (1, 0, 0)
  simp only [minkowski, mul_one, mul_zero, add_zero, zero_add] at hu hv hw
  exact Prod.ext hu (Prod.ext hv hw)

def flow (t : ℝ) (p : Space) : Space :=
  (p.1 - t * p.2.2, p.2.1 + t, p.2.2)

theorem flow_zero (p : Space) : flow 0 p = p := by
  rcases p with ⟨u, v, w⟩
  simp [flow]

theorem flow_add (s t : ℝ) (p : Space) : flow (s + t) p = flow s (flow t p) := by
  simp only [flow, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

theorem flow_deck (t : ℝ) (d : Deck) (p : Space) :
    flow t (deckMap d p) = deckMap d (flow t p) := by
  simp only [flow, deckMap, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

def shear (p : Space) : Space := (p.1 - p.2.2, p.2.1, p.2.2)

theorem flow_one_deck (p : Space) : flow 1 p = deckMap ⟨0, 1, 0⟩ (shear p) := by
  simp [flow, deckMap, shear, shiftU, shiftV]

theorem shear_no_nondegenerate_form (B : LinearMap.BilinForm ℝ Space)
    (symmetric : ∀ p q, B p q = B q p)
    (invariant : ∀ p q, B (shear p) (shear q) = B p q) :
    ∃ u : Space, u ≠ 0 ∧ ∀ v : Space, B u v = 0 := by
  let e₁ : Space := (1, 0, 0)
  let e₂ : Space := (0, 1, 0)
  let e₃ : Space := (0, 0, 1)
  have hs₁ : shear e₁ = e₁ := by simp [shear, e₁]
  have hs₂ : shear e₂ = e₂ := by simp [shear, e₂]
  have hs₃ : shear e₃ = e₃ - e₁ := by norm_num [shear, e₁, e₃]
  have h11 := invariant e₃ e₁
  rw [hs₃, hs₁, map_sub, LinearMap.sub_apply] at h11
  have h12 := invariant e₃ e₂
  rw [hs₃, hs₂, map_sub, LinearMap.sub_apply] at h12
  have h11' : B e₁ e₁ = 0 := by linarith
  have h12' : B e₁ e₂ = 0 := by linarith
  have h13 := invariant e₃ e₃
  simp only [hs₃, map_sub, LinearMap.sub_apply, symmetric e₃ e₁, h11'] at h13
  have h13' : B e₁ e₃ = 0 := by linarith
  refine ⟨e₁, by norm_num [e₁], ?_⟩
  rintro ⟨u, v, w⟩
  have expand : (u, v, w) = u • e₁ + v • e₂ + w • e₃ := by
    simp [e₁, e₂, e₃]
  rw [expand, map_add, map_add, map_smul, map_smul, map_smul, h11', h12', h13']
  simp

def deckCoords (d : Deck) : Space := (d.a, d.b, d.c)

theorem injective_deckCoords : Function.Injective deckCoords := by
  intro d e h
  exact deck_ext
    (Int.cast_injective (congrArg Prod.fst h))
    (Int.cast_injective (congrArg (fun p : Space => p.2.1) h))
    (Int.cast_injective (congrArg (fun p : Space => p.2.2) h))

/-- Recover the integer deck coordinates from two points in a common orbit. The same
formula is continuous before restricting to orbit pairs. -/
def deckBetween (pq : Space × Space) : Space :=
  let (p, q) := pq
  let c := q.2.2 - p.2.2
  (q.1 - p.1 + c * p.2.1 + c ^ 2 * p.2.2 / 2 + shiftU c,
    q.2.1 - p.2.1 - c * p.2.2 - shiftV c, c)

theorem continuous_deckBetween : Continuous deckBetween := by
  change Continuous fun pq : Space × Space =>
    (pq.2.1 - pq.1.1 + (pq.2.2.2 - pq.1.2.2) * pq.1.2.1 +
        (pq.2.2.2 - pq.1.2.2) ^ 2 * pq.1.2.2 / 2 + shiftU (pq.2.2.2 - pq.1.2.2),
      pq.2.2.1 - pq.1.2.1 - (pq.2.2.2 - pq.1.2.2) * pq.1.2.2 -
        shiftV (pq.2.2.2 - pq.1.2.2), pq.2.2.2 - pq.1.2.2)
  unfold shiftU shiftV
  fun_prop

theorem deckBetween_smul (d : Deck) (p : Space) :
    deckBetween (p, d • p) = deckCoords d := by
  change deckBetween (p, deckMap d p) = deckCoords d
  simp only [deckBetween, deckMap, deckCoords, add_sub_cancel_left, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

instance : IsCancelSMul Deck Space where
  left_cancel' d p q h := (MulAction.injective d) h
  right_cancel' d e p h := injective_deckCoords <| by
    rw [← deckBetween_smul d p, ← deckBetween_smul e p, h]

def integerEmbedding : (ℤ × ℤ × ℤ) → Space :=
  Prod.map ((↑) : ℤ → ℝ) (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ))

theorem integerEmbedding_closed : IsClosedEmbedding integerEmbedding :=
  Int.isClosedEmbedding_coe_real.prodMap
    (Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real)

instance : ProperlyDiscontinuousSMul Deck Space where
  finite_disjoint_inter_image {K L} hK hL := by
    let S : Set Space := deckBetween '' (K ×ˢ L)
    have hS : IsCompact S := (hK.prod hL).image continuous_deckBetween
    have hfinite : (integerEmbedding ⁻¹' S).Finite :=
      isCompact_iff_finite.mp (integerEmbedding_closed.isCompact_preimage hS)
    let tuple (d : Deck) : ℤ × ℤ × ℤ := (d.a, d.b, d.c)
    have tuple_inj : Function.Injective tuple := by
      intro d e h
      exact deck_ext (congrArg Prod.fst h)
        (congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) h)
        (congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h)
    refine (hfinite.preimage tuple_inj.injOn).subset ?_
    rintro d ⟨q, ⟨p, hp, rfl⟩, hq⟩
    change deckCoords d ∈ S
    exact ⟨(p, d • p), ⟨hp, hq⟩, deckBetween_smul d p⟩

abbrev Nilmanifold := MulAction.orbitRel.Quotient Deck Space

def projection : Space → Nilmanifold := Quotient.mk _

theorem quotientCovering : IsQuotientCoveringMap projection Deck :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem sameOrbit (d : Deck) (p : Space) : projection (d • p) = projection p :=
  Quotient.sound ⟨d, rfl⟩

theorem floor_residue (x : ℝ) : x - (⌊x⌋ : ℤ) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), (by linarith [Int.lt_floor_add_one x])⟩

theorem compact_representatives :
    projection '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  let c : ℤ := -⌊p.2.2⌋
  let q : Space := deckMap ⟨0, 0, c⟩ p
  have hq : q.2.2 ∈ Icc (0 : ℝ) 1 := by
    simpa [q, c, deckMap, sub_eq_add_neg] using floor_residue p.2.2
  let a : ℤ := -⌊q.1⌋
  let b : ℤ := -⌊q.2.1⌋
  let r : Space := deckMap ⟨a, b, 0⟩ q
  have hr₁ : r.1 ∈ Icc (0 : ℝ) 1 := by
    simpa [r, a, deckMap, shiftU, sub_eq_add_neg] using floor_residue q.1
  have hr₂ : r.2.1 ∈ Icc (0 : ℝ) 1 := by
    simpa [r, b, deckMap, shiftV, sub_eq_add_neg] using floor_residue q.2.1
  have hr₃ : r.2.2 ∈ Icc (0 : ℝ) 1 := by
    simpa [r, deckMap] using hq
  exact ⟨r, ⟨hr₁, hr₂, hr₃⟩, (sameOrbit ⟨a, b, 0⟩ q).trans (sameOrbit ⟨0, 0, c⟩ p)⟩

instance : CompactSpace Nilmanifold where
  isCompact_univ := by
    rw [← compact_representatives]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      quotientCovering.continuous

def fundamentalGroup_model (p : Space) :
    FundamentalGroup Nilmanifold (projection p) ≃* Deckᵐᵒᵖ :=
  quotientCovering.fundamentalGroupEquiv ⟨p, rfl⟩

theorem infinite_fundamentalGroup (p : Space) :
    Infinite (FundamentalGroup Nilmanifold (projection p)) := by
  have h : Function.Injective (fun n : ℤ => MulOpposite.op (⟨n, 0, 0⟩ : Deck)) :=
    fun _ _ e => congrArg Deck.a (MulOpposite.op_injective e)
  exact Infinite.of_injective _ ((fundamentalGroup_model p).symm.injective.comp h)

def quotientFlow (t : ℝ) : Nilmanifold → Nilmanifold :=
  Quotient.lift (fun p => projection (flow t p)) (by
    rintro p q ⟨d, rfl⟩
    change projection (flow t (deckMap d q)) = projection (flow t q)
    rw [flow_deck]
    exact sameOrbit d _)

@[simp] theorem quotientFlow_projection (t : ℝ) (p : Space) :
    quotientFlow t (projection p) = projection (flow t p) := rfl

theorem quotientFlow_zero (q : Nilmanifold) : quotientFlow 0 q = q := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
  exact congrArg projection (flow_zero p)

theorem quotientFlow_add (s t : ℝ) (q : Nilmanifold) :
    quotientFlow (s + t) q = quotientFlow s (quotientFlow t q) := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
  exact congrArg projection (flow_add s t p)

theorem quotientFlow_one_shear (p : Space) :
    quotientFlow 1 (projection p) = projection (shear p) := by
  rw [quotientFlow_projection, flow_one_deck]
  exact sameOrbit ⟨0, 1, 0⟩ _

theorem quotientFlow_one_fixes_origin :
    quotientFlow 1 (projection 0) = projection 0 := by
  rw [quotientFlow_one_shear]
  congr 1
  simp [shear]

theorem continuous_quotientFlow : Continuous (fun z : ℝ × Nilmanifold => quotientFlow z.1 z.2) := by
  have hq := (IsOpenQuotientMap.id (X := ℝ)).prodMap
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Deck) (T := Space))
  apply hq.isQuotientMap.continuous_iff.mpr
  change Continuous fun z : ℝ × Space => projection (flow z.1 z.2)
  apply quotientCovering.continuous.comp
  unfold flow
  fun_prop

open scoped Manifold ContDiff

def liftChart (p : Space) : OpenPartialHomeomorph Nilmanifold Space :=
  quotientCovering.isCoveringMap.isLocalHomeomorph.localInverseAt p

@[simp] theorem liftChart_inverse (p : Space) :
    ((liftChart p).symm : Space → Nilmanifold) = projection :=
  quotientCovering.isCoveringMap.isLocalHomeomorph.localInverseAt_symm p

theorem projection_liftChart {p : Space} {q : Nilmanifold} (hq : q ∈ (liftChart p).source) :
    projection (liftChart p q) = q :=
  quotientCovering.isCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hq

@[simp] theorem projection_mem_liftChart (p : Space) : projection p ∈ (liftChart p).source :=
  quotientCovering.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source

@[simp] theorem liftChart_projection (p : Space) : liftChart p (projection p) = p :=
  quotientCovering.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self

def liftOf (q : Nilmanifold) : Space := by
  classical
  exact if q = projection 0 then 0 else (Quotient.mk_surjective q).choose

@[simp] theorem projection_liftOf (q : Nilmanifold) : projection (liftOf q) = q := by
  classical
  unfold liftOf
  split
  · next h => exact h.symm
  · exact (Quotient.mk_surjective q).choose_spec

@[simp] theorem liftOf_origin : liftOf (projection 0) = 0 := by
  classical
  simp [liftOf]

instance (priority := 1500) quotientCharts : ChartedSpace Space Nilmanifold where
  atlas := range liftChart
  chartAt q := liftChart (liftOf q)
  mem_chart_source q := by
    simpa only [projection_liftOf] using projection_mem_liftChart (liftOf q)
  chart_mem_atlas q := mem_range_self (liftOf q)

theorem contDiff_deckMap (d : Deck) : ContDiff ℝ ∞ (deckMap d) := by
  unfold deckMap shiftU shiftV
  fun_prop

/-- In the covering charts, a local lift differs from a given lift by a single deck map
on a neighborhood of every point. -/
theorem local_lift_is_deck (p x : Space) (hx : projection x ∈ (liftChart p).source) :
    ∃ d : Deck, (fun y => liftChart p (projection y)) =ᶠ[nhds x] deckMap d := by
  have hproj := projection_liftChart hx
  change projection (liftChart p (projection x)) = projection x at hproj
  obtain ⟨d, hd⟩ := (Quotient.exact hproj : MulAction.orbitRel Deck Space _ _)
  change deckMap d x = liftChart p (projection x) at hd
  have htarget : deckMap d x ∈ (liftChart p).target := by
    rw [hd]
    exact (liftChart p).map_source hx
  have h₁ : ∀ᶠ y in nhds x, projection y ∈ (liftChart p).source :=
    quotientCovering.continuous.continuousAt <| (liftChart p).open_source.mem_nhds hx
  have h₂ : ∀ᶠ y in nhds x, deckMap d y ∈ (liftChart p).target :=
    (contDiff_deckMap d).continuous.continuousAt <| (liftChart p).open_target.mem_nhds htarget
  refine ⟨d, ?_⟩
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  have hinj := quotientCovering.isCoveringMap.isLocalHomeomorph.injOn_localInverseAt_target (x := p)
  apply hinj ((liftChart p).map_source hy₁) hy₂
  exact (projection_liftChart hy₁).trans (sameOrbit d y).symm

instance nilmanifoldSmooth : IsManifold 𝓘(ℝ, Space) ∞ Nilmanifold := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  have h : ContDiffOn ℝ ∞ ((liftChart p).symm.trans (liftChart q))
      ((liftChart p).symm.trans (liftChart q)).source := by
    rw [((liftChart p).symm.trans (liftChart q)).open_source.contDiffOn_iff]
    intro x hx
    have hx' : projection x ∈ (liftChart q).source := by
      have hx₁ := hx.2
      change (liftChart p).symm x ∈ (liftChart q).source at hx₁
      simpa only [liftChart_inverse] using hx₁
    obtain ⟨d, hd⟩ := local_lift_is_deck q x hx'
    apply (contDiff_deckMap d).contDiffAt.congr_of_eventuallyEq
    change (fun y => liftChart q ((liftChart p).symm y)) =ᶠ[nhds x] deckMap d
    simpa only [liftChart_inverse] using hd
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, id_eq] using h

def shearLinear : Space →ₗ[ℝ] Space where
  toFun := shear
  map_add' p q := by
    apply Prod.ext
    · change p.1 + q.1 - (p.2.2 + q.2.2) = p.1 - p.2.2 + (q.1 - q.2.2)
      ring
    · rfl
  map_smul' a p := by
    apply Prod.ext
    · change a * p.1 - a * p.2.2 = a * (p.1 - p.2.2)
      ring
    · rfl

theorem shear_hasFDerivAt (p : Space) : HasFDerivAt shear shearLinear.toContinuousLinearMap p :=
  shearLinear.toContinuousLinearMap.hasFDerivAt

theorem chartAt_origin : chartAt Space (projection 0) = liftChart (0 : Space) := by
  change liftChart (liftOf (projection 0)) = liftChart 0
  rw [liftOf_origin]

theorem timeOne_in_origin_coordinates :
    writtenInExtChartAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) (projection 0) (quotientFlow 1)
      =ᶠ[nhds (0 : Space)] shear := by
  unfold writtenInExtChartAt
  rw [quotientFlow_one_fixes_origin]
  have hmem : ∀ᶠ p : Space in nhds 0, shear p ∈ (liftChart (0 : Space)).target := by
    have h₀ : (0 : Space) ∈ (liftChart (0 : Space)).target :=
      quotientCovering.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    have hs : Continuous shear := shearLinear.toContinuousLinearMap.continuous
    have hzero : shear 0 = 0 := shearLinear.map_zero
    exact hs.continuousAt <| (liftChart _).open_target.mem_nhds (hzero.symm ▸ h₀)
  filter_upwards [hmem] with p hp
  change (chartAt Space (projection 0)) (quotientFlow 1 ((chartAt Space (projection 0)).symm p))
    = shear p
  rw [chartAt_origin, liftChart_inverse, quotientFlow_one_shear]
  simpa only [liftChart_inverse] using (liftChart (0 : Space)).right_inv hp

theorem timeOne_hasMFDerivAt :
    HasMFDerivAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0)
      shearLinear.toContinuousLinearMap := by
  refine ⟨(continuous_quotientFlow.comp (continuous_const.prodMk continuous_id)).continuousAt, ?_⟩
  have h := (shear_hasFDerivAt (0 : Space)).congr_of_eventuallyEq timeOne_in_origin_coordinates
  have hbase : (extChartAt 𝓘(ℝ, Space) (projection 0)) (projection 0) = (0 : Space) := by
    change (chartAt Space (projection 0)) (projection 0) = 0
    rw [chartAt_origin, liftChart_projection]
  rw [hbase]
  exact h.hasFDerivWithinAt

theorem timeOne_has_no_invariant_tangent_form (B : LinearMap.BilinForm ℝ Space)
    (symmetric : ∀ p q, B p q = B q p)
    (isometry : ∀ p q,
      B (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) p)
        (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) q) = B p q) :
    ∃ u : Space, u ≠ 0 ∧ ∀ v : Space, B u v = 0 := by
  rw [timeOne_hasMFDerivAt.mfderiv] at isometry
  exact shear_no_nondegenerate_form B symmetric isometry

def deckCLM (c : ℝ) : Space →L[ℝ] Space :=
  (show Space →ₗ[ℝ] Space from
    { toFun := deckLinear c
      map_add' := by
        intro p q
        rcases p with ⟨a, b, d⟩
        rcases q with ⟨u, v, w⟩
        simp only [deckLinear, Prod.mk_add_mk, Prod.mk.injEq]
        exact ⟨by ring, by ring, trivial⟩
      map_smul' := by
        intro r p
        rcases p with ⟨u, v, w⟩
        simp only [deckLinear, Prod.smul_mk, smul_eq_mul, RingHom.id_apply, Prod.mk.injEq]
        exact ⟨by ring, by ring, trivial⟩ }).toContinuousLinearMap

theorem deckMap_hasFDerivAt (d : Deck) (x : Space) :
    HasFDerivAt (deckMap d) (deckCLM d.c) x := by
  have h := (deckCLM d.c).hasFDerivAt (x := x)
  apply (h.add_const (deckMap d 0)).congr_of_eventuallyEq
  exact Eventually.of_forall (deckMap_isAffine d)

/-- The constant Minkowski metric has matching coordinate expressions on overlaps of the
actual atlas of the quotient manifold. -/
theorem metric_compatible_in_covering_charts (p q x u v : Space)
    (hx : x ∈ ((liftChart p).symm.trans (liftChart q)).source) :
    let C := (liftChart p).symm.trans (liftChart q)
    minkowski (fderiv ℝ C x u) (fderiv ℝ C x v) = minkowski u v := by
  have hx' : projection x ∈ (liftChart q).source := by
    have hx₁ := hx.2
    change (liftChart p).symm x ∈ (liftChart q).source at hx₁
    simpa only [liftChart_inverse] using hx₁
  obtain ⟨d, hd⟩ := local_lift_is_deck q x hx'
  have he : (↑((liftChart p).symm.trans (liftChart q)) : Space → Space) =ᶠ[nhds x] deckMap d := by
    change (fun y => liftChart q ((liftChart p).symm y)) =ᶠ[nhds x] deckMap d
    simpa only [liftChart_inverse] using hd
  have hderiv := ((deckMap_hasFDerivAt d x).congr_of_eventuallyEq he).fderiv
  dsimp only
  rw [hderiv]
  exact deckLinear_preserves_minkowski d.c u v

theorem smooth_quotientFlow :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) 𝓘(ℝ, Space) ∞
      (fun z : ℝ × Nilmanifold => quotientFlow z.1 z.2) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_quotientFlow.continuousAt, ?_⟩
  let p := liftOf z.2
  let q := liftOf (quotientFlow z.1 z.2)
  have hq : projection q = quotientFlow z.1 z.2 := projection_liftOf _
  have hcoord : projection (flow z.1 p) ∈ (liftChart q).source := by
    rw [← quotientFlow_projection, projection_liftOf]
    rw [← hq]
    exact projection_mem_liftChart q
  obtain ⟨d, hd⟩ := local_lift_is_deck q (flow z.1 p) hcoord
  have hc : ContDiff ℝ ∞ (fun a : ℝ × Space => flow a.1 a.2) := by
    unfold flow
    fun_prop
  have hsrc : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) z) z = (z.1, p) := by
    change (z.1, liftChart p z.2) = (z.1, p)
    conv_lhs => rw [← projection_liftOf z.2, liftChart_projection]
  rw [hsrc]
  apply ContDiffAt.contDiffWithinAt
  apply ((contDiff_deckMap d).comp hc).contDiffAt.congr_of_eventuallyEq
  have hg : Tendsto (fun a : ℝ × Space => flow a.1 a.2) (nhds (z.1, p))
      (nhds (flow z.1 p)) := hc.continuous.continuousAt
  have hcomp := hd.comp_tendsto hg
  change (fun a : ℝ × Space => liftChart q (quotientFlow a.1 ((liftChart p).symm a.2)))
      =ᶠ[nhds (z.1, p)] deckMap d ∘ (fun a => flow a.1 a.2)
  filter_upwards [hcomp] with a ha
  simpa only [Function.comp_apply, liftChart_inverse, quotientFlow_projection] using ha

/-- Affine coordinates exhibit that the action takes every projected straight geodesic
to another projected straight geodesic, with the same parameter. -/
theorem flow_preserves_projected_lines (t : ℝ) (p v : Space) :
    ∃ q w : Space, ∀ s : ℝ,
      quotientFlow t (projection (p + s • v)) = projection (q + s • w) := by
  refine ⟨flow t p, (v.1 - t * v.2.2, v.2), ?_⟩
  intro s
  rw [quotientFlow_projection]
  congr 1
  rcases p with ⟨a, b, c⟩
  rcases v with ⟨u, v, w⟩
  simp only [flow, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

def diagonalBasis (x : Space) : Space := (x.1 + x.2.2, x.2.1, x.1 - x.2.2)

theorem minkowski_diagonal (u v : Space) :
    minkowski (diagonalBasis u) (diagonalBasis v) =
      2 * u.1 * v.1 + u.2.1 * v.2.1 - 2 * u.2.2 * v.2.2 := by
  unfold minkowski diagonalBasis
  ring

theorem diagonalBasis_bijective : Function.Bijective diagonalBasis := by
  let inv : Space → Space := fun p => ((p.1 + p.2.2) / 2, p.2.1, (p.1 - p.2.2) / 2)
  have left : Function.LeftInverse inv diagonalBasis := by
    rintro ⟨u, v, w⟩
    change (((u + w) + (u - w)) / 2, v, ((u + w) - (u - w)) / 2) = (u, v, w)
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  have right : Function.RightInverse inv diagonalBasis := by
    rintro ⟨u, v, w⟩
    change ((u + w) / 2 + (u - w) / 2, v, (u + w) / 2 - (u - w) / 2) = (u, v, w)
    exact Prod.ext (by ring) (Prod.ext rfl (by ring))
  exact ⟨left.injective, right.surjective⟩

/-- Affinely parametrized geodesics, read as local straight lines in the covering atlas.
For the metric with constant coefficients in this atlas, its Levi-Civita equation in a chart
is the flat equation. -/
def IsChartLine (γ : ℝ → Nilmanifold) : Prop :=
  ∀ t : ℝ, ∃ (p a v : Space), ∀ᶠ s in nhds t,
    γ s ∈ (liftChart p).source ∧ liftChart p (γ s) = a + s • v

theorem chartLine_iff_locally_projected_line (γ : ℝ → Nilmanifold) :
    IsChartLine γ ↔
      ∀ t : ℝ, ∃ (a v : Space), γ =ᶠ[nhds t] fun s => projection (a + s • v) := by
  constructor
  · intro h t
    obtain ⟨p, a, v, h⟩ := h t
    refine ⟨a, v, ?_⟩
    filter_upwards [h] with s hs
    rw [← hs.2, projection_liftChart hs.1]
  · intro h t
    obtain ⟨a, v, h⟩ := h t
    let p := a + t • v
    have hp' : p ∈ (liftChart p).target :=
      quotientCovering.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    have hline : Continuous (fun s : ℝ => a + s • v) := by fun_prop
    have htarget : ∀ᶠ s in nhds t, a + s • v ∈ (liftChart p).target :=
      hline.continuousAt <| (liftChart p).open_target.mem_nhds hp'
    refine ⟨p, a, v, ?_⟩
    filter_upwards [h, htarget] with s hs htarget
    rw [hs]
    have hproj : projection (a + s • v) = (liftChart p).symm (a + s • v) :=
      congrFun (liftChart_inverse p).symm _
    rw [hproj]
    exact ⟨(liftChart p).map_target htarget, (liftChart p).right_inv htarget⟩

theorem action_preserves_chartLines (t : ℝ) (γ : ℝ → Nilmanifold) (hγ : IsChartLine γ) :
    IsChartLine (quotientFlow t ∘ γ) := by
  rw [chartLine_iff_locally_projected_line] at hγ ⊢
  intro s
  obtain ⟨p, v, hp⟩ := hγ s
  obtain ⟨q, w, hq⟩ := flow_preserves_projected_lines t p v
  refine ⟨q, w, ?_⟩
  filter_upwards [hp] with r hr
  exact (congrArg (quotientFlow t) hr).trans (hq r)

end
end Slot15.MO488481

open Slot15.MO488481
open Filter Set Topology
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_488481.main := by
  refine ⟨Nilmanifold, inferInstance, quotientCharts, projection 0,
    fun z => quotientFlow z.1 z.2, inferInstance, inferInstance,
    ContinuousConstSMul.secondCountableTopology, inferInstance,
    nilmanifoldSmooth, infinite_fundamentalGroup 0, ?_, smooth_quotientFlow,
    quotientFlow_zero, quotientFlow_add, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ x hx
    have hx' : projection x ∈ (liftChart q).source := by
      have hx₁ := hx.2
      change (liftChart p).symm x ∈ (liftChart q).source at hx₁
      simpa only [liftChart_inverse] using hx₁
    obtain ⟨d, hd⟩ := local_lift_is_deck q x hx'
    have he : (↑((liftChart p).symm.trans (liftChart q)) : Space → Space)
        =ᶠ[nhds x] deckMap d := by
      change (fun y => liftChart q ((liftChart p).symm y)) =ᶠ[nhds x] deckMap d
      simpa only [liftChart_inverse] using hd
    exact ⟨deckCLM d.c, deckMap d 0, he.trans (Eventually.of_forall (deckMap_isAffine d)),
      deckLinear_preserves_minkowski d.c⟩
  · rintro γ s t ⟨_, ⟨p, rfl⟩, a, v, h⟩
    obtain ⟨q, w, hq⟩ := flow_preserves_projected_lines s a v
    let r := q + t • w
    have hr : r ∈ (liftChart r).target :=
      quotientCovering.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    have hline : Continuous (fun x : ℝ => q + x • w) := by fun_prop
    have htarget : ∀ᶠ x in nhds t, q + x • w ∈ (liftChart r).target :=
      hline.continuousAt <| (liftChart r).open_target.mem_nhds hr
    refine ⟨liftChart r, ⟨r, rfl⟩, q, w, ?_⟩
    filter_upwards [h, htarget] with y hy htarget
    have hstart : γ y = projection (a + y • v) := by
      rw [← hy.2, projection_liftChart hy.1]
    change quotientFlow s (γ y) ∈ (liftChart r).source ∧
      liftChart r (quotientFlow s (γ y)) = q + y • w
    rw [hstart, hq y]
    have hproj : projection (q + y • w) = (liftChart r).symm (q + y • w) :=
      congrFun (liftChart_inverse r).symm _
    rw [hproj]
    exact ⟨(liftChart r).map_target htarget, (liftChart r).right_inv htarget⟩
  · rintro ⟨B, hsymm, hnondeg, hinv⟩
    have hiso : ∀ u v : Space,
        B (projection 0) (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) u)
          (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) v) =
        B (projection 0) u v := by
      intro u v
      have h := hinv 1 (projection 0) u v
      change B (quotientFlow 1 (projection 0))
          (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) u)
          (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (quotientFlow 1) (projection 0) v) =
        B (projection 0) u v at h
      rw [quotientFlow_one_fixes_origin] at h
      exact h
    obtain ⟨u, hne, hu⟩ := timeOne_has_no_invariant_tangent_form
      (B (projection 0)) (hsymm (projection 0)) hiso
    exact hne (hnondeg (projection 0) u hu)
