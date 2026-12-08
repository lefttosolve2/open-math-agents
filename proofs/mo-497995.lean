import OMAStatements.S_mo_497995
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Disproof of MO 497995: Harmonic 1-forms on a cohomology torus

We refute the question at `n = 3` on the smooth 3-torus `M = T³ = (ℝ / 2πℤ)³` itself (whose de Rham
cohomology ring is isomorphic to that of `T³` via the identity map).

Equip `T³` with the smooth global coframe
`e¹ = dx`, `e² = dy - sin(z) dx`, `e³ = dz`,
the smooth Riemannian metric `g = (e¹)² + (e²)² + (e³)²`, and the standard smooth orientation
`μ = dx ∧ dy ∧ dz = e¹ ∧ e² ∧ e³`. For the smooth 1-form `ω = e¹ = dx`, we have `dω = 0` and
`⋆ω = e² ∧ e³ = (dy - sin(z) dx) ∧ dz = dy ∧ dz + sin(z) dz ∧ dx`,
which also satisfies `d(⋆ω) = 0` (since `dz ∧ dz = 0`), so `ω` is `g`-harmonic.

Suppose `⋆ω = β₀ ∧ β₁` for closed smooth 1-forms `β₀, β₁ ∈ Ω¹(T³)` with `2π`-periodic coefficient
triples `(aⱼ, bⱼ, cⱼ)` and 1-cycle periods `(Aⱼ, Bⱼ, Cⱼ)` (`j = 0, 1`). Integrating `β₀ ∧ β₁ = ⋆ω`
over the three coordinate 2-tori gives
`B₀ C₁ - B₁ C₀ = (2π)²`, `C₀ A₁ - C₁ A₀ = 0` (since `∫₀²π sin(z) dz = 0`), `A₀ B₁ - A₁ B₀ = 0`,
forcing `A₀ = A₁ = 0`. On the slice `z = π / 2` where `sin(π / 2) = 1`, the closed linear
combination `C₁ β₀ - C₀ β₁` therefore has `x`-period `0` and `y`-period `(2π)²`, yet its value on
the diagonal tangent `∂ₓ + ∂ᵧ` vanishes identically along the closed loop `t ↦ (t, t, π / 2)`
because `b₀ c₁ - b₁ c₀ = 1`, `c₀ a₁ - c₁ a₀ = 1`, and `a₀ b₁ - a₁ b₀ = 0` imply `aⱼ + bⱼ = 0`.
Integrating around `t ∈ [0, 2π]` yields `-(2π)³ = 0`, a contradiction.
-/

open Set MeasureTheory Filter Topology
open scoped BigOperators Manifold

namespace Mo497995

open OMA.S_mo_497995

/-! ### Section 1: Explicit smooth 3-torus `T³ = (ℝ / 2πℤ)³` -/

private noncomputable abbrev period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := Real.two_pi_pos

private abbrev S1 : Type := AddCircle period

private abbrev Torus3 : Type := Fin 3 → S1

private noncomputable def eBasis (i : Fin 3) : Euc 3 := EuclideanSpace.single i 1

private def vec3 (x y z : ℝ) : Euc 3 := WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![x, y, z]

private theorem vec3_apply_0 (x y z : ℝ) : vec3 x y z 0 = x := rfl
private theorem vec3_apply_1 (x y z : ℝ) : vec3 x y z 1 = y := rfl
private theorem vec3_apply_2 (x y z : ℝ) : vec3 x y z 2 = z := rfl

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem euc3_eq (u : Euc 3) : u = u 0 • eBasis 0 + u 1 • eBasis 1 + u 2 • eBasis 2 := by
  ext i
  fin_cases i <;> simp [eBasis]

private theorem contDiff_vec3 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => vec3 p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp
    (contDiff_pi' fun i => ?_)
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd

private noncomputable def proj (u : Euc 3) : Torus3 := fun i => (u i : S1)

private theorem proj_surjective : Function.Surjective proj := fun x =>
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i =>
      Classical.choose (QuotientAddGroup.mk'_surjective _ (x i)),
    funext fun i => Classical.choose_spec (QuotientAddGroup.mk'_surjective _ (x i))⟩

private theorem continuous_proj : Continuous proj :=
  continuous_pi fun i => continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

private theorem isOpenMap_proj : IsOpenMap proj := by
  have h1 : IsOpenMap (fun t : ℝ => (t : S1)) := QuotientAddGroup.isOpenMap_coe
  have hpi : IsOpenMap (fun f : Fin 3 → ℝ => fun i => (f i : S1)) :=
    IsOpenMap.piMap (fun _ => h1)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk'_surjective _)
  have heq : proj = (fun f : Fin 3 → ℝ => fun i => (f i : S1)) ∘
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)) := rfl
  exact heq ▸ hpi.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap

private theorem proj_eq_iff (u v : Euc 3) :
    proj u = proj v ↔ ∀ i : Fin 3, ∃ m : ℤ, u i - v i = (m : ℝ) * period := by
  simp only [proj, funext_iff]
  refine forall_congr' fun i => ?_
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨-m, by simp only [zsmul_eq_mul, Int.cast_neg] at hm ⊢; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨-m, by simp only [zsmul_eq_mul, Int.cast_neg]; linarith⟩

private theorem proj_add_period (u : Euc 3) (m : Fin 3 → ℤ) :
    proj (u + (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (m i : ℝ) * period)) = proj u := by
  rw [proj_eq_iff]
  intro i
  exact ⟨m i, by change u i + (m i : ℝ) * period - u i = (m i : ℝ) * period; ring⟩

private def cube (a : Euc 3) : Set (Euc 3) :=
  {u | ∀ i : Fin 3, |u i - a i| < Real.pi / 2}

private theorem isOpen_cube (a : Euc 3) : IsOpen (cube a) := by
  have heq : cube a = ⋂ i : Fin 3, {u : Euc 3 | |u i - a i| < Real.pi / 2} := by
    ext u; simp [cube]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((PiLp.continuous_apply 2 _ i).sub continuous_const).abs

private theorem self_mem_cube (a : Euc 3) : a ∈ cube a := fun i => by
  simp [Real.pi_pos]

private theorem injOn_proj_cube (a : Euc 3) : Set.InjOn proj (cube a) := by
  intro u hu v hv huv
  have hm := (proj_eq_iff u v).mp huv
  ext i
  rcases hm i with ⟨m, hmi⟩
  have hlt : |(u i - v i)| < Real.pi := by
    have h1 := hu i
    have h2 := hv i
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  have hm0 : m = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have hge : period ≤ |u i - v i| := by
      rw [hmi, abs_mul, abs_of_pos period_pos]
      nlinarith [period_pos]
    linarith [Real.pi_pos]
  have : u i - v i = 0 := by simpa [hm0] using hmi
  linarith

private noncomputable def fwdChart (a : Euc 3) : OpenPartialHomeomorph (Euc 3) Torus3 where
  toFun := proj
  invFun x :=
    open scoped Classical in
    if h : x ∈ proj '' cube a then Classical.choose h else a
  source := cube a
  target := proj '' cube a
  map_source' _ hu := ⟨_, hu, rfl⟩
  map_target' x hx := by
    classical
    simp only [dif_pos hx]
    exact (Classical.choose_spec hx).1
  left_inv' u hu := by
    classical
    have hx : proj u ∈ proj '' cube a := ⟨u, hu, rfl⟩
    simp only [dif_pos hx]
    exact injOn_proj_cube a (Classical.choose_spec hx).1 hu (Classical.choose_spec hx).2
  right_inv' x hx := by
    classical
    simp only [dif_pos hx]
    exact (Classical.choose_spec hx).2
  open_source := isOpen_cube a
  open_target := isOpenMap_proj _ (isOpen_cube a)
  continuousOn_toFun := continuous_proj.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_def.mpr fun U hU => ?_
    rw [isOpen_induced_iff]
    refine ⟨proj '' (U ∩ cube a), isOpenMap_proj _ (hU.inter (isOpen_cube a)), ?_⟩
    ext ⟨x, hx⟩
    classical
    have hspec := Classical.choose_spec hx
    change x ∈ proj '' (U ∩ cube a) ↔
      (if h : x ∈ proj '' cube a then Classical.choose h else a) ∈ U
    rw [dif_pos hx, mem_image]
    constructor
    · rintro ⟨w, ⟨hwU, hwc⟩, hwx⟩
      exact (injOn_proj_cube a hwc hspec.1 (hwx.trans hspec.2.symm)) ▸ hwU
    · intro hcU; exact ⟨Classical.choose hx, ⟨hcU, hspec.1⟩, hspec.2⟩

private noncomputable def torusChart (a : Euc 3) : OpenPartialHomeomorph Torus3 (Euc 3) :=
  (fwdChart a).symm

private noncomputable abbrev torusChartedSpace : ChartedSpace (Euc 3) Torus3 where
  atlas := Set.range torusChart
  chartAt x := torusChart (Classical.choose (proj_surjective x))
  mem_chart_source x :=
    ⟨Classical.choose (proj_surjective x), self_mem_cube _,
      Classical.choose_spec (proj_surjective x)⟩
  chart_mem_atlas _ := ⟨_, rfl⟩

private theorem transition_eventuallyEq (a b u₀ : Euc 3) (hu₀ : u₀ ∈ cube a)
    (himg : proj u₀ ∈ proj '' cube b) :
    (fun u => torusChart b (proj u)) =ᶠ[𝓝 u₀]
      (fun u => u + (torusChart b (proj u₀) - u₀)) := by
  set v₀ := torusChart b (proj u₀)
  have hv₀ : v₀ ∈ cube b := (fwdChart b).map_target himg
  have hpv₀ : proj v₀ = proj u₀ := (fwdChart b).right_inv himg
  have hopen : IsOpen {u : Euc 3 | u ∈ cube a ∧ u + (v₀ - u₀) ∈ cube b} :=
    (isOpen_cube a).inter ((isOpen_cube b).preimage (continuous_id.add continuous_const))
  have hmem : u₀ ∈ {u : Euc 3 | u ∈ cube a ∧ u + (v₀ - u₀) ∈ cube b} :=
    ⟨hu₀, by simpa using hv₀⟩
  filter_upwards [hopen.mem_nhds hmem] with u ⟨_, hub⟩
  have hproj : proj (u + (v₀ - u₀)) = proj u := by
    rw [proj_eq_iff] at hpv₀ ⊢
    intro i
    rcases hpv₀ i with ⟨m, hm⟩
    exact ⟨m, by
      change u i + (v₀ i - u₀ i) - u i = (m : ℝ) * period
      linarith⟩
  have hlinv : torusChart b (proj (u + (v₀ - u₀))) = u + (v₀ - u₀) :=
    (fwdChart b).left_inv hub
  rwa [hproj] at hlinv

private theorem torusIsManifold :
    @IsManifold ℝ _ (Euc 3) _ _ (Euc 3) _ (𝓡 3) (⊤ : ℕ∞) Torus3 _ torusChartedSpace := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  have : HasGroupoid Torus3 (contDiffGroupoid (⊤ : ℕ∞) (𝓡 3)) := ⟨by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · intro u₀ hu₀
      have hev := transition_eventuallyEq a b u₀ hu₀.1.1 hu₀.1.2
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun u : Euc 3 => u + (torusChart b (proj u₀) - u₀)) u₀ :=
        contDiffAt_id.add contDiffAt_const
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro u₀ hu₀
      have hev := transition_eventuallyEq b a u₀ hu₀.1.1 hu₀.1.2
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun u : Euc 3 => u + (torusChart a (proj u₀) - u₀)) u₀ :=
        contDiffAt_id.add contDiffAt_const
      exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt⟩
  exact ⟨⟩

private theorem torus_t2 : T2Space Torus3 := by
  have : Fact (0 < period) := ⟨period_pos⟩
  infer_instance

private theorem torus_compact : CompactSpace Torus3 := by
  have : Fact (0 < period) := ⟨period_pos⟩
  infer_instance

private theorem torus_secondCountable : SecondCountableTopology Torus3 := by
  rcases TopologicalSpace.exists_countable_basis (Euc 3) with ⟨B, hBc, hBn, hBb⟩
  refine ⟨⟨(fun s => proj '' s) '' B, hBc.image _, ?_⟩⟩
  exact (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (α := Torus3)
    (by rintro _ ⟨s, hsB, rfl⟩; exact isOpenMap_proj s (hBb.isOpen hsB))
    (by
      intro x U hxU hUo
      rcases proj_surjective x with ⟨u, rfl⟩
      rcases hBb.exists_subset_of_mem_open hxU (hUo.preimage continuous_proj) with
        ⟨s, hsB, hus, hsU⟩
      exact ⟨proj '' s, ⟨s, hsB, rfl⟩, ⟨u, hus, rfl⟩, image_subset_iff.mpr hsU⟩)).eq_generateFrom

private theorem mfderiv_torusChart_symm (a u : Euc 3) (hu : u ∈ cube a) :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    mfderiv (𝓡 3) (𝓡 3) (torusChart a).symm u = ContinuousLinearMap.id ℝ (Euc 3) := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  set c := Classical.choose (proj_surjective (proj u))
  have hc_eq : chartAt (Euc 3) ((torusChart a).symm u) = torusChart c := rfl
  have himg : proj u ∈ proj '' cube c :=
    ⟨c, self_mem_cube c, Classical.choose_spec (proj_surjective (proj u))⟩
  have hev := transition_eventuallyEq a c u hu himg
  have hfd : HasFDerivAt (fun y : Euc 3 => torusChart c (proj y))
      (ContinuousLinearMap.id ℝ (Euc 3)) u :=
    ((hasFDerivAt_id u).add_const (torusChart c (proj u) - u)).congr_of_eventuallyEq hev
  have hca : ContinuousAt (torusChart a).symm u := continuous_proj.continuousAt
  have hmd : HasMFDerivAt (𝓡 3) (𝓡 3) (torusChart a).symm u
      (ContinuousLinearMap.id ℝ (Euc 3)) :=
    ⟨hca, hfd.hasFDerivWithinAt⟩
  exact hmd.mfderiv

private theorem chartPullback_torus (a u : Euc 3) (hu : u ∈ cube a) {k : ℕ} :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    ∀ (α : ∀ x : Torus3, TangentSpace (𝓡 3) x [⋀^Fin k]→ₗ[ℝ] ℝ),
      chartPullbackForm (torusChart a) α u = α (proj u) := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  intro _ α; ext v
  simp only [chartPullbackForm]
  have hm := mfderiv_torusChart_symm a u hu
  rw [hm]; rfl

private theorem chartPullback_torus_apply (a u : Euc 3) (hu : u ∈ cube a) {k : ℕ} :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    ∀ (α : ∀ x : Torus3, TangentSpace (𝓡 3) x [⋀^Fin k]→ₗ[ℝ] ℝ) (v : Fin k → Euc 3),
      chartPullbackForm (torusChart a) α u v = α (proj u) v :=
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  fun α v => AlternatingMap.congr_fun (chartPullback_torus a u hu α) v

private theorem torus_isSmoothTorus :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    IsSmoothTorus 3 Torus3 := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  refine ⟨proj, proj_surjective, proj_eq_iff, fun u => ⟨fwdChart u, self_mem_cube u,
    fun _ _ => rfl, ?_, ?_⟩⟩
  · intro w hw
    set c := Classical.choose (proj_surjective (proj w))
    have hc_eq : chartAt (Euc 3) (fwdChart u w) = torusChart c := rfl
    have himg : proj w ∈ proj '' cube c :=
      ⟨c, self_mem_cube c, Classical.choose_spec (proj_surjective (proj w))⟩
    have hev := transition_eventuallyEq u c w hw himg
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euc 3 => torusChart c (proj y)) w :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev
    rw [contMDiffWithinAt_iff]
    refine ⟨continuous_proj.continuousWithinAt, ?_⟩
    exact hcd.contDiffWithinAt
  · intro x hx
    set c := Classical.choose (proj_surjective x)
    have hc_eq : chartAt (Euc 3) x = torusChart c := rfl
    set w := torusChart c x
    have hw : w ∈ cube c := (fwdChart c).map_target
      ⟨c, self_mem_cube c, Classical.choose_spec (proj_surjective x)⟩
    have hpw : proj w = x := (fwdChart c).right_inv
      ⟨c, self_mem_cube c, Classical.choose_spec (proj_surjective x)⟩
    have hev := transition_eventuallyEq c u w hw (hpw.symm ▸ hx)
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euc 3 => torusChart u (proj y)) w :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev
    rw [contMDiffWithinAt_iff]
    refine ⟨(fwdChart u).continuousOn_invFun x hx, ?_⟩
    exact hcd.contDiffWithinAt

private theorem isExact_of_eq_zero {k : ℕ} :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    ∀ (α : DiffForm 3 Torus3 k), (∀ x, α.toFun x = 0) → IsExactForm α := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  intro _
  induction k with
  | zero =>
    rintro ⟨tf, _⟩ h0
    have htf : tf = (zeroForm 3 Torus3 0).toFun := funext h0
    subst htf; rfl
  | succ m _ =>
    intro α h0
    refine ⟨zeroForm 3 Torus3 m, ?_⟩
    rintro _ ⟨a, rfl⟩ u hu v
    rw [chartPullback_torus_apply a u hu α.toFun v, h0 (proj u)]
    change (0 : ℝ) = _
    have hzero : ∀ r : Fin (m + 1),
        (fun y => chartPullbackForm (torusChart a) (zeroForm 3 Torus3 m).toFun y
          (r.removeNth v)) = fun _ => (0 : ℝ) := fun r => funext fun _ => rfl
    simp [hzero]

private theorem torus_isCohomologyTorus :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    IsCohomologyTorus 3 Torus3 := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  refine ⟨Torus3, inferInstance, torus_t2, torus_secondCountable, torus_compact,
    torusChartedSpace, torusIsManifold, torus_isSmoothTorus, fun _ => id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact Iff.rfl
  · intro _ β; exact ⟨β, isExact_of_eq_zero _ fun x => sub_self (β.1.toFun x)⟩
  · intro _ _ _ _ h; exact isExact_of_eq_zero _ fun x => by simp [subForm, h]
  · intro _ _ _ _ h; exact isExact_of_eq_zero _ fun x => by simp [subForm, h]
  · intro _ _ _ _ γ δ hγ hδ
    exact isExact_of_eq_zero _ fun x => by simp [subForm, hγ x, hδ x]
  · intro u hu; exact isExact_of_eq_zero _ fun x => by simp [subForm, hu]

/-! ### Section 2: Wedge-product evaluation in degrees `1, 2, 3` -/

private theorem modSumCongr_1_0_univ :
    (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 1) (Fin 0))) =
      {Quotient.mk'' (1 : Equiv.Perm (Fin 1 ⊕ Fin 0))} := by
  ext q
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  refine Quotient.inductionOn' q fun σ => Quotient.sound' ?_
  rw [QuotientGroup.leftRel_apply]
  refine ⟨⟨1, 1⟩, ?_⟩
  ext x
  rcases x with i | i
  · fin_cases i
    rcases h : σ⁻¹ (Sum.inl 0) with j | j
    · fin_cases j; simp [h]
    · exact Fin.elim0 j
  · exact Fin.elim0 i

private theorem wedgeCovectors_two_apply {V : Type} [AddCommGroup V] [Module ℝ V]
    (β : Fin 2 → (V [⋀^Fin 1]→ₗ[ℝ] ℝ)) (v : Fin 2 → V) :
    wedgeCovectors β v = β 0 ![v 0] * β 1 ![v 1] - β 0 ![v 1] * β 1 ![v 0] := by
  classical
  have h1 : ∀ (γ : Fin 1 → (V [⋀^Fin 1]→ₗ[ℝ] ℝ)) (w : Fin 1 → V),
      wedgeCovectors γ w = γ 0 ![w 0] := by
    intro γ w
    simp only [wedgeCovectors, wedgeAlt, AlternatingMap.domDomCongr_apply,
      LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply,
      modSumCongr_1_0_univ, Finset.sum_singleton,
      AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
    change (TensorProduct.lid ℝ ℝ) (γ 0 _ ⊗ₜ[ℝ] (1 : ℝ)) = γ 0 ![w 0]
    rw [TensorProduct.lid_tmul, smul_eq_mul, mul_one]
    congr 1; funext i; fin_cases i; rfl
  let τ : Equiv.Perm (Fin 1 ⊕ Fin 1) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  have hne : (Quotient.mk'' (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) :
      Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)) ≠ Quotient.mk'' τ := by
    intro heq
    rcases QuotientGroup.leftRel_apply.mp (Quotient.exact' heq) with ⟨⟨_, _⟩, hsl⟩
    have := Equiv.congr_fun hsl (Sum.inl 0)
    simp [τ] at this
  have huniv : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 1) (Fin 1))) =
      {Quotient.mk'' 1, Quotient.mk'' τ} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn' q fun σ => ?_
    rcases h : σ (Sum.inl 0) with i | i
    · fin_cases i
      left; refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ⟨⟨1, 1⟩, ?_⟩)
      ext x; rcases x with j | j <;> fin_cases j
      · apply σ.injective; simp [h]
      · rcases h2 : σ (Sum.inr 0) with k | k
        · fin_cases k
          exact absurd (σ.injective (h2.trans h.symm)) (by simp)
        · fin_cases k; apply σ.injective; simp [h2]
    · fin_cases i
      right; refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ⟨⟨1, 1⟩, ?_⟩)
      ext x; rcases x with j | j <;> fin_cases j
      · apply σ.injective; simp [τ, h]
      · apply σ.injective
        rcases h2 : σ (Sum.inr 0) with k | k
        · fin_cases k; simp [τ, h2]
        · fin_cases k; exact absurd (σ.injective (h2.trans h.symm)) (by simp)
  have hsτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by simp)
  let u : Fin 1 ⊕ Fin 1 → V := v ∘ finCongr (show 1 + 1 = 2 from rfl) ∘ finSumFinEquiv
  let r0 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 1) := Quotient.mk'' 1
  let r1 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 1) := Quotient.mk'' τ
  have huniv' : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 1) (Fin 1))) = {r0, r1} := huniv
  have hne' : r0 ≠ r1 := hne
  change (TensorProduct.lid ℝ ℝ) (((β 0).domCoprod (wedgeCovectors (Fin.tail β))) u) = _
  rw [AlternatingMap.domCoprod_apply, huniv', Finset.sum_pair hne']
  change (TensorProduct.lid ℝ ℝ)
    (AlternatingMap.domCoprod.summand (β 0) (wedgeCovectors (Fin.tail β)) (Quotient.mk'' 1) u +
     AlternatingMap.domCoprod.summand (β 0) (wedgeCovectors (Fin.tail β)) (Quotient.mk'' τ) u) = _
  rw [map_add, AlternatingMap.domCoprod.summand_mk'', AlternatingMap.domCoprod.summand_mk'',
    Equiv.Perm.sign_one, hsτ]
  have t1 : (TensorProduct.lid ℝ ℝ)
      (((1 : ℤˣ) • MultilinearMap.domDomCongr (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))
        ((β 0).toMultilinearMap.domCoprod (wedgeCovectors (Fin.tail β)).toMultilinearMap)) u) =
      β 0 ![v 0] * β 1 ![v 1] := by
    rw [one_smul, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      TensorProduct.lid_tmul, smul_eq_mul]
    change β 0 (fun i => u (Sum.inl i)) * wedgeCovectors (Fin.tail β) (fun i => u (Sum.inr i)) = _
    rw [h1]
    have a0 : (fun i : Fin 1 => u (Sum.inl i)) = ![v 0] := by funext i; fin_cases i; rfl
    rw [a0]; rfl
  have t2 : (TensorProduct.lid ℝ ℝ)
      (((-1 : ℤˣ) • MultilinearMap.domDomCongr τ
        ((β 0).toMultilinearMap.domCoprod (wedgeCovectors (Fin.tail β)).toMultilinearMap)) u) =
      -(β 0 ![v 1] * β 1 ![v 0]) := by
    have hsm : ((-1 : ℤˣ) : ℤ) = -1 := rfl
    rw [Units.smul_def, hsm, neg_one_zsmul]
    change (TensorProduct.lid ℝ ℝ)
      (-(MultilinearMap.domDomCongr τ
        ((β 0).toMultilinearMap.domCoprod (wedgeCovectors (Fin.tail β)).toMultilinearMap) u)) = _
    rw [map_neg, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      TensorProduct.lid_tmul, smul_eq_mul]
    change -(β 0 (fun i => u (τ (Sum.inl i))) *
      wedgeCovectors (Fin.tail β) (fun i => u (τ (Sum.inr i)))) = _
    rw [h1]
    have a0 : (fun i : Fin 1 => u (τ (Sum.inl i))) = ![v 1] := by funext i; fin_cases i; rfl
    have a1 : ![u (τ (Sum.inr 0))] = ![v 0] := by funext i; fin_cases i; rfl
    rw [a0, a1]; rfl
  rw [t1, t2, sub_eq_add_neg]

private theorem wedgeAlt_one_two_apply {V : Type} [AddCommGroup V] [Module ℝ V]
    (α : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (η : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v : Fin 3 → V) :
    (wedgeAlt α η).domDomCongr (finCongr (show 1 + 2 = 3 from rfl)) v =
      α ![v 0] * η ![v 1, v 2] - α ![v 1] * η ![v 0, v 2] + α ![v 2] * η ![v 0, v 1] := by
  let σ0 : Equiv.Perm (Fin 1 ⊕ Fin 2) := 1
  let σ1 : Equiv.Perm (Fin 1 ⊕ Fin 2) := Equiv.swap (Sum.inl 0) (Sum.inr 0)
  let σ2 : Equiv.Perm (Fin 1 ⊕ Fin 2) := Equiv.swap (Sum.inl 0) (Sum.inr 1)
  let q0 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 2) := Quotient.mk'' σ0
  let q1 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 2) := Quotient.mk'' σ1
  let q2 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 2) := Quotient.mk'' σ2
  have himg : ∀ {ρ₁ ρ₂ : Equiv.Perm (Fin 1 ⊕ Fin 2)},
      (Quotient.mk'' ρ₁ : Equiv.Perm.ModSumCongr (Fin 1) (Fin 2)) = Quotient.mk'' ρ₂ →
      ρ₁ (Sum.inl 0) = ρ₂ (Sum.inl 0) := by
    intro ρ₁ ρ₂ h
    rcases QuotientGroup.leftRel_apply.mp (Quotient.exact' h) with ⟨⟨sl, sr⟩, hsl⟩
    have hsub : sl 0 = 0 := Subsingleton.elim _ _
    have := congrArg ρ₁ (Equiv.congr_fun hsl (Sum.inl 0))
    classical
    simpa [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, hsub] using this
  have h01 : q0 ≠ q1 := fun h => by have := himg h; simp [σ0, σ1] at this
  have h02 : q0 ≠ q2 := fun h => by have := himg h; simp [σ0, σ2] at this
  have h12 : q1 ≠ q2 := fun h => by have := himg h; simp [σ1, σ2] at this
  have hmk : ∀ ρ τ : Equiv.Perm (Fin 1 ⊕ Fin 2), ρ (Sum.inl 0) = τ (Sum.inl 0) →
      (Quotient.mk'' ρ : Equiv.Perm.ModSumCongr (Fin 1) (Fin 2)) = Quotient.mk'' τ := by
    intro ρ τ he
    have hmap : ∀ j : Fin 2, ∃ k : Fin 2, ρ⁻¹ (τ (Sum.inr j)) = Sum.inr k := by
      intro j
      rcases hk : ρ⁻¹ (τ (Sum.inr j)) with k | k
      · fin_cases k
        have : τ (Sum.inr j) = τ (Sum.inl 0) := by
          rw [← he]; exact ((Equiv.eq_symm_apply ρ).mp hk.symm).symm
        exact absurd (τ.injective this) (by simp)
      · exact ⟨k, rfl⟩
    let g : Fin 2 → Fin 2 := fun j => Classical.choose (hmap j)
    have hg : ∀ j, ρ⁻¹ (τ (Sum.inr j)) = Sum.inr (g j) := fun j => Classical.choose_spec (hmap j)
    have hginj : Function.Injective g := fun j₁ j₂ hgj => by
      have : Sum.inr (g j₁) = (Sum.inr (g j₂) : Fin 1 ⊕ Fin 2) := congrArg Sum.inr hgj
      rw [← hg j₁, ← hg j₂] at this
      exact Sum.inr_injective (τ.injective (ρ⁻¹.injective this))
    let sr : Equiv.Perm (Fin 2) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ⟨⟨1, sr⟩, ?_⟩)
    ext x
    rcases x with i | j
    · fin_cases i
      apply ρ.injective
      simp [he]
    · simpa [sr, Equiv.Perm.sumCongr_apply] using (hg j).symm
  have huniv : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 1) (Fin 2))) = {q0, q1, q2} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine Quotient.inductionOn' q fun ρ => ?_
    rcases hx : ρ (Sum.inl 0) with i | j
    · fin_cases i; exact Or.inl (hmk ρ σ0 (by simp [σ0, hx]))
    · fin_cases j
      · exact Or.inr (Or.inl (hmk ρ σ1 (by simp [σ1, hx])))
      · exact Or.inr (Or.inr (hmk ρ σ2 (by simp [σ2, hx])))
  have hs1 : Equiv.Perm.sign σ1 = -1 := Equiv.Perm.sign_swap (by simp)
  have hs2 : Equiv.Perm.sign σ2 = -1 := Equiv.Perm.sign_swap (by simp)
  classical
  have hni0 : q0 ∉ ({q1, q2} : Finset _) := by simp [h01, h02]
  let w : Fin 1 ⊕ Fin 2 → V := (v ∘ finCongr (show 1 + 2 = 3 from rfl)) ∘ finSumFinEquiv
  change (TensorProduct.lid ℝ ℝ) ((α.domCoprod η) w) = _
  rw [AlternatingMap.domCoprod_apply, huniv, Finset.sum_insert hni0, Finset.sum_pair h12]
  have hneg : ∀ (σ : Equiv.Perm (Fin 1 ⊕ Fin 2)) (hs : Equiv.Perm.sign σ = -1),
      (TensorProduct.lid ℝ ℝ) (AlternatingMap.domCoprod.summand α η (Quotient.mk'' σ) w) =
        -(α ![w (σ (Sum.inl 0))] * η ![w (σ (Sum.inr 0)), w (σ (Sum.inr 1))]) := by
    intro σ hs
    rw [AlternatingMap.domCoprod.summand_mk'', hs, Units.smul_def]
    change (TensorProduct.lid ℝ ℝ)
      (((-1 : ℤ) • MultilinearMap.domDomCongr σ (α.toMultilinearMap.domCoprod η.toMultilinearMap))
        w) = _
    rw [neg_one_zsmul]
    change (TensorProduct.lid ℝ ℝ)
      (-(MultilinearMap.domDomCongr σ (α.toMultilinearMap.domCoprod η.toMultilinearMap) w)) = _
    rw [map_neg, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      TensorProduct.lid_tmul, smul_eq_mul]
    have a0 : (fun i : Fin 1 => w (σ (Sum.inl i))) = ![w (σ (Sum.inl 0))] := by
      funext i; fin_cases i; rfl
    have a1 : (fun i : Fin 2 => w (σ (Sum.inr i))) = ![w (σ (Sum.inr 0)), w (σ (Sum.inr 1))] := by
      funext i; fin_cases i <;> rfl
    exact congrArg Neg.neg (congrArg₂ (· * ·) (congrArg α a0) (congrArg η a1))
  have hpos0 : (TensorProduct.lid ℝ ℝ) (AlternatingMap.domCoprod.summand α η q0 w) =
      α ![v 0] * η ![v 1, v 2] := by
    dsimp only [q0, σ0]
    rw [AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      TensorProduct.lid_tmul, smul_eq_mul]
    have a0 : (fun i : Fin 1 => w ((1 : Equiv.Perm (Fin 1 ⊕ Fin 2)) (Sum.inl i))) = ![v 0] := by
      funext i; fin_cases i; rfl
    have a1 : (fun i : Fin 2 => w ((1 : Equiv.Perm (Fin 1 ⊕ Fin 2)) (Sum.inr i))) =
        ![v 1, v 2] := by
      funext i; fin_cases i <;> rfl
    exact congrArg₂ (· * ·) (congrArg α a0) (congrArg η a1)
  change (TensorProduct.lid ℝ ℝ)
    (AlternatingMap.domCoprod.summand α η q0 w +
      (AlternatingMap.domCoprod.summand α η q1 w +
        AlternatingMap.domCoprod.summand α η q2 w)) = _
  rw [map_add, map_add, hpos0, hneg σ1 hs1, hneg σ2 hs2]
  have hswap : η ![v 1, v 0] = -η ![v 0, v 1] := by
    have := η.map_swap ![v 0, v 1] (show (0 : Fin 2) ≠ 1 by simp)
    simpa [Function.update, Equiv.swap_apply_def] using this
  have p1a : ![w (σ1 (Sum.inl 0))] = ![v 1] := by funext i; fin_cases i; rfl
  have p1b : ![w (σ1 (Sum.inr 0)), w (σ1 (Sum.inr 1))] = ![v 0, v 2] := by
    funext i; fin_cases i <;> rfl
  have p2a : ![w (σ2 (Sum.inl 0))] = ![v 2] := by funext i; fin_cases i; rfl
  have p2b : ![w (σ2 (Sum.inr 0)), w (σ2 (Sum.inr 1))] = ![v 1, v 0] := by
    funext i; fin_cases i <;> rfl
  rw [p1a, p1b, p2a, p2b, hswap]
  ring

/-! ### Section 3: Explicit metric `g`, orientation `μ`, and harmonic 1-form `ω` on `T³` -/

private noncomputable def sinCircle : S1 → ℝ :=
  Real.sin_periodic.lift

private theorem sinCircle_coe (t : ℝ) : sinCircle (t : S1) = Real.sin t := rfl

private theorem sinCircle_proj (u : Euc 3) : sinCircle (proj u 2) = Real.sin (u 2) := rfl

private noncomputable def covCoord (i : Fin 3) : Euc 3 [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ (Euc 3) ℝ (0 : Fin 1) (EuclideanSpace.proj i).toLinearMap

private theorem covCoord_apply (i : Fin 3) (v : Fin 1 → Euc 3) : covCoord i v = v 0 i := rfl

private noncomputable def cov2 (s : ℝ) : Euc 3 [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  covCoord 1 - s • covCoord 0

private theorem cov2_apply (s : ℝ) (v : Fin 1 → Euc 3) : cov2 s v = v 0 1 - s * v 0 0 := rfl

private noncomputable def detForm : Euc 3 [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toFun v := Matrix.det (Matrix.of fun i j : Fin 3 => v j i)
  map_update_add' v k x y := by
    have hcol : ∀ u : Euc 3,
        (Matrix.of fun i j : Fin 3 => Function.update v k u j i) =
          @Matrix.updateCol (Fin 3) (Fin 3) ℝ (instDecidableEqFin 3)
            (Matrix.of fun i j : Fin 3 => v j i) k (fun i => u i) := fun u => by
      ext i j
      by_cases h : j = k
      · subst h; simp [Matrix.updateCol]
      · simp [Matrix.updateCol, h]
    dsimp only
    rw [hcol (x + y), hcol x, hcol y]
    exact @Matrix.det_updateCol_add (Fin 3) (instDecidableEqFin 3) _ ℝ _
      (Matrix.of fun i j : Fin 3 => v j i) k (fun i => x i) (fun i => y i)
  map_update_smul' v k c x := by
    have hcol : ∀ u : Euc 3,
        (Matrix.of fun i j : Fin 3 => Function.update v k u j i) =
          @Matrix.updateCol (Fin 3) (Fin 3) ℝ (instDecidableEqFin 3)
            (Matrix.of fun i j : Fin 3 => v j i) k (fun i => u i) := fun u => by
      ext i j
      by_cases h : j = k
      · subst h; simp [Matrix.updateCol]
      · simp [Matrix.updateCol, h]
    dsimp only
    rw [hcol (c • x), hcol x]
    exact @Matrix.det_updateCol_smul (Fin 3) (instDecidableEqFin 3) _ ℝ _
      (Matrix.of fun i j : Fin 3 => v j i) k c (fun i => x i)
  map_eq_zero_of_eq' v j₁ j₂ hv hne :=
    Matrix.det_zero_of_column_eq hne (fun i => congrArg (fun w : Euc 3 => w i) hv)

private noncomputable def frameBil (s : ℝ) : Euc 3 →ₗ[ℝ] Euc 3 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v => u 0 * v 0 + (u 1 - s * u 0) * (v 1 - s * v 0) + u 2 * v 2)
    (fun _ _ _ => by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ => by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

private noncomputable def torusMetric :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    RiemannianMetric 3 Torus3 :=
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  { toFun := fun x => frameBil (sinCircle (x 2))
    symm := fun x u v => by
      let s := sinCircle (x 2)
      let u' : Euc 3 := u
      let v' : Euc 3 := v
      change u' 0 * v' 0 + (u' 1 - s * u' 0) * (v' 1 - s * v' 0) + u' 2 * v' 2 =
        v' 0 * u' 0 + (v' 1 - s * v' 0) * (u' 1 - s * u' 0) + v' 2 * u' 2
      ring
    pos := fun x u hu => by
      set s := sinCircle (x 2)
      let u' : Euc 3 := u
      change 0 < u' 0 * u' 0 + (u' 1 - s * u' 0) * (u' 1 - s * u' 0) + u' 2 * u' 2
      have hnn : 0 ≤ u' 0 * u' 0 + (u' 1 - s * u' 0) * (u' 1 - s * u' 0) + u' 2 * u' 2 :=
        add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      refine lt_of_le_of_ne hnn fun heq => hu ?_
      have h0 : u' 0 = 0 := by
        nlinarith [mul_self_nonneg (u' 0), mul_self_nonneg (u' 1 - s * u' 0),
          mul_self_nonneg (u' 2)]
      have h1 : u' 1 - s * u' 0 = 0 := by
        nlinarith [mul_self_nonneg (u' 0), mul_self_nonneg (u' 1 - s * u' 0),
          mul_self_nonneg (u' 2)]
      have h2 : u' 2 = 0 := by
        nlinarith [mul_self_nonneg (u' 0), mul_self_nonneg (u' 1 - s * u' 0),
          mul_self_nonneg (u' 2)]
      have h1' : u' 1 = 0 := by rw [h0, mul_zero, sub_zero] at h1; exact h1
      exact PiLp.ext fun i => by fin_cases i; exacts [h0, h1', h2]
    smooth_chart := by
      rintro _ ⟨a, rfl⟩ v w
      have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun u : Euc 3 => Real.sin (u 2)) :=
        Real.contDiff_sin.comp ((EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff)
      have hfun : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun u : Euc 3 => v 0 * w 0 +
            (v 1 - Real.sin (u 2) * v 0) * (w 1 - Real.sin (u 2) * w 0) + v 2 * w 2)
          (torusChart a).target :=
        (contDiffOn_const.add
          ((contDiffOn_const.sub (hsin.contDiffOn.mul contDiffOn_const)).mul
            (contDiffOn_const.sub (hsin.contDiffOn.mul contDiffOn_const)))).add contDiffOn_const
      refine hfun.congr fun u hu => ?_
      rw [mfderiv_torusChart_symm a u hu]
      rfl }

private noncomputable def torusOrient :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    SmoothOrientation 3 Torus3 :=
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  { volForm :=
      { toFun := fun _ => detForm
        smooth_chart := by
          rintro _ ⟨a, rfl⟩ v
          exact (contDiffOn_const (c := detForm v)).congr fun u hu =>
            chartPullback_torus_apply a u hu (fun _ : Torus3 => detForm) v }
    nonvanishing := fun _ h0 => by
      have := AlternatingMap.congr_fun h0 eBasis
      have hdet : detForm eBasis = 1 := by
        change Matrix.det (fun i j : Fin 3 => eBasis j i) = 1
        have hid : (fun i j : Fin 3 => eBasis j i) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext i j; simp [eBasis, Matrix.one_apply]
        rw [hid, Matrix.det_one]
      change detForm eBasis = 0 at this
      rw [hdet] at this
      exact one_ne_zero this }

private noncomputable def torusOmega :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    DiffForm 3 Torus3 1 :=
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  { toFun := fun _ => covCoord 0
    smooth_chart := by
      rintro _ ⟨a, rfl⟩ v
      exact (contDiffOn_const (c := covCoord 0 v)).congr fun u hu =>
        chartPullback_torus_apply a u hu (fun _ : Torus3 => covCoord 0) v }

private noncomputable def starOmegaAt (s : ℝ) : Euc 3 [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  wedgeCovectors ![cov2 s, covCoord 2]

private theorem starOmegaAt_apply (s : ℝ) (v : Fin 2 → Euc 3) :
    starOmegaAt s v = (v 0 1 - s * v 0 0) * v 1 2 - (v 1 1 - s * v 1 0) * v 0 2 := by
  rw [starOmegaAt, wedgeCovectors_two_apply]
  rfl

private noncomputable def torusStarOmega :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    DiffForm 3 Torus3 2 :=
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  { toFun := fun x => starOmegaAt (sinCircle (x 2))
    smooth_chart := by
      rintro _ ⟨a, rfl⟩ v
      have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun u : Euc 3 => Real.sin (u 2)) :=
        Real.contDiff_sin.comp ((EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff)
      have hfun : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun u : Euc 3 =>
            (v 0 1 - Real.sin (u 2) * v 0 0) * v 1 2 -
              (v 1 1 - Real.sin (u 2) * v 1 0) * v 0 2)
          (torusChart a).target :=
        ((contDiffOn_const.sub (hsin.contDiffOn.mul contDiffOn_const)).mul contDiffOn_const).sub
          ((contDiffOn_const.sub (hsin.contDiffOn.mul contDiffOn_const)).mul contDiffOn_const)
      refine hfun.congr fun u hu => ?_
      have h1 := chartPullback_torus_apply a u hu
        (fun x : Torus3 => starOmegaAt (sinCircle (x 2))) v
      exact h1.trans ((starOmegaAt_apply (sinCircle (proj u 2)) v).trans
        (by rw [sinCircle_proj])) }

private noncomputable def coframeVec (s : ℝ) : Fin 3 → Euc 3
  | 0 => vec3 1 s 0
  | 1 => vec3 0 1 0
  | 2 => vec3 0 0 1

private theorem detForm_coframe (s : ℝ) : detForm (coframeVec s) = 1 := by
  change (Matrix.of fun i j : Fin 3 => coframeVec s j i).det = 1
  rw [Matrix.det_fin_three]
  simp [coframeVec, vec3]

private noncomputable def coframeBasis (s : ℝ) : Module.Basis (Fin 3) ℝ (Euc 3) :=
  Module.Basis.mk
    (v := coframeVec s)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : c 0 = 0 := by
        simpa [Fin.sum_univ_three, coframeVec, vec3] using congrArg (fun w : Euc 3 => w 0) hc
      have h1 : c 1 = 0 := by
        simpa [Fin.sum_univ_three, coframeVec, vec3, h0] using congrArg (fun w : Euc 3 => w 1) hc
      have h2 : c 2 = 0 := by
        simpa [Fin.sum_univ_three, coframeVec, vec3] using congrArg (fun w : Euc 3 => w 2) hc
      fin_cases i <;> assumption)
    (by
      rintro u -
      refine Submodule.mem_span.mpr fun p hp => ?_
      have heq : u = u 0 • coframeVec s 0 + (u 1 - s * u 0) • coframeVec s 1 +
          u 2 • coframeVec s 2 := by
        ext i; fin_cases i
        · simp [coframeVec, vec3]
        · simp [coframeVec, vec3]; ring
        · simp [coframeVec, vec3]
      rw [heq]
      exact p.add_mem
        (p.add_mem (p.smul_mem _ (hp ⟨0, rfl⟩)) (p.smul_mem _ (hp ⟨1, rfl⟩)))
        (p.smul_mem _ (hp ⟨2, rfl⟩)))

private theorem riemannianVol_eq_detForm (x : Torus3) (vol : Euc 3 [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (hvol :
      let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
      IsRiemannianVolAt torusMetric torusOrient x vol) :
    vol = detForm := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  set s := sinCircle (x 2)
  have hb_eq : (coframeBasis s : Fin 3 → Euc 3) = coframeVec s := by
    ext i j; simp [coframeBasis]
  have hpos : 0 < detForm (coframeBasis s) := by
    rw [hb_eq, detForm_coframe]; exact zero_lt_one
  have horth : ∀ i j : Fin 3,
      frameBil s (coframeBasis s i) (coframeBasis s j) = if i = j then 1 else 0 := by
    intro i j
    simp only [coframeBasis, Module.Basis.coe_mk, frameBil, LinearMap.mk₂_apply]
    fin_cases i <;> fin_cases j <;> simp [coframeVec, vec3]
  have h1 : vol (coframeBasis s) = 1 := hvol (coframeBasis s) hpos horth
  have h2 : detForm (coframeBasis s) = 1 := by rw [hb_eq, detForm_coframe]
  rw [vol.eq_smul_basis_det (coframeBasis s), detForm.eq_smul_basis_det (coframeBasis s), h1, h2]

private theorem torus_isHodgeStar :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    IsHodgeStar1 torusMetric torusOrient torusOmega torusStarOmega rfl := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  dsimp only
  intro x α w vol hw hvol
  set s := sinCircle (x 2)
  have hveq : vol = detForm := riemannianVol_eq_detForm x vol hvol
  have hw0 : ∀ v : Euc 3, frameBil s (coframeVec s 0) v = v 0 := fun v => by
    simp [frameBil, coframeVec, vec3]
  let w' : Euc 3 := w
  have hweq : w' = coframeVec s 0 := by
    by_contra hne
    let d : Euc 3 := w' - coframeVec s 0
    have hsub : d ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < frameBil s d d := torusMetric.pos x d hsub
    have hzero : frameBil s d d = 0 := by
      have h1 : frameBil s (w' - coframeVec s 0) d =
          frameBil s w' d - frameBil s (coframeVec s 0) d :=
        LinearMap.congr_fun ((frameBil s).map_sub w' (coframeVec s 0)) d
      have hwd : frameBil s w' d = d 0 := hw d
      exact h1.trans (by rw [hwd, hw0 d, sub_self])
    exact hpos.ne' hzero
  change (wedgeAlt (α : Euc 3 [⋀^Fin 1]→ₗ[ℝ] ℝ) (starOmegaAt s)).domDomCongr
      (finCongr (show 1 + 2 = 3 from rfl)) =
    (α : Euc 3 [⋀^Fin 1]→ₗ[ℝ] ℝ) ![w'] • vol
  rw [hveq, hweq]
  let α' : Euc 3 [⋀^Fin 1]→ₗ[ℝ] ℝ := α
  set lhs : Euc 3 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
    (wedgeAlt α' (starOmegaAt s)).domDomCongr (finCongr (show 1 + 2 = 3 from rfl))
  set rhs : Euc 3 [⋀^Fin 3]→ₗ[ℝ] ℝ := α' ![coframeVec s 0] • detForm
  have hbasis : lhs (coframeBasis s) = rhs (coframeBasis s) := by
    have hl : lhs (coframeBasis s) = lhs (coframeVec s) :=
      congrArg lhs (funext fun i => by ext j; simp [coframeBasis])
    have hr : rhs (coframeBasis s) = rhs (coframeVec s) :=
      congrArg rhs (funext fun i => by ext j; simp [coframeBasis])
    rw [hl, hr]
    simp only [lhs, rhs, AlternatingMap.smul_apply, smul_eq_mul, detForm_coframe, mul_one]
    rw [wedgeAlt_one_two_apply, starOmegaAt_apply, starOmegaAt_apply, starOmegaAt_apply]
    simp [coframeVec, vec3]
  change lhs = rhs
  rw [lhs.eq_smul_basis_det (coframeBasis s), rhs.eq_smul_basis_det (coframeBasis s), hbasis]

private theorem torus_isHarmonic :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    IsHarmonicOneForm torusOmega torusStarOmega := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  constructor
  · rintro _ ⟨a, rfl⟩ u hu v
    rw [chartPullback_torus_apply a u hu (zeroForm 3 Torus3 2).toFun v]
    change (0 : ℝ) = _; symm
    refine Finset.sum_eq_zero fun r _ => ?_
    have hev : (fun y => chartPullbackForm (torusChart a) torusOmega.toFun y (r.removeNth v))
        =ᶠ[𝓝 u] fun _ => (r.removeNth v) 0 0 := by
      filter_upwards [(isOpen_cube a).mem_nhds hu] with y hy
      exact chartPullback_torus_apply a y hy torusOmega.toFun (r.removeNth v)
    have hfd : HasFDerivAt
        (fun y => chartPullbackForm (torusChart a) torusOmega.toFun y (r.removeNth v))
        (0 : Euc 3 →L[ℝ] ℝ) u :=
      (hasFDerivAt_const ((r.removeNth v) 0 0) u).congr_of_eventuallyEq hev
    rw [hfd.fderiv, zero_apply, mul_zero]
  · rintro _ ⟨a, rfl⟩ u hu v
    rw [chartPullback_torus_apply a u hu (zeroForm 3 Torus3 3).toFun v]
    change (0 : ℝ) = _
    have hterm : ∀ r : Fin 3,
        fderiv ℝ (fun y => chartPullbackForm (torusChart a) torusStarOmega.toFun y (r.removeNth v))
          u (v r) =
        Real.cos (u 2) * v r 2 *
          ((r.removeNth v) 1 0 * (r.removeNth v) 0 2 -
            (r.removeNth v) 0 0 * (r.removeNth v) 1 2) := by
      intro r
      set w := r.removeNth v
      let g : Euc 3 → ℝ := fun y =>
        (w 0 1 - Real.sin (y 2) * w 0 0) * w 1 2 - (w 1 1 - Real.sin (y 2) * w 1 0) * w 0 2
      have hev : (fun y => chartPullbackForm (torusChart a) torusStarOmega.toFun y w)
          =ᶠ[𝓝 u] g := by
        filter_upwards [(isOpen_cube a).mem_nhds hu] with y hy
        rw [chartPullback_torus_apply a y hy torusStarOmega.toFun w]
        exact starOmegaAt_apply (Real.sin (y 2)) w
      let p2 : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
      have hsin : HasFDerivAt (fun y : Euc 3 => Real.sin (y 2))
          (Real.cos (u 2) • p2) u :=
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) u (Real.hasDerivAt_sin (u 2)) p2.hasFDerivAt
      have hg :=
        (((hasFDerivAt_const (w 0 1) u).sub (hsin.mul_const (w 0 0))).mul_const (w 1 2)).sub
          (((hasFDerivAt_const (w 1 1) u).sub (hsin.mul_const (w 1 0))).mul_const (w 0 2))
      have hfg := hg.congr_of_eventuallyEq hev
      rw [hfg.fderiv]
      change w 1 2 * (0 - w 0 0 * (Real.cos (u 2) * v r 2)) -
        w 0 2 * (0 - w 1 0 * (Real.cos (u 2) * v r 2)) = _
      ring
    rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.removeNth]
    change 0 = (-1 : ℝ) ^ 0 * (Real.cos (u 2) * v 0 2 * (v 2 0 * v 1 2 - v 1 0 * v 2 2)) +
      (-1 : ℝ) ^ 1 * (Real.cos (u 2) * v 1 2 * (v 2 0 * v 0 2 - v 0 0 * v 2 2)) +
      (-1 : ℝ) ^ 2 * (Real.cos (u 2) * v 2 2 * (v 1 0 * v 0 2 - v 0 0 * v 1 2))
    ring

/-! ### Section 4: Period calculus on `T²` and non-decomposability of `⋆ω` on `T³` -/

private theorem hasDerivAt_fst {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f z.1 z.2)) (u v : ℝ) :
    HasDerivAt (fun x => f x v)
      (fderiv ℝ (fun z : ℝ × ℝ => f z.1 z.2) (u, v) (1, 0)) u :=
  HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => f z.1 z.2) (f := fun x : ℝ => (x, v)) u
    (hf.differentiable (by simp) (u, v)).hasFDerivAt
    ((hasDerivAt_id' u).prodMk (hasDerivAt_const u v))

private theorem hasDerivAt_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f z.1 z.2)) (u v : ℝ) :
    HasDerivAt (fun y => f u y)
      (fderiv ℝ (fun z : ℝ × ℝ => f z.1 z.2) (u, v) (0, 1)) v :=
  HasFDerivAt.comp_hasDerivAt (l := fun z : ℝ × ℝ => f z.1 z.2) (f := fun y : ℝ => (u, y)) v
    (hf.differentiable (by simp) (u, v)).hasFDerivAt
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id' v))

private theorem deriv_param_integral (g dg : ℝ → ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2))
    (hdg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dg p.1 p.2))
    (hpd : ∀ u v : ℝ, HasDerivAt (fun x => g x v) (dg u v) u)
    (b u₀ : ℝ) :
    HasDerivAt (fun u => ∫ v in (0 : ℝ)..b, g u v) (∫ v in (0 : ℝ)..b, dg u₀ v) u₀ := by
  have hK : IsCompact (Metric.closedBall u₀ 1 ×ˢ uIcc (0 : ℝ) b) :=
    (isCompact_closedBall u₀ 1).prod isCompact_uIcc
  rcases hK.exists_bound_of_continuousOn hdg.continuous.continuousOn with ⟨C, hC⟩
  let B : ℝ := max C 0
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (𝕜 := ℝ) (E := ℝ) (μ := volume) (s := Metric.closedBall u₀ 1) (bound := fun _ => B)
    (Metric.closedBall_mem_nhds u₀ zero_lt_one) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun u =>
      (hg.continuous.comp (Continuous.prodMk_right u)).aestronglyMeasurable
  · exact (hg.continuous.comp (Continuous.prodMk_right u₀)).intervalIntegrable 0 b
  · exact (hdg.continuous.comp (Continuous.prodMk_right u₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun v hv => ?_
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy => ?_
    have hbd : ∀ z ∈ Metric.closedBall u₀ 1, ‖dg z v‖ ≤ B := fun z hz =>
      (hC (z, v) ⟨hz, hv.1.le, hv.2⟩).trans (le_max_left C 0)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => g z v) (f' := fun z => dg z v) (s := Metric.closedBall u₀ 1) (C := B)
      (fun z _ => (hpd z v).hasDerivWithinAt) hbd (convex_closedBall u₀ 1) hy hx
    have hBcoe : ((Real.nnabs B : NNReal) : ℝ) = B := by
      rw [Real.coe_nnabs, abs_of_nonneg (le_max_right C 0)]
    rwa [hBcoe]
  · exact Eventually.of_forall fun v _ => hpd u₀ v

private theorem isClosed2_period_shift {p q : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => p x.1 x.2))
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => q x.1 x.2))
    (hper_q : ∀ u, q (u + period) = q u)
    (hclosed : ∀ u v, deriv (fun x => q x v) u = deriv (fun y => p u y) v)
    (v : ℝ) :
    (∫ u in (0 : ℝ)..period, p u v) = ∫ u in (0 : ℝ)..period, p u 0 := by
  let dp : ℝ → ℝ → ℝ := fun u y => deriv (fun z => p u z) y
  have hdp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => dp x.1 x.2) := by
    have : (fun x : ℝ × ℝ => dp x.1 x.2) =
        fun x : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => p z.1 z.2) x (0, 1) := by
      ext ⟨u, y⟩
      have hd : HasDerivAt (fun z => p u z)
          (fderiv ℝ (fun z : ℝ × ℝ => p z.1 z.2) (u, y) (0, 1)) y := by
        exact (hp.differentiable (by simp) (u, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y u).prodMk (hasDerivAt_id' y))
      exact hd.deriv
    rw [this]
    exact (hp.fderiv_right (m := (⊤ : ℕ∞)) (le_of_eq (by norm_cast))).clm_apply contDiff_const
  have hF : ∀ y : ℝ, HasDerivAt (fun z => ∫ u in (0 : ℝ)..period, p u z) 0 y := by
    intro y
    have hsw : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => (x.2, x.1)) :=
      contDiff_snd.prodMk contDiff_fst
    have hpd : ∀ z u : ℝ, HasDerivAt (fun w => p u w) (dp u z) z := fun z u => by
      have hh : HasDerivAt (fun w => p u w)
          (fderiv ℝ (fun x : ℝ × ℝ => p x.1 x.2) (u, z) (0, 1)) z :=
        (hp.differentiable (by simp) (u, z)).hasFDerivAt.comp_hasDerivAt z
          ((hasDerivAt_const z u).prodMk (hasDerivAt_id' z))
      rw [show dp u z = fderiv ℝ (fun x : ℝ × ℝ => p x.1 x.2) (u, z) (0, 1) from hh.deriv]
      exact hh
    have hd := deriv_param_integral (fun z u => p u z) (fun z u => dp u z)
      (hp.comp hsw) (hdp_cd.comp hsw) hpd period y
    have hint : (∫ u in (0 : ℝ)..period, dp u y) = 0 := by
      have hcongr : ∀ u, dp u y = deriv (fun x => q x y) u := fun u => (hclosed u y).symm
      simp_rw [hcongr]
      have hqd : ∀ u ∈ uIcc (0 : ℝ) period,
          HasDerivAt (fun x => q x y) (deriv (fun x => q x y) u) u := fun u _ =>
        (hasDerivAt_fst hq u y).differentiableAt.hasDerivAt
      have hdi : IntervalIntegrable (fun u => deriv (fun x => q x y) u) volume 0 period := by
        simp_rw [← hcongr]
        exact (hdp_cd.continuous.comp (Continuous.prodMk_left y)).intervalIntegrable 0 period
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hqd hdi]
      have := congrFun (hper_q 0) y
      simp only [zero_add] at this
      exact sub_eq_zero.mpr this
    rwa [hint] at hd
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => ∫ u in (0 : ℝ)..period, p u z)
    (fun y _ => hF y) intervalIntegrable_const (a := 0) (b := v)
  simp only [intervalIntegral.integral_zero] at this
  linarith

private theorem closed2_potential {p q : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => p x.1 x.2))
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => q x.1 x.2))
    (hper_p1 : ∀ u v, p (u + period) v = p u v)
    (hper_p2 : ∀ u v, p u (v + period) = p u v)
    (hper_q1 : ∀ u v, q (u + period) v = q u v)
    (hper_q2 : ∀ u v, q u (v + period) = q u v)
    (hclosed : ∀ u v, deriv (fun x => q x v) u = deriv (fun y => p u y) v) :
    let P := (∫ u in (0 : ℝ)..period, p u 0) / period
    let Q := (∫ v in (0 : ℝ)..period, q 0 v) / period
    ∃ φ : ℝ → ℝ → ℝ,
      Continuous (fun x : ℝ × ℝ => φ x.1 x.2) ∧
      (∀ u v, φ (u + period) v = φ u v) ∧
      (∀ u v, φ u (v + period) = φ u v) ∧
      (∀ u v, HasDerivAt (fun x => φ x v) (p u v - P) u) ∧
      (∀ u v, HasDerivAt (fun y => φ u y) (q u v - Q) v) := by
  intro P Q
  let φ : ℝ → ℝ → ℝ := fun u v =>
    (∫ τ in (0 : ℝ)..u, (p τ 0 - P)) + (∫ τ in (0 : ℝ)..v, (q u τ - Q))
  have hdq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => deriv (fun z => q z x.2) x.1) := by
    have : (fun x : ℝ × ℝ => deriv (fun z => q z x.2) x.1) =
        fun x : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => q z.1 z.2) x (1, 0) := by
      ext ⟨u, v⟩
      exact (hasDerivAt_fst hq u v).deriv
    rw [this]
    exact (hq.fderiv_right (m := (⊤ : ℕ∞)) (le_of_eq (by norm_cast))).clm_apply contDiff_const
  have hp_diff : ∀ u y, DifferentiableAt ℝ (fun z => p u z) y := fun u y =>
    (hasDerivAt_snd hp u y).differentiableAt
  have hq_diff : ∀ u y, DifferentiableAt ℝ (fun z => q z y) u := fun u y =>
    (hasDerivAt_fst hq u y).differentiableAt
  have hd1 : ∀ u v, HasDerivAt (fun x => φ x v) (p u v - P) u := by
    intro u v
    have h1 : HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, (p τ 0 - P)) (p u 0 - P) u :=
      intervalIntegral.integral_hasDerivAt_right
        (((hp.continuous.comp (Continuous.prodMk_left 0)).sub continuous_const).intervalIntegrable
          0 u)
        (((hp.continuous.comp (Continuous.prodMk_left 0)).sub
          continuous_const).stronglyMeasurableAtFilter _ _)
        (((hp.continuous.comp (Continuous.prodMk_left 0)).sub continuous_const).continuousAt)
    have h2 : HasDerivAt (fun x => ∫ τ in (0 : ℝ)..v, (q x τ - Q))
        (∫ τ in (0 : ℝ)..v, deriv (fun z => q z τ) u) u :=
      deriv_param_integral (fun x τ => q x τ - Q) (fun x τ => deriv (fun z => q z τ) x)
        (hq.sub contDiff_const) hdq_cd (fun x τ => (hq_diff x τ).hasDerivAt.sub_const Q) v u
    have hint : (∫ τ in (0 : ℝ)..v, deriv (fun z => q z τ) u) = p u v - p u 0 := by
      have hcg : ∀ τ, deriv (fun z => q z τ) u = deriv (fun z => p u z) τ := hclosed u
      have hdi : IntervalIntegrable (fun τ => deriv (fun z => p u z) τ) volume 0 v := by
        simp_rw [← hcg]
        exact (hdq_cd.continuous.comp (Continuous.prodMk_right u)).intervalIntegrable 0 v
      simp_rw [hcg]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ => (hp_diff u τ).hasDerivAt) hdi
    rw [hint] at h2
    have h12 : HasDerivAt (fun x => φ x v) ((p u 0 - P) + (p u v - p u 0)) u := h1.add h2
    rwa [show (p u 0 - P) + (p u v - p u 0) = p u v - P by ring] at h12
  have hd2 : ∀ u v, HasDerivAt (fun y => φ u y) (q u v - Q) v := by
    intro u v
    have h2 : HasDerivAt (fun y => ∫ τ in (0 : ℝ)..y, (q u τ - Q)) (q u v - Q) v :=
      intervalIntegral.integral_hasDerivAt_right
        (((hq.continuous.comp (Continuous.prodMk_right u)).sub continuous_const).intervalIntegrable
          0 v)
        (((hq.continuous.comp (Continuous.prodMk_right u)).sub
          continuous_const).stronglyMeasurableAtFilter _ _)
        (((hq.continuous.comp (Continuous.prodMk_right u)).sub continuous_const).continuousAt)
    have h12 : HasDerivAt (fun y => φ u y) (0 + (q u v - Q)) v :=
      (hasDerivAt_const v (∫ τ in (0 : ℝ)..u, (p τ 0 - P))).add h2
    rwa [zero_add] at h12
  have hper1_int : ∀ (f : ℝ → ℝ), Continuous f → Function.Periodic f period →
      (∫ τ in (0 : ℝ)..period, f τ) = 0 →
      ∀ u, (∫ τ in (0 : ℝ)..(u + period), f τ) = ∫ τ in (0 : ℝ)..u, f τ := by
    intro f hfc hfper h0 u
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable 0 u) (hfc.intervalIntegrable u (u + period))]
    have hdif : ∀ x : ℝ, HasDerivAt
        (fun s => (∫ τ in (0 : ℝ)..(s + period), f τ) - ∫ τ in (0 : ℝ)..s, f τ) 0 x := by
      intro x
      have ha1 : HasDerivAt (fun w => ∫ τ in (0 : ℝ)..w, f τ) (f (x + period)) (x + period) :=
        intervalIntegral.integral_hasDerivAt_right
          (hfc.intervalIntegrable 0 (x + period)) (hfc.stronglyMeasurableAtFilter volume _)
          hfc.continuousAt
      have ha : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..(s + period), f τ) (f (x + period)) x := by
        have ha0 : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..(s + period), f τ)
            (f (x + period) * 1) x :=
          HasDerivAt.comp (h₂ := fun w => ∫ τ in (0 : ℝ)..w, f τ)
            (h := fun s => s + period) x ha1 ((hasDerivAt_id' x).add_const period)
        rwa [mul_one] at ha0
      have hb : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, f τ) (f x) x :=
        intervalIntegral.integral_hasDerivAt_right
          (hfc.intervalIntegrable 0 x) (hfc.stronglyMeasurableAtFilter volume _) hfc.continuousAt
      have hab := ha.sub hb
      rwa [hfper x, sub_self] at hab
    have hcst := is_const_of_deriv_eq_zero (fun x => (hdif x).differentiableAt)
      (fun x => (hdif x).deriv) u 0
    have hsame : (∫ τ in (0 : ℝ)..0, f τ) = 0 := intervalIntegral.integral_same
    rw [zero_add, hsame, sub_zero, h0] at hcst
    have hsh : (∫ τ in u..(u + period), f τ) = 0 := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hfc.intervalIntegrable (μ := volume) 0 u)
        (hfc.intervalIntegrable (μ := volume) u (u + period))
      linarith
    rw [hsh, add_zero]
  have hp0_zero : (∫ τ in (0 : ℝ)..period, (p τ 0 - P)) = 0 := by
    have hpi : IntervalIntegrable (fun τ => p τ 0) volume 0 period :=
      (hp.continuous.comp (Continuous.prodMk_left 0)).intervalIntegrable 0 period
    rw [intervalIntegral.integral_sub hpi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    simp [P, mul_div_cancel₀ _ period_pos.ne']
  have hqu_zero : ∀ u, (∫ τ in (0 : ℝ)..period, (q u τ - Q)) = 0 := by
    intro u
    have hsh := isClosed2_period_shift (p := fun y x => q x y) (q := fun y x => p x y)
      (hq.comp (contDiff_snd.prodMk contDiff_fst)) (hp.comp (contDiff_snd.prodMk contDiff_fst))
      (fun y => funext fun x => hper_p2 x y)
      (fun y x => (hclosed x y).symm) u
    have hqi : IntervalIntegrable (fun τ => q u τ) volume 0 period :=
      (hq.continuous.comp (Continuous.prodMk_right u)).intervalIntegrable 0 period
    rw [intervalIntegral.integral_sub hqi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hsh]
    simp [Q, mul_div_cancel₀ _ period_pos.ne']
  have hcont : Continuous (fun x : ℝ × ℝ => φ x.1 x.2) := by
    have hdiff2 : ContDiff ℝ 1 (fun x : ℝ × ℝ => φ x.1 x.2) := by
      have : ∀ x : ℝ × ℝ, ∃ L : ℝ × ℝ →L[ℝ] ℝ,
          HasFDerivAt (fun z : ℝ × ℝ => φ z.1 z.2) L x ∧
          L = (p x.1 x.2 - P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (q x.1 x.2 - Q) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        rintro ⟨u, v⟩
        refine ⟨_, ?_, rfl⟩
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have hpc : ContinuousAt (fun z : ℝ × ℝ => p z.1 z.2 - P) (u, v) :=
          (hp.continuous.sub continuous_const).continuousAt
        have hqc : ContinuousAt (fun z : ℝ × ℝ => q z.1 z.2 - Q) (u, v) :=
          (hq.continuous.sub continuous_const).continuousAt
        rcases Metric.continuousAt_iff.mp hpc (ε / 2) (half_pos hε) with ⟨δ1, hδ1, hb1⟩
        rcases Metric.continuousAt_iff.mp hqc (ε / 2) (half_pos hε) with ⟨δ2, hδ2, hb2⟩
        refine Metric.eventually_nhds_iff.mpr ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh => ?_⟩
        have hhd : max |h.1| |h.2| = dist h 0 := by
          rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
            sub_zero, sub_zero]
        have hh' : max |h.1| |h.2| < min δ1 δ2 := hhd.trans_lt hh
        have hh1 : |h.1| < δ1 :=
          (le_max_left |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_left _ _))
        have hh1' : |h.1| < δ2 :=
          (le_max_left |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_right _ _))
        have hh2 : |h.2| < δ2 :=
          (le_max_right |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_right _ _))
        have hbd1 : ∀ x ∈ uIcc u (u + h.1), ‖(p x v - P) - (p u v - P)‖ ≤ ε / 2 := by
          intro x hx
          have hxd : dist (x, v) (u, v) < δ1 := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            rcases Set.mem_uIcc.mp hx with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
              (rw [abs_lt] at hh1 ⊢; constructor <;> linarith)
          exact (hb1 hxd).le
        have hbd2 : ∀ y ∈ uIcc v (v + h.2),
            ‖(q (u + h.1) y - Q) - (q u v - Q)‖ ≤ ε / 2 := by
          intro y hy
          have hyd : dist (u + h.1, y) (u, v) < δ2 := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
            refine max_lt hh1' ?_
            rcases Set.mem_uIcc.mp hy with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
              (rw [abs_lt] at hh2 ⊢; constructor <;> linarith)
          exact (hb2 hyd).le
        have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun x => φ x v - (p u v - P) * x)
          (f' := fun x => (p x v - P) - (p u v - P))
          (s := uIcc u (u + h.1)) (C := ε / 2)
          (fun x _ => by
            have hd : HasDerivAt (fun z => φ z v - (p u v - P) * z)
                ((p x v - P) - (p u v - P) * 1) x :=
              (hd1 x v).sub ((hasDerivAt_id' x).const_mul (p u v - P))
            rw [mul_one] at hd; exact hd.hasDerivWithinAt)
          hbd1 (convex_uIcc u (u + h.1)) left_mem_uIcc right_mem_uIcc
        have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun y => φ (u + h.1) y - (q u v - Q) * y)
          (f' := fun y => (q (u + h.1) y - Q) - (q u v - Q))
          (s := uIcc v (v + h.2)) (C := ε / 2)
          (fun y _ => by
            have hd : HasDerivAt (fun z => φ (u + h.1) z - (q u v - Q) * z)
                ((q (u + h.1) y - Q) - (q u v - Q) * 1) y :=
              (hd2 (u + h.1) y).sub ((hasDerivAt_id' y).const_mul (q u v - Q))
            rw [mul_one] at hd; exact hd.hasDerivWithinAt)
          hbd2 (convex_uIcc v (v + h.2)) left_mem_uIcc right_mem_uIcc
        have hdecomp : φ (u + h.1) (v + h.2) - φ u v -
            ((p u v - P) * h.1 + (q u v - Q) * h.2) =
            ((φ (u + h.1) v - (p u v - P) * (u + h.1)) - (φ u v - (p u v - P) * u)) +
            ((φ (u + h.1) (v + h.2) - (q u v - Q) * (v + h.2)) -
              (φ (u + h.1) v - (q u v - Q) * v)) := by ring
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul,
          Prod.norm_def, Real.norm_eq_abs, add_sub_cancel_left] at hm1 hm2 ⊢
        calc |φ (u + h.1) (v + h.2) - φ u v - ((p u v - P) * h.1 + (q u v - Q) * h.2)|
            ≤ |(φ (u + h.1) v - (p u v - P) * (u + h.1)) - (φ u v - (p u v - P) * u)| +
              |(φ (u + h.1) (v + h.2) - (q u v - Q) * (v + h.2)) -
                (φ (u + h.1) v - (q u v - Q) * v)| := by rw [hdecomp]; exact abs_add_le _ _
          _ ≤ ε / 2 * |h.1| + ε / 2 * |h.2| := add_le_add hm1 hm2
          _ ≤ ε / 2 * max |h.1| |h.2| + ε / 2 * max |h.1| |h.2| :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hε).le)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hε).le)
          _ = ε * max |h.1| |h.2| := by ring
      exact contDiff_one_iff_fderiv.mpr
        ⟨fun x => ⟨_, (this x).choose_spec.1⟩, by
          have hfeq : fderiv ℝ (fun z : ℝ × ℝ => φ z.1 z.2) = fun x =>
              (p x.1 x.2 - P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (q x.1 x.2 - Q) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
            funext fun x => (this x).choose_spec.1.fderiv.trans (this x).choose_spec.2
          rw [hfeq]
          exact ((hp.continuous.sub continuous_const).smul continuous_const).add
            ((hq.continuous.sub continuous_const).smul continuous_const)⟩
    exact hdiff2.continuous
  refine ⟨φ, hcont, ?_, ?_, hd1, hd2⟩
  · intro u v
    simp only [φ, hper_q1]
    rw [hper1_int (fun τ => p τ 0 - P)
      ((hp.continuous.comp (Continuous.prodMk_left 0)).sub continuous_const)
      (fun τ => by simp [hper_p1]) hp0_zero u]
  · intro u v
    simp only [φ]
    rw [hper1_int (fun τ => q u τ - Q)
      ((hq.continuous.comp (Continuous.prodMk_right u)).sub continuous_const)
      (fun τ => by simp [hper_q2]) (hqu_zero u) v]

private theorem closed2_wedge_integral {p q r s : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => p x.1 x.2))
    (hq : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => q x.1 x.2))
    (hr : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => r x.1 x.2))
    (hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => s x.1 x.2))
    (hp1 : ∀ u v, p (u + period) v = p u v) (hp2 : ∀ u v, p u (v + period) = p u v)
    (hq1 : ∀ u v, q (u + period) v = q u v) (hq2 : ∀ u v, q u (v + period) = q u v)
    (_hr1 : ∀ u v, r (u + period) v = r u v) (hr2 : ∀ u v, r u (v + period) = r u v)
    (hs1 : ∀ u v, s (u + period) v = s u v)
    (hpq : ∀ u v, deriv (fun x => q x v) u = deriv (fun y => p u y) v)
    (hrs : ∀ u v, deriv (fun x => s x v) u = deriv (fun y => r u y) v) :
    (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, (p u v * s u v - q u v * r u v)) =
      (∫ u in (0 : ℝ)..period, p u 0) * (∫ v in (0 : ℝ)..period, s 0 v) -
        (∫ v in (0 : ℝ)..period, q 0 v) * (∫ u in (0 : ℝ)..period, r u 0) := by
  set P := (∫ u in (0 : ℝ)..period, p u 0) / period
  set Q := (∫ v in (0 : ℝ)..period, q 0 v) / period
  rcases closed2_potential hp hq hp1 hp2 hq1 hq2 hpq with
    ⟨φ, hφc, hφ1, hφ2, hφu, hφv⟩
  have hdr : ∀ u v, HasDerivAt (fun y => r u y) (deriv (fun y => r u y) v) v := fun u v =>
    (hasDerivAt_snd hr u v).differentiableAt.hasDerivAt
  have hds : ∀ u v, HasDerivAt (fun x => s x v) (deriv (fun x => s x v) u) u := fun u v =>
    (hasDerivAt_fst hs u v).differentiableAt.hasDerivAt
  have hds_c : Continuous (fun x : ℝ × ℝ => deriv (fun z => s z x.2) x.1) := by
    have : (fun x : ℝ × ℝ => deriv (fun z => s z x.2) x.1) =
        fun x => fderiv ℝ (fun z : ℝ × ℝ => s z.1 z.2) x (1, 0) :=
      funext fun ⟨u, v⟩ => (hasDerivAt_fst hs u v).deriv
    rw [this]
    exact ((hs.fderiv_right (m := (⊤ : ℕ∞)) (le_of_eq (by norm_cast))).clm_apply
      contDiff_const).continuous
  have hdr_c : Continuous (fun x : ℝ × ℝ => deriv (fun z => r x.1 z) x.2) := by
    have : (fun x : ℝ × ℝ => deriv (fun z => r x.1 z) x.2) =
        fun x => fderiv ℝ (fun z : ℝ × ℝ => r z.1 z.2) x (0, 1) :=
      funext fun ⟨u, v⟩ => (hasDerivAt_snd hr u v).deriv
    rw [this]
    exact ((hr.fderiv_right (m := (⊤ : ℕ∞)) (le_of_eq (by norm_cast))).clm_apply
      contDiff_const).continuous
  let g1 : ℝ → ℝ → ℝ := fun u v => (p u v - P) * s u v + φ u v * deriv (fun x => s x v) u
  let g2 : ℝ → ℝ → ℝ := fun u v => (q u v - Q) * r u v + φ u v * deriv (fun y => r u y) v
  have hg1c : Continuous (fun x : ℝ × ℝ => g1 x.1 x.2) :=
    ((hp.continuous.sub continuous_const).mul hs.continuous).add (hφc.mul hds_c)
  have hg2c : Continuous (fun x : ℝ × ℝ => g2 x.1 x.2) :=
    ((hq.continuous.sub continuous_const).mul hr.continuous).add (hφc.mul hdr_c)
  have hsplit : ∀ u v, p u v * s u v - q u v * r u v =
      (P * s u v - Q * r u v) + (g1 u v - g2 u v) := fun u v => by
    simp only [g1, g2, hrs u v]; ring
  have hswap_int : ∀ (F : ℝ → ℝ → ℝ), Continuous (fun x : ℝ × ℝ => F x.1 x.2) →
      (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, F u v) =
        ∫ v in (0 : ℝ)..period, ∫ u in (0 : ℝ)..period, F u v := fun F hFc =>
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      ((hFc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
  have hparam_ii : ∀ (F : ℝ → ℝ → ℝ), Continuous (fun x : ℝ × ℝ => F x.1 x.2) →
      IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..period, F u v) volume 0 period := fun F hFc =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := F) hFc 0 period).intervalIntegrable 0 period
  have hint_g1 : (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, g1 u v) = 0 := by
    rw [hswap_int g1 hg1c]
    have hz : ∀ v, (∫ u in (0 : ℝ)..period, g1 u v) = 0 := fun v => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => φ u v * s u v)
        (fun u _ => (hφu u v).mul (hds u v))
        ((hg1c.comp (Continuous.prodMk_left v)).intervalIntegrable 0 period)]
      have h1 := hφ1 0 v; have h2 := hs1 0 v
      simp only [zero_add] at h1 h2
      rw [h1, h2, sub_self]
    simp_rw [hz, intervalIntegral.integral_zero]
  have hint_g2 : (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, g2 u v) = 0 := by
    have hz : ∀ u, (∫ v in (0 : ℝ)..period, g2 u v) = 0 := fun u => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v => φ u v * r u v)
        (fun v _ => (hφv u v).mul (hdr u v))
        ((hg2c.comp (Continuous.prodMk_right u)).intervalIntegrable 0 period)]
      have h1 := hφ2 u 0; have h2 := hr2 u 0
      simp only [zero_add] at h1 h2
      rw [h1, h2, sub_self]
    simp_rw [hz, intervalIntegral.integral_zero]
  have h0c : Continuous (fun x : ℝ × ℝ => P * s x.1 x.2 - Q * r x.1 x.2) :=
    (continuous_const.mul hs.continuous).sub (continuous_const.mul hr.continuous)
  have hint_s : (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, s u v) =
      period * ∫ v in (0 : ℝ)..period, s 0 v := by
    have hsh : ∀ u, (∫ v in (0 : ℝ)..period, s u v) = ∫ v in (0 : ℝ)..period, s 0 v := fun u =>
      isClosed2_period_shift (p := fun x y => s y x) (q := fun x y => r y x)
        (hs.comp (contDiff_snd.prodMk contDiff_fst))
        (hr.comp (contDiff_snd.prodMk contDiff_fst))
        (fun x => funext fun y => hr2 y x) (fun x y => (hrs y x).symm) u
    simp_rw [hsh, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hint_r : (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, r u v) =
      period * ∫ u in (0 : ℝ)..period, r u 0 := by
    rw [hswap_int r hr.continuous]
    have hsh : ∀ v, (∫ u in (0 : ℝ)..period, r u v) = ∫ u in (0 : ℝ)..period, r u 0 := fun v =>
      isClosed2_period_shift hr hs (fun u => funext fun y => hs1 u y) hrs v
    simp_rw [hsh, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hsub_int : (∫ u in (0 : ℝ)..period, ∫ v in (0 : ℝ)..period, (g1 u v - g2 u v)) = 0 := by
    have h1 : ∀ u, (∫ v in (0 : ℝ)..period, (g1 u v - g2 u v)) =
        (∫ v in (0 : ℝ)..period, g1 u v) - (∫ v in (0 : ℝ)..period, g2 u v) := fun u =>
      intervalIntegral.integral_sub
        ((hg1c.comp (Continuous.prodMk_right u)).intervalIntegrable 0 period)
        ((hg2c.comp (Continuous.prodMk_right u)).intervalIntegrable 0 period)
    simp_rw [h1]
    rw [intervalIntegral.integral_sub (hparam_ii g1 hg1c) (hparam_ii g2 hg2c),
      hint_g1, hint_g2, sub_self]
  simp_rw [hsplit]
  have hadd : ∀ u,
      (∫ v in (0 : ℝ)..period, ((P * s u v - Q * r u v) + (g1 u v - g2 u v))) =
      (∫ v in (0 : ℝ)..period, (P * s u v - Q * r u v)) +
        (∫ v in (0 : ℝ)..period, (g1 u v - g2 u v)) := fun u =>
    intervalIntegral.integral_add
      ((h0c.comp (Continuous.prodMk_right u)).intervalIntegrable 0 period)
      (((hg1c.sub hg2c).comp (Continuous.prodMk_right u)).intervalIntegrable 0 period)
  simp_rw [hadd]
  rw [intervalIntegral.integral_add (hparam_ii _ h0c)
    (hparam_ii (fun u v => g1 u v - g2 u v) (hg1c.sub hg2c)), hsub_int, add_zero]
  have hlin : ∀ u, (∫ v in (0 : ℝ)..period, (P * s u v - Q * r u v)) =
      P * (∫ v in (0 : ℝ)..period, s u v) - Q * (∫ v in (0 : ℝ)..period, r u v) := fun u => by
    have hsi : IntervalIntegrable (fun v => P * s u v) volume 0 period :=
      ((hs.continuous.comp (Continuous.prodMk_right u)).const_mul P).intervalIntegrable 0 period
    have hri : IntervalIntegrable (fun v => Q * r u v) volume 0 period :=
      ((hr.continuous.comp (Continuous.prodMk_right u)).const_mul Q).intervalIntegrable 0 period
    rw [intervalIntegral.integral_sub hsi hri,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hlin]
  rw [intervalIntegral.integral_sub ((hparam_ii s hs.continuous).const_mul P)
    ((hparam_ii r hr.continuous).const_mul Q),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_s, hint_r]
  simp only [P, Q]
  have hp0 := period_pos.ne'
  field_simp

private theorem closedForm1_coeff {β :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    DiffForm 3 Torus3 1}
    (hβ :
      let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
      IsClosedForm β) :
    let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
    let f : Fin 3 → Euc 3 → ℝ := fun i u => β.toFun (proj u) ![eBasis i]
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
    (∀ i u (k : Fin 3), f i (u + period • eBasis k) = f i u) ∧
    (∀ i j u, fderiv ℝ (f j) u (eBasis i) = fderiv ℝ (f i) u (eBasis j)) := by
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  let f : Fin 3 → Euc 3 → ℝ := fun i u => β.toFun (proj u) ![eBasis i]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    have hsc := β.smooth_chart (torusChart u) ⟨u, rfl⟩ ![eBasis i]
    have hca : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => chartPullbackForm (torusChart u) β.toFun y ![eBasis i]) u :=
      hsc.contDiffAt ((isOpen_cube u).mem_nhds (self_mem_cube u))
    refine hca.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_cube u).mem_nhds (self_mem_cube u)] with y hy
    exact (chartPullback_torus_apply u y hy β.toFun ![eBasis i]).symm
  · intro i u k
    have hp : proj (u + period • eBasis k) = proj u := by
      rw [proj_eq_iff]
      intro m
      by_cases hmk : m = k
      · subst hmk; exact ⟨1, by simp [eBasis]⟩
      · exact ⟨0, by simp [eBasis, hmk]⟩
    dsimp only [f]; rw [hp]
  · intro i j u
    have h0 := hβ (torusChart u) ⟨u, rfl⟩ u (self_mem_cube u) ![eBasis i, eBasis j]
    rw [chartPullback_torus_apply u u (self_mem_cube u) (zeroForm 3 Torus3 2).toFun
      ![eBasis i, eBasis j]] at h0
    have h0' : (0 : ℝ) = ∑ r : Fin 2, (-1 : ℝ) ^ (r : ℕ) *
        fderiv ℝ (fun y => chartPullbackForm (torusChart u) β.toFun y
          (r.removeNth ![eBasis i, eBasis j])) u (![eBasis i, eBasis j] r) := h0
    rw [Fin.sum_univ_two] at h0'
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at h0'
    have heq : ∀ r : Fin 2,
        fderiv ℝ (fun y => chartPullbackForm (torusChart u) β.toFun y
          (r.removeNth ![eBasis i, eBasis j])) u =
        fderiv ℝ (fun y => β.toFun (proj y) (r.removeNth ![eBasis i, eBasis j])) u := by
      intro r
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [(isOpen_cube u).mem_nhds (self_mem_cube u)] with y hy
      exact chartPullback_torus_apply u y hy β.toFun (r.removeNth ![eBasis i, eBasis j])
    rw [heq 0, heq 1] at h0'
    have hr0 : (Fin.removeNth (0 : Fin 2) ![eBasis i, eBasis j]) = ![eBasis j] := by
      ext k m; fin_cases k; rfl
    have hr1 : (Fin.removeNth (1 : Fin 2) ![eBasis i, eBasis j]) = ![eBasis i] := by
      ext k m; fin_cases k; rfl
    rw [hr0, hr1] at h0'
    change 0 = fderiv ℝ (f j) u (eBasis i) + -fderiv ℝ (f i) u (eBasis j) at h0'
    linarith

private theorem hasDerivAt_diag_of_partials {φ pS qS : ℝ → ℝ → ℝ}
    (hpS : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => pS q.1 q.2))
    (hqS : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => qS q.1 q.2))
    (hφx : ∀ u v : ℝ, HasDerivAt (fun x => φ x v) (pS u v - 0) u)
    (hφy : ∀ u v : ℝ, HasDerivAt (fun y => φ u y) (qS u v - period) v)
    (hdiag : ∀ t : ℝ, pS t t + qS t t = 0) (t : ℝ) :
    HasDerivAt (fun s => φ s s) (-period) t := by
  have hfd : HasFDerivAt (fun q : ℝ × ℝ => φ q.1 q.2)
      (pS t t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (qS t t - period) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hpc : ContinuousAt (fun q : ℝ × ℝ => pS q.1 q.2) (t, t) := hpS.continuous.continuousAt
    have hqc : ContinuousAt (fun q : ℝ × ℝ => qS q.1 q.2 - period) (t, t) :=
      (hqS.continuous.sub continuous_const).continuousAt
    rcases Metric.continuousAt_iff.mp hpc (ε / 2) (half_pos hε) with ⟨δ1, hδ1, hb1⟩
    rcases Metric.continuousAt_iff.mp hqc (ε / 2) (half_pos hε) with ⟨δ2, hδ2, hb2⟩
    refine Metric.eventually_nhds_iff.mpr ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh => ?_⟩
    have hhd : max |h.1| |h.2| = dist h 0 := by
      rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
        sub_zero, sub_zero]
    have hh' : max |h.1| |h.2| < min δ1 δ2 := hhd.trans_lt hh
    have hh1 : |h.1| < δ1 := (le_max_left |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_left _ _))
    have hh1' : |h.1| < δ2 := (le_max_left |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_right _ _))
    have hh2 : |h.2| < δ2 := (le_max_right |h.1| |h.2|).trans_lt (hh'.trans_le (min_le_right _ _))
    have hφx' : ∀ x, HasDerivAt (fun z => φ z t) (pS x t) x := fun x => by
      have hx := hφx x t; rwa [sub_zero] at hx
    have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => φ x t - pS t t * x) (f' := fun x => pS x t - pS t t)
      (s := uIcc t (t + h.1)) (C := ε / 2)
      (fun x _ => by
        have hd : HasDerivAt (fun z => φ z t - pS t t * z) (pS x t - pS t t * 1) x :=
          (hφx' x).sub ((hasDerivAt_id' x).const_mul (pS t t))
        rw [mul_one] at hd; exact hd.hasDerivWithinAt)
      (fun x hx => (hb1 (by
        have hd : dist (x, t) (t, t) = |x - t| := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        rw [hd]
        rcases Set.mem_uIcc.mp hx with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
          (rw [abs_lt] at hh1 ⊢; constructor <;> linarith))).le)
      (convex_uIcc t (t + h.1)) left_mem_uIcc right_mem_uIcc
    have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => φ (t + h.1) y - (qS t t - period) * y)
      (f' := fun y => (qS (t + h.1) y - period) - (qS t t - period))
      (s := uIcc t (t + h.2)) (C := ε / 2)
      (fun y _ => by
        have hd : HasDerivAt (fun z => φ (t + h.1) z - (qS t t - period) * z)
            ((qS (t + h.1) y - period) - (qS t t - period) * 1) y :=
          (hφy (t + h.1) y).sub ((hasDerivAt_id' y).const_mul (qS t t - period))
        rw [mul_one] at hd; exact hd.hasDerivWithinAt)
      (fun y hy => (hb2 (by
        have hd : dist (t + h.1, y) (t, t) = max |h.1| |y - t| := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        rw [hd]; refine max_lt hh1' ?_
        rcases Set.mem_uIcc.mp hy with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
          (rw [abs_lt] at hh2 ⊢; constructor <;> linarith))).le)
      (convex_uIcc t (t + h.2)) left_mem_uIcc right_mem_uIcc
    have hdec : φ (t + h.1) (t + h.2) - φ t t - (pS t t * h.1 + (qS t t - period) * h.2) =
        ((φ (t + h.1) t - pS t t * (t + h.1)) - (φ t t - pS t t * t)) +
        ((φ (t + h.1) (t + h.2) - (qS t t - period) * (t + h.2)) -
          (φ (t + h.1) t - (qS t t - period) * t)) := by ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.norm_def, Real.norm_eq_abs, add_sub_cancel_left] at hm1 hm2 ⊢
    calc |φ (t + h.1) (t + h.2) - φ t t - (pS t t * h.1 + (qS t t - period) * h.2)|
        ≤ _ + _ := by rw [hdec]; exact abs_add_le _ _
      _ ≤ ε / 2 * |h.1| + ε / 2 * |h.2| := add_le_add hm1 hm2
      _ ≤ ε / 2 * max |h.1| |h.2| + ε / 2 * max |h.1| |h.2| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (half_pos hε).le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (half_pos hε).le)
      _ = ε * max |h.1| |h.2| := by ring
  have hc : HasDerivAt (fun s => φ s s)
      ((pS t t • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (qS t t - period) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => φ q.1 q.2)
      (f := fun s : ℝ => (s, s)) t hfd ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  have hval : (pS t t • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (qS t t - period) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) = -period := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    linarith [hdiag t]
  rwa [hval] at hc

end Mo497995

open OMA.S_mo_497995 Mo497995 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497995.main) := by
  intro hmain
  let : T2Space Torus3 := torus_t2
  let : SecondCountableTopology Torus3 := torus_secondCountable
  let : CompactSpace Torus3 := torus_compact
  let : Nonempty Torus3 := ⟨proj 0⟩
  let : ChartedSpace (Euc 3) Torus3 := torusChartedSpace
  let : IsManifold (𝓡 3) (⊤ : ℕ∞) Torus3 := torusIsManifold
  rcases hmain 3 (by omega) Torus3 torus_isCohomologyTorus torusMetric torusOrient
    torusOmega torusStarOmega torus_isHodgeStar torus_isHarmonic with ⟨β, hβclosed, hβwedge⟩
  obtain ⟨h0cd, h0per, h0cl⟩ := closedForm1_coeff (hβclosed 0)
  obtain ⟨h1cd, h1per, h1cl⟩ := closedForm1_coeff (hβclosed 1)
  let F : Fin 2 → Fin 3 → ℝ → ℝ → ℝ → ℝ := fun r i x y z =>
    (β r).toFun (proj (vec3 x y z)) ![eBasis i]
  have hF_cd : ∀ r i, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => F r i p.1 p.2.1 p.2.2) := by
    intro r i
    fin_cases r
    · exact (h0cd i).comp contDiff_vec3
    · exact (h1cd i).comp contDiff_vec3
  have hF_per : ∀ r i x y z,
      F r i (x + period) y z = F r i x y z ∧
      F r i x (y + period) z = F r i x y z ∧
      F r i x y (z + period) = F r i x y z := by
    intro r i x y z
    have hv0 : vec3 (x + period) y z = vec3 x y z + period • eBasis 0 := by
      ext k; fin_cases k <;> simp [vec3, eBasis]
    have hv1 : vec3 x (y + period) z = vec3 x y z + period • eBasis 1 := by
      ext k; fin_cases k <;> simp [vec3, eBasis]
    have hv2 : vec3 x y (z + period) = vec3 x y z + period • eBasis 2 := by
      ext k; fin_cases k <;> simp [vec3, eBasis]
    fin_cases r
    · exact ⟨by dsimp only [F]; rw [hv0]; exact h0per i (vec3 x y z) 0,
        by dsimp only [F]; rw [hv1]; exact h0per i (vec3 x y z) 1,
        by dsimp only [F]; rw [hv2]; exact h0per i (vec3 x y z) 2⟩
    · exact ⟨by dsimp only [F]; rw [hv0]; exact h1per i (vec3 x y z) 0,
        by dsimp only [F]; rw [hv1]; exact h1per i (vec3 x y z) 1,
        by dsimp only [F]; rw [hv2]; exact h1per i (vec3 x y z) 2⟩
  have hderiv0 : ∀ r i x y z,
      deriv (fun t => F r i t y z) x =
        fderiv ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) (eBasis 0) := by
    intro r i x y z
    have hdv : HasDerivAt (fun t => vec3 t y z) (eBasis 0) x := by
      have hp : HasDerivAt (fun t : ℝ => (![t, y, z] : Fin 3 → ℝ))
          (fun k : Fin 3 => if k = 0 then (1 : ℝ) else 0) x :=
        hasDerivAt_pi.mpr fun k => by
          fin_cases k
          · exact hasDerivAt_id' x
          · exact hasDerivAt_const x y
          · exact hasDerivAt_const x z
      let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
      have hc := hclm.hasFDerivAt.comp_hasDerivAt x hp
      have he : hclm (fun k : Fin 3 => if k = 0 then (1 : ℝ) else 0) = eBasis 0 := by
        ext k; fin_cases k <;> simp [hclm, eBasis]
      rwa [he] at hc
    have hdf : DifferentiableAt ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) := by
      fin_cases r
      · exact (h0cd i).differentiable (by simp) _
      · exact (h1cd i).differentiable (by simp) _
    exact (hdf.hasFDerivAt.comp_hasDerivAt x hdv).deriv
  have hderiv1 : ∀ r i x y z,
      deriv (fun t => F r i x t z) y =
        fderiv ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) (eBasis 1) := by
    intro r i x y z
    have hdv : HasDerivAt (fun t => vec3 x t z) (eBasis 1) y := by
      have hp : HasDerivAt (fun t : ℝ => (![x, t, z] : Fin 3 → ℝ))
          (fun k : Fin 3 => if k = 1 then (1 : ℝ) else 0) y :=
        hasDerivAt_pi.mpr fun k => by
          fin_cases k
          · exact hasDerivAt_const y x
          · exact hasDerivAt_id' y
          · exact hasDerivAt_const y z
      let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
      have hc := hclm.hasFDerivAt.comp_hasDerivAt y hp
      have he : hclm (fun k : Fin 3 => if k = 1 then (1 : ℝ) else 0) = eBasis 1 := by
        ext k; fin_cases k <;> simp [hclm, eBasis]
      rwa [he] at hc
    have hdf : DifferentiableAt ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) := by
      fin_cases r
      · exact (h0cd i).differentiable (by simp) _
      · exact (h1cd i).differentiable (by simp) _
    exact (hdf.hasFDerivAt.comp_hasDerivAt y hdv).deriv
  have hderiv2 : ∀ r i x y z,
      deriv (fun t => F r i x y t) z =
        fderiv ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) (eBasis 2) := by
    intro r i x y z
    have hdv : HasDerivAt (fun t => vec3 x y t) (eBasis 2) z := by
      have hp : HasDerivAt (fun t : ℝ => (![x, y, t] : Fin 3 → ℝ))
          (fun k : Fin 3 => if k = 2 then (1 : ℝ) else 0) z :=
        hasDerivAt_pi.mpr fun k => by
          fin_cases k
          · exact hasDerivAt_const z x
          · exact hasDerivAt_const z y
          · exact hasDerivAt_id' z
      let hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
      have hc := hclm.hasFDerivAt.comp_hasDerivAt z hp
      have he : hclm (fun k : Fin 3 => if k = 2 then (1 : ℝ) else 0) = eBasis 2 := by
        ext k; fin_cases k <;> simp [hclm, eBasis]
      rwa [he] at hc
    have hdf : DifferentiableAt ℝ (fun u => (β r).toFun (proj u) ![eBasis i]) (vec3 x y z) := by
      fin_cases r
      · exact (h0cd i).differentiable (by simp) _
      · exact (h1cd i).differentiable (by simp) _
    exact (hdf.hasFDerivAt.comp_hasDerivAt z hdv).deriv
  have hcl01 : ∀ r x y z, deriv (fun t => F r 1 t y z) x = deriv (fun t => F r 0 x t z) y := by
    intro r x y z; rw [hderiv0, hderiv1]; fin_cases r; exacts [h0cl 0 1 _, h1cl 0 1 _]
  have hcl12 : ∀ r x y z, deriv (fun t => F r 2 x t z) y = deriv (fun t => F r 1 x y t) z := by
    intro r x y z; rw [hderiv1, hderiv2]; fin_cases r; exacts [h0cl 1 2 _, h1cl 1 2 _]
  have hcl20 : ∀ r x y z, deriv (fun t => F r 0 x y t) z = deriv (fun t => F r 2 t y z) x := by
    intro r x y z; rw [hderiv2, hderiv0]; fin_cases r; exacts [h0cl 2 0 _, h1cl 2 0 _]
  -- Pointwise wedge-product equations from ⋆ω = β 0 ∧ β 1:
  have hpt : ∀ x y z,
      F 0 1 x y z * F 1 2 x y z - F 0 2 x y z * F 1 1 x y z = 1 ∧
      F 0 2 x y z * F 1 0 x y z - F 0 0 x y z * F 1 2 x y z = Real.sin z ∧
      F 0 0 x y z * F 1 1 x y z - F 0 1 x y z * F 1 0 x y z = 0 := by
    intro x y z
    have hw := fun i j : Fin 3 =>
      AlternatingMap.congr_fun (hβwedge (proj (vec3 x y z))) ![eBasis i, eBasis j]
    have hweq : ∀ i j : Fin 3,
        F 0 i x y z * F 1 j x y z - F 0 j x y z * F 1 i x y z =
          starOmegaAt (Real.sin z) ![eBasis i, eBasis j] := fun i j => by
      have hij := (hw i j).symm
      rw [wedgeCovectors_two_apply] at hij
      exact hij
    refine ⟨(hweq 1 2).trans ?_, (hweq 2 0).trans ?_, (hweq 0 1).trans ?_⟩
    · rw [starOmegaAt_apply]; simp [eBasis]
    · rw [starOmegaAt_apply]; simp [eBasis]
    · rw [starOmegaAt_apply]; simp [eBasis]
  -- 1-cycle periods on T³:
  set A0 := ∫ x in (0 : ℝ)..period, F 0 0 x 0 0
  set A1 := ∫ x in (0 : ℝ)..period, F 1 0 x 0 0
  set B0 := ∫ y in (0 : ℝ)..period, F 0 1 0 y 0
  set B1 := ∫ y in (0 : ℝ)..period, F 1 1 0 y 0
  set C0 := ∫ z in (0 : ℝ)..period, F 0 2 0 0 z
  set C1 := ∫ z in (0 : ℝ)..period, F 1 2 0 0 z
  have hcd_yz : ∀ r i,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F r i 0 q.1 q.2) := fun r i =>
    (hF_cd r i).comp (contDiff_const.prodMk contDiff_id)
  have hcd_zx : ∀ r i,
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F r i q.2 0 q.1) := fun r i =>
    (hF_cd r i).comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have hcd_xy : ∀ r i (z₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F r i q.1 q.2 z₀) := fun r i z₀ =>
    (hF_cd r i).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hBC : B0 * C1 - C0 * B1 = period ^ 2 := by
    have h := closed2_wedge_integral (hcd_yz 0 1) (hcd_yz 0 2) (hcd_yz 1 1) (hcd_yz 1 2)
      (fun y z => (hF_per 0 1 0 y z).2.1) (fun y z => (hF_per 0 1 0 y z).2.2)
      (fun y z => (hF_per 0 2 0 y z).2.1)
      (fun y z => (hF_per 0 2 0 y z).2.2) (fun y z => (hF_per 1 1 0 y z).2.1)
      (fun y z => (hF_per 1 1 0 y z).2.2) (fun y z => (hF_per 1 2 0 y z).2.1)
      (fun y z => hcl12 0 0 y z) (fun y z => hcl12 1 0 y z)
    simp_rw [(hpt 0 _ _).1] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith [sq period]
  have hCA : C0 * A1 - A0 * C1 = 0 := by
    have h := closed2_wedge_integral (hcd_zx 0 2) (hcd_zx 0 0) (hcd_zx 1 2) (hcd_zx 1 0)
      (fun z x => (hF_per 0 2 x 0 z).2.2) (fun z x => (hF_per 0 2 x 0 z).1)
      (fun z x => (hF_per 0 0 x 0 z).2.2)
      (fun z x => (hF_per 0 0 x 0 z).1) (fun z x => (hF_per 1 2 x 0 z).2.2)
      (fun z x => (hF_per 1 2 x 0 z).1) (fun z x => (hF_per 1 0 x 0 z).2.2)
      (fun z x => hcl20 0 x 0 z) (fun z x => hcl20 1 x 0 z)
    simp_rw [(hpt _ 0 _).2.1] at h
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm period,
      intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero, Real.cos_two_pi,
      sub_self, zero_mul] at h
    exact h.symm
  have hAB : A0 * B1 - B0 * A1 = 0 := by
    have h := closed2_wedge_integral (hcd_xy 0 0 0) (hcd_xy 0 1 0) (hcd_xy 1 0 0) (hcd_xy 1 1 0)
      (fun x y => (hF_per 0 0 x y 0).1) (fun x y => (hF_per 0 0 x y 0).2.1)
      (fun x y => (hF_per 0 1 x y 0).1)
      (fun x y => (hF_per 0 1 x y 0).2.1) (fun x y => (hF_per 1 0 x y 0).1)
      (fun x y => (hF_per 1 0 x y 0).2.1) (fun x y => (hF_per 1 1 x y 0).1)
      (fun x y => hcl01 0 x y 0) (fun x y => hcl01 1 x y 0)
    simp_rw [(hpt _ _ 0).2.2] at h
    simp only [intervalIntegral.integral_zero] at h
    exact h.symm
  have hT2 : 0 < period ^ 2 := sq_pos_of_pos period_pos
  have hA0 : A0 = 0 := by
    have : A0 * (B0 * C1 - C0 * B1) = B0 * (A0 * C1 - C0 * A1) - C0 * (A0 * B1 - B0 * A1) := by
      ring
    rw [hBC, show A0 * C1 - C0 * A1 = -(C0 * A1 - A0 * C1) by ring, hCA, hAB] at this
    nlinarith
  have hA1 : A1 = 0 := by
    have : A1 * (B0 * C1 - C0 * B1) = B1 * (A0 * C1 - C0 * A1) - C1 * (A0 * B1 - B0 * A1) := by
      ring
    rw [hBC, show A0 * C1 - C0 * A1 = -(C0 * A1 - A0 * C1) by ring, hCA, hAB] at this
    nlinarith
  -- Restrict C1 • β 0 - C0 • β 1 to the slice z₀ = π / 2 where sin(z₀) = 1:
  let z₀ : ℝ := Real.pi / 2
  let pS : ℝ → ℝ → ℝ := fun x y => C1 * F 0 0 x y z₀ - C0 * F 1 0 x y z₀
  let qS : ℝ → ℝ → ℝ := fun x y => C1 * F 0 1 x y z₀ - C0 * F 1 1 x y z₀
  have hpS : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => pS q.1 q.2) :=
    (contDiff_const.mul (hcd_xy 0 0 z₀)).sub (contDiff_const.mul (hcd_xy 1 0 z₀))
  have hqS : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => qS q.1 q.2) :=
    (contDiff_const.mul (hcd_xy 0 1 z₀)).sub (contDiff_const.mul (hcd_xy 1 1 z₀))
  have hpqS : ∀ x y, deriv (fun t => qS t y) x = deriv (fun t => pS x t) y := by
    intro x y
    have hd1 : ∀ r, DifferentiableAt ℝ (fun t => F r 1 t y z₀) x := fun r =>
      (hasDerivAt_fst (f := fun t s => F r 1 t s z₀) (hcd_xy r 1 z₀) x y).differentiableAt
    have hd2 : ∀ r, DifferentiableAt ℝ (fun t => F r 0 x t z₀) y := fun r =>
      ((hcd_xy r 0 z₀).differentiable (by simp) (x, y)).comp y
        ((differentiableAt_const x).prodMk differentiableAt_id)
    have hl : HasDerivAt (fun t => qS t y)
        (C1 * deriv (fun t => F 0 1 t y z₀) x - C0 * deriv (fun t => F 1 1 t y z₀) x) x :=
      ((hd1 0).hasDerivAt.const_mul C1).sub ((hd1 1).hasDerivAt.const_mul C0)
    have hr : HasDerivAt (fun t => pS x t)
        (C1 * deriv (fun t => F 0 0 x t z₀) y - C0 * deriv (fun t => F 1 0 x t z₀) y) y :=
      ((hd2 0).hasDerivAt.const_mul C1).sub ((hd2 1).hasDerivAt.const_mul C0)
    rw [hl.deriv, hr.deriv, hcl01 0 x y z₀, hcl01 1 x y z₀]
  have hA_z₀ : ∀ r, (∫ x in (0 : ℝ)..period, F r 0 x 0 z₀) =
      ∫ x in (0 : ℝ)..period, F r 0 x 0 0 := fun r =>
    isClosed2_period_shift (p := fun x z => F r 0 x 0 z) (q := fun x z => F r 2 x 0 z)
      ((hcd_zx r 0).comp (contDiff_snd.prodMk contDiff_fst))
      ((hcd_zx r 2).comp (contDiff_snd.prodMk contDiff_fst))
      (fun x => funext fun z => (hF_per r 2 x 0 z).1)
      (fun x z => (hcl20 r x 0 z).symm) z₀
  have hB_z₀ : ∀ r, (∫ y in (0 : ℝ)..period, F r 1 0 y z₀) =
      ∫ y in (0 : ℝ)..period, F r 1 0 y 0 := fun r =>
    isClosed2_period_shift (hcd_yz r 1) (hcd_yz r 2)
      (fun y => funext fun z => (hF_per r 2 0 y z).2.1)
      (fun y z => hcl12 r 0 y z) z₀
  have hPS : (∫ x in (0 : ℝ)..period, pS x 0) / period = 0 := by
    have hi : ∀ r, IntervalIntegrable (fun x => F r 0 x 0 z₀) volume 0 period := fun r =>
      ((hcd_xy r 0 z₀).continuous.comp (Continuous.prodMk_left 0)).intervalIntegrable 0 period
    rw [show (∫ x in (0 : ℝ)..period, pS x 0) =
        C1 * (∫ x in (0 : ℝ)..period, F 0 0 x 0 z₀) -
          C0 * (∫ x in (0 : ℝ)..period, F 1 0 x 0 z₀) from by
      simp only [pS]
      rw [intervalIntegral.integral_sub ((hi 0).const_mul C1) ((hi 1).const_mul C0),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul],
      hA_z₀ 0, hA_z₀ 1]
    change (C1 * A0 - C0 * A1) / period = 0
    rw [hA0, hA1]; simp
  have hQS : (∫ y in (0 : ℝ)..period, qS 0 y) / period = period := by
    have hi : ∀ r, IntervalIntegrable (fun y => F r 1 0 y z₀) volume 0 period := fun r =>
      ((hcd_xy r 1 z₀).continuous.comp (Continuous.prodMk_right 0)).intervalIntegrable 0 period
    rw [show (∫ y in (0 : ℝ)..period, qS 0 y) =
        C1 * (∫ y in (0 : ℝ)..period, F 0 1 0 y z₀) -
          C0 * (∫ y in (0 : ℝ)..period, F 1 1 0 y z₀) from by
      simp only [qS]
      rw [intervalIntegral.integral_sub ((hi 0).const_mul C1) ((hi 1).const_mul C0),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul],
      hB_z₀ 0, hB_z₀ 1, show C1 * B0 - C0 * B1 = period ^ 2 by linarith [hBC],
      sq, mul_div_cancel_right₀ _ period_pos.ne']
  rcases closed2_potential hpS hqS
    (fun x y => by simp only [pS, (hF_per 0 0 x y z₀).1, (hF_per 1 0 x y z₀).1])
    (fun x y => by simp only [pS, (hF_per 0 0 x y z₀).2.1, (hF_per 1 0 x y z₀).2.1])
    (fun x y => by simp only [qS, (hF_per 0 1 x y z₀).1, (hF_per 1 1 x y z₀).1])
    (fun x y => by simp only [qS, (hF_per 0 1 x y z₀).2.1, (hF_per 1 1 x y z₀).2.1])
    hpqS with ⟨φ, _, hφ1, hφ2, hφx, hφy⟩
  rw [hPS] at hφx
  rw [hQS] at hφy
  -- Along the diagonal closed loop t ↦ (t, t, π / 2), pS t t + qS t t = 0:
  have hdiag_zero : ∀ t : ℝ, pS t t + qS t t = 0 := by
    intro t
    obtain ⟨e1, e2, e3⟩ := hpt t t z₀
    rw [show Real.sin z₀ = 1 from Real.sin_pi_div_two] at e2
    have hsum0 : F 0 0 t t z₀ + F 0 1 t t z₀ = 0 := by
      have : (F 0 0 t t z₀ + F 0 1 t t z₀) * (F 0 1 t t z₀ * F 1 2 t t z₀ -
          F 0 2 t t z₀ * F 1 1 t t z₀) =
        F 0 1 t t z₀ * ((F 0 1 t t z₀ * F 1 2 t t z₀ - F 0 2 t t z₀ * F 1 1 t t z₀) -
          (F 0 2 t t z₀ * F 1 0 t t z₀ - F 0 0 t t z₀ * F 1 2 t t z₀)) -
        F 0 2 t t z₀ * (F 0 0 t t z₀ * F 1 1 t t z₀ - F 0 1 t t z₀ * F 1 0 t t z₀) := by ring
      rw [e1, e2, e3] at this; linarith
    have hsum1 : F 1 0 t t z₀ + F 1 1 t t z₀ = 0 := by
      have : (F 1 0 t t z₀ + F 1 1 t t z₀) * (F 0 1 t t z₀ * F 1 2 t t z₀ -
          F 0 2 t t z₀ * F 1 1 t t z₀) =
        F 1 1 t t z₀ * ((F 0 1 t t z₀ * F 1 2 t t z₀ - F 0 2 t t z₀ * F 1 1 t t z₀) -
          (F 0 2 t t z₀ * F 1 0 t t z₀ - F 0 0 t t z₀ * F 1 2 t t z₀)) -
        F 1 2 t t z₀ * (F 0 0 t t z₀ * F 1 1 t t z₀ - F 0 1 t t z₀ * F 1 0 t t z₀) := by ring
      rw [e1, e2, e3] at this; linarith
    change (C1 * F 0 0 t t z₀ - C0 * F 1 0 t t z₀) +
      (C1 * F 0 1 t t z₀ - C0 * F 1 1 t t z₀) = 0
    linear_combination C1 * hsum0 - C0 * hsum1
  have hdiag_deriv : ∀ t : ℝ, HasDerivAt (fun s => φ s s) (-period) t :=
    hasDerivAt_diag_of_partials hpS hqS hφx hφy hdiag_zero
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hdiag_deriv t) intervalIntegrable_const (a := 0) (b := period)
  have hper_diag : φ period period = φ 0 0 := by
    have h1 := hφ1 0 period; have h2 := hφ2 0 0
    simp only [zero_add] at h1 h2
    exact h1.trans h2
  rw [hper_diag, sub_self, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  nlinarith [hT2]
