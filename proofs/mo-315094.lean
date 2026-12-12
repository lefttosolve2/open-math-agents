import OMAStatements.S_mo_315094
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ContDiff BigOperators Manifold Bundle
open Bundle

/-!
# Disproof of MathOverflow 315094

We refute both Question 1 and Question 2 of Ali Taghavi's MathOverflow 315094:
1. On the compact connected smooth 2-torus `T^2 = (R / 2 pi Z)^2` (whose de Rham
   Betti numbers are verified to be `b_0 = 1, b_1 = 2, b_2 = 1`, hence Euler
   characteristic `1 - 2 + 1 = 0`), the warped Riemannian metric
   `g = dx^2 + exp(2 sin x) dy^2` carries no nonzero generalized orthonormal
   vector field `X^* g_s = lambda g` for any `lambda : R` (and in particular no
   nowhere-vanishing orthonormal vector field `X^* g_s = g`), refuting `Question1`.
2. On Euclidean `(R^3, g_eucl)`, the smooth linear vector field
   `X(x, y, z) = (-y, x, z)` satisfies `X^* g_s = 2 g_eucl` and vanishes only at
   `0`, yet its restriction to `R^3 \ {0}` has non-geodesible flow (refuting
   `Question2`): any Riemannian metric making the oriented orbits unparametrized
   geodesics forces the loop integral of the normalized dual 1-form along
   `theta |-> (r cos theta, r sin theta, s)` to be independent of `r > 0` at
   `s = 0` and independent of `s` for all `r > 0`, equating its strictly positive
   value at `(r, s) = (1, 0)` with its zero limit as `r -> 0^+` at `s = 1`.
-/

noncomputable section

namespace Mo315094

open scoped Topology
open OMA.S_mo_315094 MeasureTheory Classical


lemma smooth_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### Part 1: Refutation of `Question1` via the warped 2-torus `(T^2, dx^2 + exp(2 sin x) dy^2)` -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
def per : ℝ := 2 * Real.pi
lemma per_pos : 0 < per := by unfold per; positivity
local instance instFactPerPos : Fact (0 < per) := ⟨per_pos⟩

abbrev S1 := AddCircle per
abbrev Tor2 := S1 × S1

def mk2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

lemma mk2_zero (x y : ℝ) : (mk2 x y) 0 = x := rfl
lemma mk2_one (x y : ℝ) : (mk2 x y) 1 = y := rfl

lemma e2_eta (u : E2) : mk2 (u 0) (u 1) = u := by
  ext i; fin_cases i <;> rfl

def mk2CLM : ℝ × ℝ →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => mk2 p.1 p.2
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r p => by ext i; fin_cases i <;> rfl }

def ev2CLM (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma ev2CLM_apply (i : Fin 2) (u : E2) : ev2CLM i u = u i := rfl


lemma contDiff_mk2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : F → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z => mk2 (a z) (b z)) :=
  mk2CLM.contDiff.comp (ha.prodMk hb)

def proj2 (u : E2) : Tor2 := ((u 0 : S1), (u 1 : S1))

lemma proj2_surjective : Function.Surjective proj2 := by
  rintro ⟨a, b⟩
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    induction b using QuotientAddGroup.induction_on with
    | H y => exact ⟨mk2 x y, rfl⟩

lemma continuous_proj2 : Continuous proj2 :=
  (continuous_quotient_mk'.comp (ev2CLM 0).continuous).prodMk
    (continuous_quotient_mk'.comp (ev2CLM 1).continuous)

lemma isOpenMap_proj2 : IsOpenMap proj2 := by
  intro U hU
  have heq : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ⁻¹' U =
      {f : Fin 2 → ℝ | WithLp.toLp 2 f ∈ U} := rfl
  let e : ℝ × ℝ ≃ₜ E2 :=
    { toFun := fun p => mk2 p.1 p.2
      invFun := fun u => (u 0, u 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := e2_eta
      continuous_toFun := mk2CLM.continuous
      continuous_invFun := (ev2CLM 0).continuous.prodMk (ev2CLM 1).continuous }
  have h1 : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hmap : IsOpenMap (fun p : ℝ × ℝ => ((p.1 : S1), (p.2 : S1))) :=
    IsOpenMap.prodMap QuotientAddGroup.isOpenMap_coe QuotientAddGroup.isOpenMap_coe
  have himg : proj2 '' U = (fun p : ℝ × ℝ => ((p.1 : S1), (p.2 : S1))) '' (e ⁻¹' U) := by
    ext q; constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : e (u 0, u 1) ∈ U := by change mk2 (u 0) (u 1) ∈ U; rwa [e2_eta]
      exact ⟨(u 0, u 1), hmem, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact ⟨mk2 x y, hxy, rfl⟩
  rw [himg]; exact hmap _ h1

lemma proj2_eq_iff (u v : E2) :
    proj2 u = proj2 v ↔ ∃ k₁ k₂ : ℤ, u 0 - v 0 = k₁ * per ∧ u 1 - v 1 = k₂ * per := by
  simp only [proj2, Prod.mk.injEq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff,
    zsmul_eq_mul]
  constructor
  · rintro ⟨⟨k₁, h1⟩, ⟨k₂, h2⟩⟩
    exact ⟨-k₁, -k₂, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k₁, k₂, h1, h2⟩
    exact ⟨⟨-k₁, by push_cast; linarith⟩, ⟨-k₂, by push_cast; linarith⟩⟩

lemma coord_abs_le_norm2 (u : E2) (i : Fin 2) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i

lemma proj2_injOn_ball (c : E2) : Set.InjOn proj2 (Metric.ball c 1) := by
  intro u hu v hv huv
  rw [Metric.mem_ball, dist_eq_norm] at hu hv
  have hnorm : ‖u - v‖ < 2 := by
    calc ‖u - v‖ = ‖(u - c) - (v - c)‖ := by congr 1; abel
      _ ≤ ‖u - c‖ + ‖v - c‖ := norm_sub_le _ _
      _ < 1 + 1 := add_lt_add hu hv
      _ = 2 := by norm_num
  have hpi : (2 : ℝ) < per := by unfold per; linarith [Real.pi_gt_three]
  rcases (proj2_eq_iff u v).mp huv with ⟨k₁, k₂, h1, h2⟩
  have hk0 : ∀ (k : ℤ) (i : Fin 2), u i - v i = k * per → k = 0 := by
    intro k i hi
    have hab : |(k : ℝ)| * per < per := by
      calc |(k : ℝ)| * per = |(k : ℝ) * per| := by rw [abs_mul, abs_of_pos per_pos]
        _ = |(u - v) i| := by rw [← hi]; rfl
        _ ≤ ‖u - v‖ := coord_abs_le_norm2 (u - v) i
        _ < per := hnorm.trans hpi
    have hlt1 : |(k : ℝ)| < 1 := by nlinarith [per_pos]
    have hltZ : |k| < 1 := by exact_mod_cast hlt1
    rcases abs_lt.mp hltZ with ⟨_, _⟩; omega
  have hz1 := hk0 k₁ 0 h1
  have hz2 := hk0 k₂ 1 h2
  simp only [hz1, hz2, Int.cast_zero, zero_mul] at h1 h2
  ext i; fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

def tor2Chart (c : E2) : OpenPartialHomeomorph Tor2 E2 where
  toFun p :=
    if hp : p ∈ proj2 '' Metric.ball c 1 then hp.choose else c
  invFun := proj2
  source := proj2 '' Metric.ball c 1
  target := Metric.ball c 1
  map_source' p hp := by simp only [dif_pos hp]; exact hp.choose_spec.1
  map_target' u hu := ⟨u, hu, rfl⟩
  left_inv' p hp := by simp only [dif_pos hp]; exact hp.choose_spec.2
  right_inv' u hu := by
    have hp : proj2 u ∈ proj2 '' Metric.ball c 1 := ⟨u, hu, rfl⟩
    simp only [dif_pos hp]
    exact proj2_injOn_ball c hp.choose_spec.1 hu hp.choose_spec.2
  open_source := isOpenMap_proj2 _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_def.mpr fun V hV => ?_
    have hopen : IsOpen (proj2 '' (Metric.ball c 1 ∩ V)) :=
      isOpenMap_proj2 _ (Metric.isOpen_ball.inter hV)
    refine isOpen_induced_iff.mpr ⟨proj2 '' (Metric.ball c 1 ∩ V), hopen, ?_⟩
    ext ⟨p, hp⟩; constructor
    · rintro ⟨u, ⟨hub, huV⟩, rfl⟩
      change (if h : proj2 u ∈ proj2 '' Metric.ball c 1 then h.choose else c) ∈ V
      rw [dif_pos hp]
      have heq := proj2_injOn_ball c hp.choose_spec.1 hub hp.choose_spec.2
      rwa [heq]
    · intro hpV
      change (if h : p ∈ proj2 '' Metric.ball c 1 then h.choose else c) ∈ V at hpV
      rw [dif_pos hp] at hpV
      exact ⟨hp.choose, ⟨hp.choose_spec.1, hpV⟩, hp.choose_spec.2⟩
  continuousOn_invFun := continuous_proj2.continuousOn

lemma tor2Chart_proj (c u : E2) (hu : u ∈ Metric.ball c 1) :
    tor2Chart c (proj2 u) = u :=
  (tor2Chart c).right_inv hu

def tor2Rep (p : Tor2) : E2 := (proj2_surjective p).choose

lemma proj2_tor2Rep (p : Tor2) : proj2 (tor2Rep p) = p :=
  (proj2_surjective p).choose_spec

local instance instChartedTor2 : ChartedSpace E2 Tor2 where
  atlas := Set.range tor2Chart
  chartAt p := tor2Chart (tor2Rep p)
  mem_chart_source p := ⟨tor2Rep p, Metric.mem_ball_self zero_lt_one, proj2_tor2Rep p⟩
  chart_mem_atlas p := ⟨tor2Rep p, rfl⟩

lemma tv2_ext {p : Tor2} {u v : TangentSpace (𝓡 2) p}
    (h : ∀ i : Fin 2, ev2CLM i u = ev2CLM i v) : u = v :=
  PiLp.ext h

lemma ev2_add {p : Tor2} (k : Fin 2) (u w : TangentSpace (𝓡 2) p) :
    ev2CLM k (u + w) = ev2CLM k u + ev2CLM k w := rfl

lemma ev2_smul {p : Tor2} (k : Fin 2) (c : ℝ) (u : TangentSpace (𝓡 2) p) :
    ev2CLM k (c • u) = c * ev2CLM k u := rfl

lemma tor2_transition_eventually_add (c₁ c₂ u : E2)
    (hu1 : u ∈ Metric.ball c₁ 1) (hu2 : proj2 u ∈ (tor2Chart c₂).source) :
    ((tor2Chart c₂) ∘ (tor2Chart c₁).symm) =ᶠ[𝓝 u]
      fun w : E2 => w + (tor2Chart c₂ (proj2 u) - u) := by
  let v : E2 := tor2Chart c₂ (proj2 u)
  have hv : v ∈ Metric.ball c₂ 1 := (tor2Chart c₂).map_source hu2
  have hpv : proj2 v = proj2 u := (tor2Chart c₂).left_inv hu2
  rcases Metric.isOpen_ball.mem_nhds hu1 |> Metric.mem_nhds_iff.mp with ⟨ε₁, hε₁, hb₁⟩
  rcases Metric.isOpen_ball.mem_nhds hv |> Metric.mem_nhds_iff.mp with ⟨ε₂, hε₂, hb₂⟩
  filter_upwards [Metric.ball_mem_nhds u (lt_min hε₁ hε₂)] with w hw
  have hwu : dist w u < min ε₁ ε₂ := hw
  have hw2 : w + (v - u) ∈ Metric.ball c₂ 1 := by
    apply hb₂
    rw [Metric.mem_ball, dist_eq_norm, show w + (v - u) - v = w - u by abel, ← dist_eq_norm]
    exact lt_of_lt_of_le hwu (min_le_right _ _)
  have hproj : proj2 (w + (v - u)) = proj2 w := by
    rcases (proj2_eq_iff v u).mp hpv with ⟨k₁, k₂, h1, h2⟩
    rw [proj2_eq_iff]
    exact ⟨k₁, k₂,
      by change (w 0 + (v 0 - u 0)) - w 0 = _; linarith,
      by change (w 1 + (v 1 - u 1)) - w 1 = _; linarith⟩
  change tor2Chart c₂ (proj2 w) = w + (v - u)
  rw [← hproj, tor2Chart_proj c₂ _ hw2]

local instance instManifoldTor2 : IsManifold (𝓡 2) ∞ Tor2 where
  compatible := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · rintro u ⟨hu1, _⟩
      simp only [modelWithCornersSelf_coe_symm, id_eq, Set.mem_preimage,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hu1
      have hev := tor2_transition_eventually_add c₁ c₂ u hu1.1 hu1.2
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt
    · rintro u ⟨hu1, _⟩
      simp only [modelWithCornersSelf_coe_symm, id_eq, Set.mem_preimage,
        OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target] at hu1
      have hev := tor2_transition_eventually_add c₂ c₁ u hu1.1 hu1.2
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

lemma contMDiff_proj2 : ContMDiff (𝓡 2) (𝓡 2) ∞ proj2 := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj2.continuousAt, ?_⟩
  let c := tor2Rep (proj2 u)
  have hu_src : proj2 u ∈ (tor2Chart c).source :=
    ⟨c, Metric.mem_ball_self zero_lt_one, proj2_tor2Rep (proj2 u)⟩
  have hev := tor2_transition_eventually_add u c u (Metric.mem_ball_self zero_lt_one) hu_src
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

lemma contMDiff_tor2_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Tor2 → F) :
    ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f ↔ ContDiff ℝ ∞ (f ∘ proj2) := by
  constructor
  · intro hf; exact (hf.comp contMDiff_proj2).contDiff
  · intro hf p
    rw [contMDiffAt_iff]
    have hcont : Continuous f := by
      have hq : Topology.IsQuotientMap proj2 :=
        isOpenMap_proj2.isQuotientMap continuous_proj2 proj2_surjective
      exact hq.continuous_iff.mpr hf.continuous
    refine ⟨hcont.continuousAt, ?_⟩
    exact hf.contDiffAt.contDiffWithinAt

lemma tor2_coordChange_id (p₁ p₂ q : Tor2)
    (hq₁ : q ∈ (chartAt E2 p₁).source) (hq₂ : q ∈ (chartAt E2 p₂).source) :
    (tangentBundleCore (𝓡 2) Tor2).coordChange (achart E2 p₁) (achart E2 p₂) q =
      ContinuousLinearMap.id ℝ E2 := by
  rw [tangentBundleCore_coordChange_achart]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  let c₁ := tor2Rep p₁
  let c₂ := tor2Rep p₂
  let u := tor2Chart c₁ q
  have hu1 : u ∈ Metric.ball c₁ 1 := (tor2Chart c₁).map_source hq₁
  have hpu : proj2 u = q := (tor2Chart c₁).left_inv hq₁
  have hu2 : proj2 u ∈ (tor2Chart c₂).source := hpu.symm ▸ hq₂
  have hev := tor2_transition_eventually_add c₁ c₂ u hu1 hu2
  exact (((hasFDerivAt_id u).add (hasFDerivAt_const _ u)).congr_of_eventuallyEq hev).fderiv.trans
    (by ext v; simp)

lemma isSmoothVF_tor2_iff (X : VectorField 2 Tor2) :
    IsSmoothVF 2 X ↔ ContDiff ℝ ∞ (fun u : E2 => (X (proj2 u) : E2)) := by
  have hpoint : ∀ X : VectorField 2 Tor2,
      IsSmoothVF 2 X ↔ ContMDiff (𝓡 2) 𝓘(ℝ, E2) ∞ (fun p : Tor2 => (X p : E2)) := by
    intro X
    have htriv : ∀ p₀ : Tor2,
        (fun p : Tor2 =>
          (trivializationAt E2 (TangentSpace (𝓡 2)) p₀ ⟨p, X p⟩).2) =ᶠ[𝓝 p₀]
        (fun p : Tor2 => (X p : E2)) := by
      intro p₀
      filter_upwards [(chartAt E2 p₀).open_source.mem_nhds (mem_chart_source E2 p₀)] with p hp
      change (tangentBundleCore (𝓡 2) Tor2).coordChange (achart E2 p) (achart E2 p₀) p (X p) = X p
      rw [tor2_coordChange_id p p₀ p (mem_chart_source E2 p) hp]; rfl
    constructor
    · intro hX p₀
      exact ((contMDiffAt_section p₀).mp (hX p₀)).congr_of_eventuallyEq (htriv p₀).symm
    · intro hX p₀
      exact (contMDiffAt_section p₀).mpr ((hX p₀).congr_of_eventuallyEq (htriv p₀))
  exact (hpoint X).trans (contMDiff_tor2_iff (fun p : Tor2 => (X p : E2)))

lemma dirDeriv_tor2 (X : VectorField 2 Tor2) {f : Tor2 → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (u : E2) :
    dirDeriv 2 X f (proj2 u) = fderiv ℝ (f ∘ proj2) u (X (proj2 u)) := by
  have hmp : mfderiv (𝓡 2) (𝓡 2) proj2 u = ContinuousLinearMap.id ℝ E2 := by
    let c := tor2Rep (proj2 u)
    have hu_src : proj2 u ∈ (tor2Chart c).source :=
      ⟨c, Metric.mem_ball_self zero_lt_one, proj2_tor2Rep (proj2 u)⟩
    have hev := tor2_transition_eventually_add u c u (Metric.mem_ball_self zero_lt_one) hu_src
    have hfd : HasFDerivAt ((tor2Chart c) ∘ (tor2Chart u).symm)
        (ContinuousLinearMap.id ℝ E2) u :=
      (((hasFDerivAt_id u).add (hasFDerivAt_const _ u)).congr_of_eventuallyEq hev).congr_fderiv
        (by ext v; simp)
    have hmf : HasMFDerivAt (𝓡 2) (𝓡 2) proj2 u (ContinuousLinearMap.id ℝ E2) :=
      ⟨continuous_proj2.continuousAt, hfd.hasFDerivWithinAt⟩
    exact hmf.mfderiv
  have hcomp : fderiv ℝ (f ∘ proj2) u =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f (proj2 u)).comp (mfderiv (𝓡 2) (𝓡 2) proj2 u) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp u ((hf (proj2 u)).mdifferentiableAt smooth_ne_zero)
      ((contMDiff_proj2 u).mdifferentiableAt smooth_ne_zero)
  rw [hcomp, hmp]; rfl

lemma biperiodic_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ → ℝ → F) (hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2))
    (hper1 : ∀ x y, G (x + per) y = G x y) (hper2 : ∀ x y, G x (y + per) = G x y) :
    ∃ f : Tor2 → F, (∀ x y, f (proj2 (mk2 x y)) = G x y) ∧ ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f := by
  have h1 : ∀ y : ℝ, Function.Periodic (fun x => G x y) per := fun y x => hper1 x y
  let f1 : S1 → ℝ → F := fun a y => (h1 y).lift a
  have h2 : ∀ a : S1, Function.Periodic (f1 a) per := by
    intro a; induction a using QuotientAddGroup.induction_on with
    | H x => intro y; exact hper2 x y
  let f : Tor2 → F := fun p => (h2 p.1).lift p.2
  have heval : ∀ x y, f (proj2 (mk2 x y)) = G x y := fun _ _ => rfl
  refine ⟨f, heval, (contMDiff_tor2_iff f).mpr ?_⟩
  have hcomp : f ∘ proj2 = fun u : E2 => G (u 0) (u 1) := by
    ext u; change f (proj2 (mk2 (u 0) (u 1))) = G (u 0) (u 1); rfl
  rw [hcomp]
  exact hG.comp ((ev2CLM 0).contDiff.prodMk (ev2CLM 1).contDiff)

def vfX : VectorField 2 Tor2 := fun _ => mk2 1 0
def vfY : VectorField 2 Tor2 := fun _ => mk2 0 1

lemma smooth_vfX : IsSmoothVF 2 vfX := (isSmoothVF_tor2_iff _).mpr contDiff_const
lemma smooth_vfY : IsSmoothVF 2 vfY := (isSmoothVF_tor2_iff _).mpr contDiff_const

lemma fderiv_mk2_dir {G : E2 → ℝ} (hG : ContDiff ℝ ∞ G) (x y : ℝ) :
    fderiv ℝ G (mk2 x y) (mk2 1 0) = deriv (fun t => G (mk2 t y)) x ∧
    fderiv ℝ G (mk2 x y) (mk2 0 1) = deriv (fun s => G (mk2 x s)) y := by
  have hd := hG.differentiable smooth_ne_zero (mk2 x y) |>.hasFDerivAt
  have hc1 : HasDerivAt (fun t : ℝ => mk2 t y) (mk2 1 0) x := by
    have h := (mk2CLM.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))
    exact h.congr_deriv rfl
  have hc2 : HasDerivAt (fun s : ℝ => mk2 x s) (mk2 0 1) y := by
    have h := (mk2CLM.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
    exact h.congr_deriv rfl
  exact ⟨(hd.comp_hasDerivAt x hc1).deriv.symm, (hd.comp_hasDerivAt y hc2).deriv.symm⟩

lemma fderiv_tor2_apply {G : E2 → ℝ} (_hG : ContDiff ℝ ∞ G) (u v : E2) :
    fderiv ℝ G u v =
      v 0 * fderiv ℝ G u (mk2 1 0) + v 1 * fderiv ℝ G u (mk2 0 1) := by
  have hv : v = v 0 • mk2 1 0 + v 1 • mk2 0 1 := by
    ext i; fin_cases i <;> simp [mk2]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma lieBracket_tor2 (X Y : VectorField 2 Tor2) (hX : IsSmoothVF 2 X) (hY : IsSmoothVF 2 Y) :
    IsLieBracket 2 X Y
      (fun p =>
        let u := tor2Rep p
        fderiv ℝ (fun w => (Y (proj2 w) : E2)) u (X p) -
        fderiv ℝ (fun w => (X (proj2 w) : E2)) u (Y p)) := by
  let Xl : E2 → E2 := fun w => X (proj2 w)
  let Yl : E2 → E2 := fun w => Y (proj2 w)
  have hXl : ContDiff ℝ ∞ Xl := (isSmoothVF_tor2_iff X).mp hX
  have hYl : ContDiff ℝ ∞ Yl := (isSmoothVF_tor2_iff Y).mp hY
  have hshift : ∀ (Z : E2 → E2), (∀ w k₁ k₂ : _, Z (w + mk2 ((k₁ : ℤ) * per) ((k₂ : ℤ) * per)) = Z w) →
      ∀ w₁ w₂ : E2, proj2 w₁ = proj2 w₂ → fderiv ℝ Z w₁ = fderiv ℝ Z w₂ := by
    intro Z hZ w₁ w₂ hw
    rcases (proj2_eq_iff w₁ w₂).mp hw with ⟨k₁, k₂, h1, h2⟩
    let d : E2 := mk2 (k₁ * per) (k₂ * per)
    have hwd : w₁ = w₂ + d := by
      ext i; fin_cases i
      · change w₁ 0 = w₂ 0 + k₁ * per; linarith
      · change w₁ 1 = w₂ 1 + k₂ * per; linarith
    have heq : (fun w => Z (w + d)) = Z := funext fun w => hZ w k₁ k₂
    have hfc : fderiv ℝ (fun w => Z (w + d)) w₂ = fderiv ℝ Z (w₂ + d) :=
      fderiv_comp_add_right d
    rw [hwd, ← hfc, heq]
  have hper_lift : ∀ (W : VectorField 2 Tor2) (w : E2) (k₁ k₂ : ℤ),
      W (proj2 (w + mk2 (k₁ * per) (k₂ * per))) = W (proj2 w) := by
    intro W w k₁ k₂
    congr 1; rw [proj2_eq_iff]
    exact ⟨k₁, k₂,
      by change (w 0 + k₁ * per) - w 0 = _; ring,
      by change (w 1 + k₂ * per) - w 1 = _; ring⟩
  let B : VectorField 2 Tor2 := fun p =>
    fderiv ℝ Yl (tor2Rep p) (X p) - fderiv ℝ Xl (tor2Rep p) (Y p)
  have hB_proj : ∀ u : E2, (B (proj2 u) : E2) =
      fderiv ℝ Yl u (Xl u) - fderiv ℝ Xl u (Yl u) := fun u => by
    dsimp only [B, Xl, Yl]
    rw [hshift Yl (hper_lift Y) _ u (proj2_tor2Rep _),
        hshift Xl (hper_lift X) _ u (proj2_tor2Rep _)]
  refine ⟨(isSmoothVF_tor2_iff B).mpr ?_, ?_⟩
  · have hEq : (fun u : E2 => (B (proj2 u) : E2)) =
        fun u => fderiv ℝ Yl u (Xl u) - fderiv ℝ Xl u (Yl u) := funext hB_proj
    rw [hEq]
    exact ((hYl.fderiv_right (m := ∞) (by simp)).clm_apply hXl).sub ((hXl.fderiv_right (m := ∞) (by simp)).clm_apply hYl)
  · intro f hf p
    rcases proj2_surjective p with ⟨u, rfl⟩
    let F : E2 → ℝ := f ∘ proj2
    have hF : ContDiff ℝ ∞ F := (contMDiff_tor2_iff f).mp hf
    have hDY : (dirDeriv 2 Y f) ∘ proj2 = fun w => fderiv ℝ F w (Yl w) :=
      funext fun w => dirDeriv_tor2 Y hf w
    have hDX : (dirDeriv 2 X f) ∘ proj2 = fun w => fderiv ℝ F w (Xl w) :=
      funext fun w => dirDeriv_tor2 X hf w
    have hDY_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (dirDeriv 2 Y f) :=
      (contMDiff_tor2_iff _).mpr (by rw [hDY]; exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply hYl)
    have hDX_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (dirDeriv 2 X f) :=
      (contMDiff_tor2_iff _).mpr (by rw [hDX]; exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply hXl)
    rw [dirDeriv_tor2 B hf u, dirDeriv_tor2 X hDY_sm u, dirDeriv_tor2 Y hDX_sm u, hDY, hDX]
    change fderiv ℝ F u (B (proj2 u)) = _
    rw [hB_proj u, map_sub]
    have hdF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) u) u :=
      ((hF.fderiv_right (m := ∞) (by simp)).differentiable smooth_ne_zero u).hasFDerivAt
    have hd1 : fderiv ℝ (fun w => fderiv ℝ F w (Yl w)) u (Xl u) =
        fderiv ℝ F u (fderiv ℝ Yl u (Xl u)) + fderiv ℝ (fderiv ℝ F) u (Xl u) (Yl u) := by
      rw [(hdF2.clm_apply (hYl.differentiable smooth_ne_zero u).hasFDerivAt).fderiv]; rfl
    have hd2 : fderiv ℝ (fun w => fderiv ℝ F w (Xl w)) u (Yl u) =
        fderiv ℝ F u (fderiv ℝ Xl u (Yl u)) + fderiv ℝ (fderiv ℝ F) u (Yl u) (Xl u) := by
      rw [(hdF2.clm_apply (hXl.differentiable smooth_ne_zero u).hasFDerivAt).fderiv]; rfl
    change fderiv ℝ F u (fderiv ℝ Yl u (Xl u)) - fderiv ℝ F u (fderiv ℝ Xl u (Yl u)) =
      fderiv ℝ (fun w => fderiv ℝ F w (Yl w)) u (Xl u) -
      fderiv ℝ (fun w => fderiv ℝ F w (Xl w)) u (Yl u)
    rw [hd1, hd2]
    have hsym : fderiv ℝ (fderiv ℝ F) u (Xl u) (Yl u) =
        fderiv ℝ (fderiv ℝ F) u (Yl u) (Xl u) :=
      (hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt
        (by simp) (Xl u) (Yl u)
    linarith

lemma lieBracket_tor2_unique {X Y Z₁ Z₂ : VectorField 2 Tor2}
    (h₁ : IsLieBracket 2 X Y Z₁) (h₂ : IsLieBracket 2 X Y Z₂) (p : Tor2) :
    Z₁ p = Z₂ p := by
  rcases proj2_surjective p with ⟨u, rfl⟩
  have hcoord : ∀ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hper : Function.Periodic φ per),
      deriv φ (u 0) * (ev2CLM 0 (Z₁ (proj2 u)) - ev2CLM 0 (Z₂ (proj2 u))) = 0 ∧
      deriv φ (u 1) * (ev2CLM 1 (Z₁ (proj2 u)) - ev2CLM 1 (Z₂ (proj2 u))) = 0 := by
    intro φ hφ hper
    rcases biperiodic_lift (fun x _ => φ x) (hφ.comp contDiff_fst)
      (fun x _ => hper x) (fun _ _ => rfl) with ⟨fx, hfx, hfx_sm⟩
    rcases biperiodic_lift (fun _ y => φ y) (hφ.comp contDiff_snd)
      (fun _ _ => rfl) (fun _ y => hper y) with ⟨fy, hfy, hfy_sm⟩
    have heqx := (h₁.2 fx hfx_sm (proj2 u)).trans (h₂.2 fx hfx_sm (proj2 u)).symm
    have heqy := (h₁.2 fy hfy_sm (proj2 u)).trans (h₂.2 fy hfy_sm (proj2 u)).symm
    rw [dirDeriv_tor2 Z₁ hfx_sm u, dirDeriv_tor2 Z₂ hfx_sm u] at heqx
    rw [dirDeriv_tor2 Z₁ hfy_sm u, dirDeriv_tor2 Z₂ hfy_sm u] at heqy
    have hfx_eq : fx ∘ proj2 = fun w : E2 => φ (w 0) :=
      funext fun w => hfx (w 0) (w 1)
    have hfy_eq : fy ∘ proj2 = fun w : E2 => φ (w 1) :=
      funext fun w => hfy (w 0) (w 1)
    have hdx : fderiv ℝ (fx ∘ proj2) u = (deriv φ (u 0)) • ev2CLM 0 := by
      rw [hfx_eq]
      exact (((hφ.differentiable smooth_ne_zero (u 0)).hasDerivAt.comp_hasFDerivAt u
        (ev2CLM 0).hasFDerivAt).fderiv).trans (by ext v; simp)
    have hdy : fderiv ℝ (fy ∘ proj2) u = (deriv φ (u 1)) • ev2CLM 1 := by
      rw [hfy_eq]
      exact (((hφ.differentiable smooth_ne_zero (u 1)).hasDerivAt.comp_hasFDerivAt u
        (ev2CLM 1).hasFDerivAt).fderiv).trans (by ext v; simp)
    rw [hdx] at heqx; rw [hdy] at heqy
    change deriv φ (u 0) * ev2CLM 0 (Z₁ (proj2 u)) =
      deriv φ (u 0) * ev2CLM 0 (Z₂ (proj2 u)) at heqx
    change deriv φ (u 1) * ev2CLM 1 (Z₁ (proj2 u)) =
      deriv φ (u 1) * ev2CLM 1 (Z₂ (proj2 u)) at heqy
    exact ⟨by linarith, by linarith⟩
  have hsin := hcoord Real.sin Real.contDiff_sin (fun x => by unfold per; exact Real.sin_add_two_pi x)
  have hcos := hcoord Real.cos Real.contDiff_cos (fun x => by unfold per; exact Real.cos_add_two_pi x)
  simp only [Real.deriv_sin] at hsin
  simp only [Real.deriv_cos] at hcos
  have h0 : ev2CLM 0 (Z₁ (proj2 u)) = ev2CLM 0 (Z₂ (proj2 u)) := by
    have hsc := Real.sin_sq_add_cos_sq (u 0)
    have : (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2) *
        (ev2CLM 0 (Z₁ (proj2 u)) - ev2CLM 0 (Z₂ (proj2 u))) = 0 := by
      linear_combination Real.cos (u 0) * hsin.1 - Real.sin (u 0) * hcos.1
    rw [add_comm, hsc, one_mul] at this; linarith
  have h1 : ev2CLM 1 (Z₁ (proj2 u)) = ev2CLM 1 (Z₂ (proj2 u)) := by
    have hsc := Real.sin_sq_add_cos_sq (u 1)
    have : (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) *
        (ev2CLM 1 (Z₁ (proj2 u)) - ev2CLM 1 (Z₂ (proj2 u))) = 0 := by
      linear_combination Real.cos (u 1) * hsin.2 - Real.sin (u 1) * hcos.2
    rw [add_comm, hsc, one_mul] at this; linarith
  apply tv2_ext; intro i; fin_cases i
  · exact h0
  · exact h1

lemma lieBracket_const_zero (v w : E2) :
    IsLieBracket 2 (fun _ : Tor2 => v) (fun _ : Tor2 => w) (fun _ : Tor2 => (0 : E2)) := by
  have h := lieBracket_tor2 (fun _ => v) (fun _ => w)
    ((isSmoothVF_tor2_iff _).mpr contDiff_const)
    ((isSmoothVF_tor2_iff _).mpr contDiff_const)
  have heq : (fun p : Tor2 =>
      fderiv ℝ (fun _ : E2 => w) (tor2Rep p) v -
      fderiv ℝ (fun _ : E2 => v) (tor2Rep p) w) = (fun _ : Tor2 => (0 : E2)) := by
    funext p; simp
  rwa [heq] at h

lemma hasFDerivAt_of_partials {F P Q : ℝ × ℝ → ℝ}
    (hP : Continuous P) (hQ : Continuous Q)
    (hd1 : ∀ x y, HasDerivAt (fun t => F (t, y)) (P (x, y)) x)
    (hd2 : ∀ x y, HasDerivAt (fun s => F (x, s)) (Q (x, y)) y) :
    ∀ z : ℝ × ℝ, HasFDerivAt F
      (P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  rintro ⟨x, y⟩; exact by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hQc : ContinuousAt Q (x, y) := hQ.continuousAt
    have hPc : ContinuousAt (fun t : ℝ => P (t, y)) x :=
      (hP.comp (continuous_id.prodMk continuous_const)).continuousAt
    rcases Metric.continuousAt_iff.mp hPc (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hbP⟩
    rcases Metric.continuousAt_iff.mp hQc (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hbQ⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with h hh
    have hhn : ‖h‖ < min δ₁ δ₂ := by simpa [dist_zero_right] using Metric.mem_ball.mp hh
    have hh1 : |h.1| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_left |h.1| |h.2|) hhn
    have hh2 : |h.2| < min δ₁ δ₂ := lt_of_le_of_lt (le_max_right |h.1| |h.2|) hhn
    have hh1a : |h.1| < δ₁ := lt_of_lt_of_le hh1 (min_le_left _ _)
    have hh1b : |h.1| < δ₂ := lt_of_lt_of_le hh1 (min_le_right _ _)
    have hh2b : |h.2| < δ₂ := lt_of_lt_of_le hh2 (min_le_right _ _)
    have hmv1 : ‖(F (x + h.1, y) - h.1 * P (x, y)) - (F (x, y) - 0 * P (x, y))‖ ≤
        (ε / 2) * |h.1| := by
      have hsub : ∀ t ∈ Set.uIcc x (x + h.1), dist t x < δ₁ := fun t ht => by
        rw [Real.dist_eq, abs_lt]
        rcases abs_lt.mp hh1a with ⟨ha, hb⟩
        rcases Set.mem_uIcc.mp ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
      have hcv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => F (t, y) - t * P (x, y))
        (f' := fun t => P (t, y) - P (x, y))
        (s := Set.uIcc x (x + h.1)) (C := ε / 2)
        (fun t _ => ((hd1 t y).sub ((hasDerivAt_id t).mul_const (P (x, y)))).congr_deriv
          (by simp) |>.hasDerivWithinAt)
        (fun t ht => (hbP (hsub t ht)).le)
        (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
      have hlin : (F (x + h.1, y) - (x + h.1) * P (x, y)) - (F (x, y) - x * P (x, y)) =
          (F (x + h.1, y) - h.1 * P (x, y)) - (F (x, y) - 0 * P (x, y)) := by ring
      rw [hlin] at hcv
      simpa [Real.norm_eq_abs] using hcv
    have hmv2 : ‖(F (x + h.1, y + h.2) - h.2 * Q (x, y)) - (F (x + h.1, y) - 0 * Q (x, y))‖ ≤
        (ε / 2) * |h.2| := by
      have hsub : ∀ s ∈ Set.uIcc y (y + h.2), dist (x + h.1, s) (x, y) < δ₂ := fun s hs => by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [Real.dist_eq] using hh1b, ?_⟩
        rw [Real.dist_eq, abs_lt]
        rcases abs_lt.mp hh2b with ⟨ha, hb⟩
        rcases Set.mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith
      have hcv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => F (x + h.1, s) - s * Q (x, y))
        (f' := fun s => Q (x + h.1, s) - Q (x, y))
        (s := Set.uIcc y (y + h.2)) (C := ε / 2)
        (fun s _ => ((hd2 (x + h.1) s).sub ((hasDerivAt_id s).mul_const (Q (x, y)))).congr_deriv
          (by simp) |>.hasDerivWithinAt)
        (fun s hs => (hbQ (hsub s hs)).le)
        (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
      have hlin : (F (x + h.1, y + h.2) - (y + h.2) * Q (x, y)) - (F (x + h.1, y) - y * Q (x, y)) =
          (F (x + h.1, y + h.2) - h.2 * Q (x, y)) - (F (x + h.1, y) - 0 * Q (x, y)) := by ring
      rw [hlin] at hcv
      simpa [Real.norm_eq_abs] using hcv
    have hsplit : F ((x, y) + h) - F (x, y) -
        (P (x, y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Q (x, y) • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
        ((F (x + h.1, y) - h.1 * P (x, y)) - (F (x, y) - 0 * P (x, y))) +
        ((F (x + h.1, y + h.2) - h.2 * Q (x, y)) - (F (x + h.1, y) - 0 * Q (x, y))) := by
      have hxyh : (x, y) + h = (x + h.1, y + h.2) := rfl
      rw [hxyh]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    rw [hsplit]
    have hn1 : |h.1| ≤ ‖h‖ := le_max_left |h.1| |h.2|
    have hn2 : |h.2| ≤ ‖h‖ := le_max_right |h.1| |h.2|
    calc ‖_ + _‖ ≤ ‖(F (x + h.1, y) - h.1 * P (x, y)) - (F (x, y) - 0 * P (x, y))‖ +
          ‖(F (x + h.1, y + h.2) - h.2 * Q (x, y)) - (F (x + h.1, y) - 0 * Q (x, y))‖ :=
          norm_add_le _ _
      _ ≤ (ε / 2) * |h.1| + (ε / 2) * |h.2| := add_le_add hmv1 hmv2
      _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hn1 (by positivity))
            (mul_le_mul_of_nonneg_left hn2 (by positivity))
      _ = ε * ‖h‖ := by ring

lemma contDiff_of_partials {F P Q : ℝ × ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hd1 : ∀ x y, HasDerivAt (fun t => F (t, y)) (P (x, y)) x)
    (hd2 : ∀ x y, HasDerivAt (fun s => F (x, s)) (Q (x, y)) y) :
    ContDiff ℝ ∞ F := by
  have hfd := hasFDerivAt_of_partials hP.continuous hQ.continuous hd1 hd2
  refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (hfd z).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ F = fun z =>
      P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun z => (hfd z).fderiv
  rw [hfeq]
  exact (hP.smul contDiff_const).add (hQ.smul contDiff_const)

lemma betti0_tor2 : HasBettiNumber 2 Tor2 0 1 := by
  let oneForm : DiffForm 2 Tor2 0 := fun _ => AlternatingMap.constOfIsEmpty ℝ E2 (Fin 0) 1
  have hsm : IsSmoothForm 2 0 oneForm := fun _ _ => contMDiff_const
  have hcl : IsClosedForm 2 0 oneForm := by
    refine ⟨hsm, fun _ _ => contMDiff_const, fun X _ p => ?_⟩
    rcases proj2_surjective p with ⟨u, rfl⟩
    change (0 : ℝ) = dirDeriv 2 X (fun _ : Tor2 => (1 : ℝ)) (proj2 u)
    rw [dirDeriv_tor2 X contMDiff_const u]
    have hfc : ((fun _ : Tor2 => (1 : ℝ)) ∘ proj2) = Function.const E2 (1 : ℝ) := rfl
    rw [hfc, fderiv_const]; rfl
  refine ⟨fun _ => oneForm, fun _ => hcl, ?_, ?_⟩
  · intro c hc i; fin_cases i
    have h0 := congrArg (fun a : DiffForm 2 Tor2 0 => a (proj2 0) Fin.elim0) hc
    rw [Fin.sum_univ_one] at h0
    change c 0 * 1 = 0 at h0
    have hc0 : c 0 = 0 := by linarith
    exact hc0
  · intro alpha ⟨ha_sm, _, ha_d⟩
    let f : Tor2 → ℝ := fun p => alpha p Fin.elim0
    have hf_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
      convert ha_sm (fun i => i.elim0) (fun i => i.elim0) using 1
      funext p; exact congrArg (alpha p) (funext fun i => i.elim0)
    have hF : ContDiff ℝ ∞ (f ∘ proj2) := (contMDiff_tor2_iff f).mp hf_sm
    let c0 : ℝ := f (proj2 (mk2 0 0))
    refine ⟨fun _ => c0, ?_⟩
    have hdx : ∀ x y, HasDerivAt (fun t => (f ∘ proj2) (mk2 t y)) 0 x := fun x y => by
      have hd : DifferentiableAt ℝ (fun t => (f ∘ proj2) (mk2 t y)) x :=
        (hF.comp (contDiff_mk2 contDiff_id contDiff_const)).differentiable smooth_ne_zero x
      have h0 : deriv (fun t => (f ∘ proj2) (mk2 t y)) x = 0 := by
        rw [← (fderiv_mk2_dir hF x y).1]
        have hdd := dirDeriv_tor2 vfX hf_sm (mk2 x y); dsimp only [vfX] at hdd
        rw [← hdd, ← ha_d vfX smooth_vfX]; rfl
      simpa only [h0] using hd.hasDerivAt
    have hdy : ∀ x y, HasDerivAt (fun s => (f ∘ proj2) (mk2 x s)) 0 y := fun x y => by
      have hd : DifferentiableAt ℝ (fun s => (f ∘ proj2) (mk2 x s)) y :=
        (hF.comp (contDiff_mk2 contDiff_const contDiff_id)).differentiable smooth_ne_zero y
      have h0 : deriv (fun s => (f ∘ proj2) (mk2 x s)) y = 0 := by
        rw [← (fderiv_mk2_dir hF x y).2]
        have hdd := dirDeriv_tor2 vfY hf_sm (mk2 x y); dsimp only [vfY] at hdd
        rw [← hdd, ← ha_d vfY smooth_vfY]; rfl
      simpa only [h0] using hd.hasDerivAt
    ext p v
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    rcases proj2_surjective p with ⟨u, rfl⟩
    have h1 : (f ∘ proj2) (mk2 (u 0) (u 1)) = (f ∘ proj2) (mk2 (u 0) 0) :=
      is_const_of_deriv_eq_zero (fun s => (hdy (u 0) s).differentiableAt)
        (fun s => (hdy (u 0) s).deriv) (u 1) 0
    have h2 : (f ∘ proj2) (mk2 (u 0) 0) = c0 :=
      is_const_of_deriv_eq_zero (fun t => (hdx t 0).differentiableAt)
        (fun t => (hdx t 0).deriv) (u 0) 0
    rw [hv, Fin.sum_univ_one]
    have hfu : f (proj2 u) = c0 := by rw [← e2_eta u]; exact h1.trans h2
    change f (proj2 u) - c0 * 1 = 0
    linarith

def mk1Form (P Q : Tor2 → ℝ) : DiffForm 2 Tor2 1 := fun p =>
  AlternatingMap.ofSubsingleton ℝ E2 ℝ (0 : Fin 1)
    { toFun := fun v => P p * v 0 + Q p * v 1
      map_add' := fun v w => by change P p * (v 0 + w 0) + Q p * (v 1 + w 1) = _; ring
      map_smul' := fun r v => by change P p * (r * v 0) + Q p * (r * v 1) = _; simp; ring }

lemma smooth_mk1Form {P Q : Tor2 → ℝ}
    (hP : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P) (hQ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Q) :
    IsSmoothForm 2 1 (mk1Form P Q) := by
  intro Xs hXs
  rw [contMDiff_tor2_iff]
  have hX0 := (isSmoothVF_tor2_iff (Xs 0)).mp (hXs 0)
  have hPl := (contMDiff_tor2_iff P).mp hP
  have hQl := (contMDiff_tor2_iff Q).mp hQ
  change ContDiff ℝ ∞ (fun u : E2 =>
    (P ∘ proj2) u * (ev2CLM 0 (Xs 0 (proj2 u))) + (Q ∘ proj2) u * (ev2CLM 1 (Xs 0 (proj2 u))))
  exact (hPl.mul ((ev2CLM 0).contDiff.comp hX0)).add (hQl.mul ((ev2CLM 1).contDiff.comp hX0))

lemma oneForm_eq_mk1Form (alpha : DiffForm 2 Tor2 1) :
    alpha = mk1Form (fun p => alpha p (fun _ => vfX p))
      (fun p => alpha p (fun _ => vfY p)) := by
  ext p v
  let a0 : ℝ := ev2CLM 0 (v 0)
  let a1 : ℝ := ev2CLM 1 (v 0)
  let e0 : TangentSpace (𝓡 2) p := vfX p
  let e1 : TangentSpace (𝓡 2) p := vfY p
  have hv : v = fun _ => a0 • e0 + a1 • e1 := by
    funext i; fin_cases i; apply tv2_ext; intro j
    rw [ev2_add, ev2_smul, ev2_smul]
    fin_cases j <;> simp [a0, a1, e0, e1, vfX, vfY, ev2CLM_apply, mk2]
  let z1 : Fin 1 → TangentSpace (𝓡 2) p := fun _ => 0
  have hupd : ∀ w : TangentSpace (𝓡 2) p, Function.update z1 0 w = fun _ => w :=
    fun w => funext fun i => by fin_cases i; rfl
  have hlin := (alpha p).map_update_add z1 0 (a0 • e0) (a1 • e1)
  have hs1 := (alpha p).map_update_smul z1 0 a0 e0
  have hs2 := (alpha p).map_update_smul z1 0 a1 e1
  rw [hupd (a0 • e0 + a1 • e1), hupd (a0 • e0), hupd (a1 • e1)] at hlin
  rw [hupd (a0 • e0), hupd e0, smul_eq_mul] at hs1
  rw [hupd (a1 • e1), hupd e1, smul_eq_mul] at hs2
  have hrhs : mk1Form (fun q => alpha q (fun _ => vfX q))
      (fun q => alpha q (fun _ => vfY q)) p v =
      alpha p (fun _ => e0) * a0 + alpha p (fun _ => e1) * a1 := rfl
  rw [hrhs, hv, hlin, hs1, hs2]; ring

def stdArea2 (p : Tor2) : TangentSpace (𝓡 2) p [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v := ev2CLM 0 (v 0) * ev2CLM 1 (v 1) - ev2CLM 1 (v 0) * ev2CLM 0 (v 1)
  map_update_add' m i x y := by
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1), ev2_add] <;>
      ring
  map_update_smul' m i r x := by
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Function.update_self,
        Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
        Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1), ev2_smul] <;>
      ring
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at h; rw [h]; ring
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at h; rw [h]; ring
    · exact absurd rfl hne

def mk2Form (H : Tor2 → ℝ) : DiffForm 2 Tor2 2 := fun p => H p • stdArea2 p

lemma mk2Form_apply (H : Tor2 → ℝ) (p : Tor2) (v : Fin 2 → TangentSpace (𝓡 2) p) :
    mk2Form H p v =
      H p * (ev2CLM 0 (v 0) * ev2CLM 1 (v 1) - ev2CLM 1 (v 0) * ev2CLM 0 (v 1)) := rfl

lemma smooth_mk2Form {H : Tor2 → ℝ} (hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H) :
    IsSmoothForm 2 2 (mk2Form H) := by
  intro Xs hXs
  rw [contMDiff_tor2_iff]
  have h0 := (isSmoothVF_tor2_iff (Xs 0)).mp (hXs 0)
  have h1 := (isSmoothVF_tor2_iff (Xs 1)).mp (hXs 1)
  have hHl := (contMDiff_tor2_iff H).mp hH
  change ContDiff ℝ ∞ (fun u : E2 => (H ∘ proj2) u *
    (ev2CLM 0 (Xs 0 (proj2 u)) * ev2CLM 1 (Xs 1 (proj2 u)) -
     ev2CLM 1 (Xs 0 (proj2 u)) * ev2CLM 0 (Xs 1 (proj2 u))))
  exact hHl.mul ((((ev2CLM 0).contDiff.comp h0).mul ((ev2CLM 1).contDiff.comp h1)).sub
    (((ev2CLM 1).contDiff.comp h0).mul ((ev2CLM 0).contDiff.comp h1)))

lemma twoForm_eq_mk2Form (alpha : DiffForm 2 Tor2 2) :
    alpha = mk2Form (fun p => alpha p ![mk2 1 0, mk2 0 1]) := by
  ext p v
  let A := alpha p
  let e0 : TangentSpace (𝓡 2) p := mk2 1 0
  let e1 : TangentSpace (𝓡 2) p := mk2 0 1
  have hv0 : v 0 = ev2CLM 0 (v 0) • e0 + ev2CLM 1 (v 0) • e1 := by
    apply tv2_ext; intro j
    rw [ev2_add, ev2_smul, ev2_smul]
    fin_cases j <;> simp [e0, e1, ev2CLM_apply, mk2]
  have hv1 : v 1 = ev2CLM 0 (v 1) • e0 + ev2CLM 1 (v 1) • e1 := by
    apply tv2_ext; intro j
    rw [ev2_add, ev2_smul, ev2_smul]
    fin_cases j <;> simp [e0, e1, ev2CLM_apply, mk2]
  have hpair : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  have hexp0 : ∀ (a b : ℝ) (w : TangentSpace (𝓡 2) p),
      A ![a • e0 + b • e1, w] = a * A ![e0, w] + b * A ![e1, w] := by
    intro a b w
    have hu : ∀ z : TangentSpace (𝓡 2) p,
        Function.update (![(0 : TangentSpace (𝓡 2) p), w]) 0 z = ![z, w] :=
      fun z => funext fun i => by fin_cases i <;> rfl
    have h1 := A.map_update_add ![(0 : TangentSpace (𝓡 2) p), w] 0 (a • e0) (b • e1)
    have h2 := A.map_update_smul ![(0 : TangentSpace (𝓡 2) p), w] 0 a e0
    have h3 := A.map_update_smul ![(0 : TangentSpace (𝓡 2) p), w] 0 b e1
    rw [hu, hu, hu] at h1; rw [hu, hu, smul_eq_mul] at h2 h3
    rw [h1, h2, h3]
  have hexp1 : ∀ (z : TangentSpace (𝓡 2) p) (a b : ℝ),
      A ![z, a • e0 + b • e1] = a * A ![z, e0] + b * A ![z, e1] := by
    intro z a b
    have hu : ∀ w : TangentSpace (𝓡 2) p,
        Function.update (![z, (0 : TangentSpace (𝓡 2) p)]) 1 w = ![z, w] :=
      fun w => funext fun i => by fin_cases i <;> rfl
    have h1 := A.map_update_add ![z, (0 : TangentSpace (𝓡 2) p)] 1 (a • e0) (b • e1)
    have h2 := A.map_update_smul ![z, (0 : TangentSpace (𝓡 2) p)] 1 a e0
    have h3 := A.map_update_smul ![z, (0 : TangentSpace (𝓡 2) p)] 1 b e1
    rw [hu, hu, hu] at h1; rw [hu, hu, smul_eq_mul] at h2 h3
    rw [h1, h2, h3]
  have h00 : A ![e0, e0] = 0 := A.map_eq_zero_of_eq ![e0, e0] (i := 0) (j := 1) rfl (by omega)
  have h11 : A ![e1, e1] = 0 := A.map_eq_zero_of_eq ![e1, e1] (i := 0) (j := 1) rfl (by omega)
  have h10 : A ![e1, e0] = -A ![e0, e1] := by
    have hsum : A ![e0 + e1, e0 + e1] = 0 :=
      A.map_eq_zero_of_eq ![e0 + e1, e0 + e1] (i := 0) (j := 1) rfl (by omega)
    have he : e0 + e1 = (1 : ℝ) • e0 + (1 : ℝ) • e1 := by simp
    rw [he, hexp0, hexp1, hexp1, h00, h11] at hsum; linarith
  change A v = mk2Form _ p v
  rw [mk2Form_apply, hpair]
  conv_lhs => rw [hv0, hv1]
  rw [hexp0, hexp1, hexp1, h00, h11, h10]
  dsimp [A, e0, e1]; ring

lemma extDeriv_mk1Form {P Q : Tor2 → ℝ}
    (hP : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P) (hQ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Q) :
    IsExtDeriv 2 1 (mk1Form P Q)
      (mk2Form (fun p => dirDeriv 2 vfX Q p - dirDeriv 2 vfY P p)) := by
  have hPl := (contMDiff_tor2_iff P).mp hP
  have hQl := (contMDiff_tor2_iff Q).mp hQ
  have hdQ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (dirDeriv 2 vfX Q) := by
    rw [contMDiff_tor2_iff]
    have : (dirDeriv 2 vfX Q) ∘ proj2 = fun u => fderiv ℝ (Q ∘ proj2) u (mk2 1 0) :=
      funext fun u => dirDeriv_tor2 vfX hQ u
    rw [this]; exact (hQl.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdP : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (dirDeriv 2 vfY P) := by
    rw [contMDiff_tor2_iff]
    have : (dirDeriv 2 vfY P) ∘ proj2 = fun u => fderiv ℝ (P ∘ proj2) u (mk2 0 1) :=
      funext fun u => dirDeriv_tor2 vfY hP u
    rw [this]; exact (hPl.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨smooth_mk2Form (fun p => (hdQ p).sub (hdP p)), ?_⟩
  intro Xs B hXs hB p
  rcases proj2_surjective p with ⟨u, rfl⟩
  let X0l : E2 → E2 := fun w => Xs 0 (proj2 w)
  let X1l : E2 → E2 := fun w => Xs 1 (proj2 w)
  have hX0l : ContDiff ℝ ∞ X0l := (isSmoothVF_tor2_iff _).mp (hXs 0)
  have hX1l : ContDiff ℝ ∞ X1l := (isSmoothVF_tor2_iff _).mp (hXs 1)
  have hBeq : (B 0 1 (proj2 u) : E2) =
      fderiv ℝ X1l u (X0l u) - fderiv ℝ X0l u (X1l u) := by
    have hstd := lieBracket_tor2 (Xs 0) (Xs 1) (hXs 0) (hXs 1)
    have huq := lieBracket_tor2_unique (hB 0 1) hstd (proj2 u)
    rw [huq]
    have hsh : ∀ (W : VectorField 2 Tor2),
        fderiv ℝ (fun w => (W (proj2 w) : E2)) (tor2Rep (proj2 u)) =
        fderiv ℝ (fun w => (W (proj2 w) : E2)) u := by
      intro W
      rcases (proj2_eq_iff (tor2Rep (proj2 u)) u).mp (proj2_tor2Rep (proj2 u)) with ⟨k₁, k₂, h1, h2⟩
      let d : E2 := mk2 (k₁ * per) (k₂ * per)
      have hwd : tor2Rep (proj2 u) = u + d := by
        ext i; fin_cases i
        · change (tor2Rep (proj2 u)) 0 = u 0 + k₁ * per; linarith
        · change (tor2Rep (proj2 u)) 1 = u 1 + k₂ * per; linarith
      have heq : (fun w : E2 => (W (proj2 (w + d)) : E2)) = fun w => (W (proj2 w) : E2) := by
        funext w
        have hp : proj2 (w + d) = proj2 w := (proj2_eq_iff _ _).mpr
          ⟨k₁, k₂, by change (w 0 + k₁ * per) - w 0 = _; ring,
            by change (w 1 + k₂ * per) - w 1 = _; ring⟩
        rw [hp]
      let Wl : E2 → E2 := fun w => W (proj2 w)
      have hfc : fderiv ℝ (fun w : E2 => Wl (w + d)) u = fderiv ℝ Wl (u + d) :=
        fderiv_comp_add_right d
      rw [hwd, ← hfc, heq]
    change fderiv ℝ X1l _ (X0l u) - fderiv ℝ X0l _ (X1l u) = _
    rw [hsh (Xs 1), hsh (Xs 0)]
  have hrm0 : ∀ q, Fin.removeNth (0 : Fin 2) (fun r => Xs r q) = fun _ => Xs 1 q :=
    fun q => funext fun i => by fin_cases i; rfl
  have hrm1 : ∀ q, Fin.removeNth (1 : Fin 2) (fun r => Xs r q) = fun _ => Xs 0 q :=
    fun q => funext fun i => by fin_cases i; rfl
  have hsm1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => mk1Form P Q q (fun _ => Xs 1 q)) :=
    smooth_mk1Form hP hQ (fun _ => Xs 1) (fun _ => hXs 1)
  have hsm0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => mk1Form P Q q (fun _ => Xs 0 q)) :=
    smooth_mk1Form hP hQ (fun _ => Xs 0) (fun _ => hXs 0)
  have hfilt : (Finset.univ.filter (fun j : Fin 1 => (0 : Fin 1) ≤ j)) = {0} := by
    ext j; fin_cases j; simp
  have hcons : Fin.cons (B 0 1 (proj2 u))
      (Fin.removeNth (0 : Fin 1) (fun _ : Fin 1 => Xs 0 (proj2 u))) =
      fun _ => B 0 1 (proj2 u) := funext fun i => by fin_cases i; rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.isValue, hfilt, Finset.sum_singleton, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_mul, neg_one_mul, add_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    hrm0, hrm1]
  rw [hcons, dirDeriv_tor2 (Xs 0) hsm1 u, dirDeriv_tor2 (Xs 1) hsm0 u,
    mk2Form_apply, dirDeriv_tor2 vfX hQ u, dirDeriv_tor2 vfY hP u]
  have hd_prod : ∀ (Z W : E2 → E2), ContDiff ℝ ∞ Z →
      fderiv ℝ (fun w => (P ∘ proj2) w * (Z w) 0 + (Q ∘ proj2) w * (Z w) 1) u (W u) =
        fderiv ℝ (P ∘ proj2) u (W u) * (Z u) 0 +
        (P ∘ proj2) u * (fderiv ℝ Z u (W u)) 0 +
        fderiv ℝ (Q ∘ proj2) u (W u) * (Z u) 1 +
        (Q ∘ proj2) u * (fderiv ℝ Z u (W u)) 1 := by
    intro Z W hZ
    have hP0 := (hPl.differentiable smooth_ne_zero u).hasFDerivAt
    have hQ0 := (hQl.differentiable smooth_ne_zero u).hasFDerivAt
    have hZ0 := ((ev2CLM 0).hasFDerivAt.comp u (hZ.differentiable smooth_ne_zero u).hasFDerivAt)
    have hZ1 := ((ev2CLM 1).hasFDerivAt.comp u (hZ.differentiable smooth_ne_zero u).hasFDerivAt)
    have hap : fderiv ℝ (fun w => (P ∘ proj2) w * (Z w) 0 + (Q ∘ proj2) w * (Z w) 1) u (W u) =
        ((P ∘ proj2) u * (fderiv ℝ Z u (W u)) 0 + (Z u) 0 * fderiv ℝ (P ∘ proj2) u (W u)) +
        ((Q ∘ proj2) u * (fderiv ℝ Z u (W u)) 1 + (Z u) 1 * fderiv ℝ (Q ∘ proj2) u (W u)) :=
      congrFun (congrArg DFunLike.coe ((hP0.mul hZ0).add (hQ0.mul hZ1)).fderiv) (W u)
    rw [hap]; ring
  have h1 : fderiv ℝ ((fun q => mk1Form P Q q (fun _ => Xs 1 q)) ∘ proj2) u (Xs 0 (proj2 u)) = _ :=
    hd_prod X1l X0l hX1l
  have h2 : fderiv ℝ ((fun q => mk1Form P Q q (fun _ => Xs 0 q)) ∘ proj2) u (Xs 1 (proj2 u)) = _ :=
    hd_prod X0l X1l hX0l
  have hb : mk1Form P Q (proj2 u) (fun _ => B 0 1 (proj2 u)) =
      (P ∘ proj2) u * ev2CLM 0 (B 0 1 (proj2 u)) + (Q ∘ proj2) u * ev2CLM 1 (B 0 1 (proj2 u)) :=
    rfl
  have hB0 : ev2CLM 0 (B 0 1 (proj2 u)) =
      (fderiv ℝ X1l u (X0l u)) 0 - (fderiv ℝ X0l u (X1l u)) 0 := by
    have := congrArg (ev2CLM 0) hBeq; simpa [ev2CLM_apply] using this
  have hB1 : ev2CLM 1 (B 0 1 (proj2 u)) =
      (fderiv ℝ X1l u (X0l u)) 1 - (fderiv ℝ X0l u (X1l u)) 1 := by
    have := congrArg (ev2CLM 1) hBeq; simpa [ev2CLM_apply] using this
  have hev0 : ∀ i, ev2CLM i (Xs 0 (proj2 u)) = (X0l u) i := fun _ => rfl
  have hev1 : ∀ i, ev2CLM i (Xs 1 (proj2 u)) = (X1l u) i := fun _ => rfl
  rw [h1, h2, hb, hB0, hB1, hev0 0, hev0 1, hev1 0, hev1 1,
    fderiv_tor2_apply hPl u (X0l u), fderiv_tor2_apply hPl u (X1l u),
    fderiv_tor2_apply hQl u (X0l u), fderiv_tor2_apply hQl u (X1l u)]
  dsimp only [vfX, vfY]; ring

lemma betti1_tor2 : HasBettiNumber 2 Tor2 1 2 := by
  let dxF : DiffForm 2 Tor2 1 := mk1Form (fun _ => 1) (fun _ => 0)
  let dyF : DiffForm 2 Tor2 1 := mk1Form (fun _ => 0) (fun _ => 1)
  have hcl_const : ∀ a b : ℝ, IsClosedForm 2 1 (mk1Form (fun _ => a) (fun _ => b)) := by
    intro a b
    refine ⟨smooth_mk1Form contMDiff_const contMDiff_const, ?_⟩
    have hd := extDeriv_mk1Form (P := fun _ : Tor2 => a) (Q := fun _ : Tor2 => b)
      contMDiff_const contMDiff_const
    have h0 : mk2Form (fun p => dirDeriv 2 vfX (fun _ => b) p - dirDeriv 2 vfY (fun _ => a) p) =
        (0 : DiffForm 2 Tor2 2) := by
      ext p v; rw [mk2Form_apply]
      rcases proj2_surjective p with ⟨u, rfl⟩
      rw [dirDeriv_tor2 vfX contMDiff_const u, dirDeriv_tor2 vfY contMDiff_const u]
      have hcb : ((fun _ : Tor2 => b) ∘ proj2) = Function.const E2 b := rfl
      have hca : ((fun _ : Tor2 => a) ∘ proj2) = Function.const E2 a := rfl
      rw [hcb, hca, fderiv_const, fderiv_const]
      change ((0 : ℝ) - 0) * _ = 0; ring
    rwa [h0] at hd
  let basis : Fin 2 → DiffForm 2 Tor2 1 := ![dxF, dyF]
  refine ⟨basis, fun i => by fin_cases i; exacts [hcl_const 1 0, hcl_const 0 1], ?_, ?_⟩
  · intro c ⟨_, η, hη_sm, _, hη_d⟩ i
    let f : Tor2 → ℝ := fun p => η p Fin.elim0
    have hf_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
      convert hη_sm (fun i => i.elim0) (fun i => i.elim0) using 1
      funext p; exact congrArg (η p) (funext fun i => i.elim0)
    have hF : ContDiff ℝ ∞ (f ∘ proj2) := (contMDiff_tor2_iff f).mp hf_sm
    have hperx : (f ∘ proj2) (mk2 per 0) = (f ∘ proj2) (mk2 0 0) :=
      congrArg f ((proj2_eq_iff _ _).mpr ⟨1, 0, by simp [mk2], by simp [mk2]⟩)
    have hpery : (f ∘ proj2) (mk2 0 per) = (f ∘ proj2) (mk2 0 0) :=
      congrArg f ((proj2_eq_iff _ _).mpr ⟨0, 1, by simp [mk2], by simp [mk2]⟩)
    fin_cases i
    · have hdx : ∀ t : ℝ, HasDerivAt (fun x => (f ∘ proj2) (mk2 x 0)) (c 0) t := fun t => by
        have hd : DifferentiableAt ℝ (fun x => (f ∘ proj2) (mk2 x 0)) t :=
          (hF.comp (contDiff_mk2 contDiff_id contDiff_const)).differentiable smooth_ne_zero t
        have hv : deriv (fun x => (f ∘ proj2) (mk2 x 0)) t = c 0 := by
          have hdd := dirDeriv_tor2 vfX hf_sm (mk2 t 0); dsimp only [vfX] at hdd
          rw [← (fderiv_mk2_dir hF t 0).1, ← hdd,
            ← hη_d vfX smooth_vfX (proj2 (mk2 t 0)), Fin.sum_univ_two]
          change c 0 * (1 * 1 + 0 * 0) + c 1 * (0 * 1 + 1 * 0) = c 0; ring
        exact hv ▸ hd.hasDerivAt
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdx t)
        (continuous_const.intervalIntegrable 0 per)
      rw [hperx, sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      exact (mul_eq_zero.mp hint).resolve_left per_pos.ne'
    · have hdy : ∀ s : ℝ, HasDerivAt (fun y => (f ∘ proj2) (mk2 0 y)) (c 1) s := fun s => by
        have hd : DifferentiableAt ℝ (fun y => (f ∘ proj2) (mk2 0 y)) s :=
          (hF.comp (contDiff_mk2 contDiff_const contDiff_id)).differentiable smooth_ne_zero s
        have hv : deriv (fun y => (f ∘ proj2) (mk2 0 y)) s = c 1 := by
          have hdd := dirDeriv_tor2 vfY hf_sm (mk2 0 s); dsimp only [vfY] at hdd
          rw [← (fderiv_mk2_dir hF 0 s).2, ← hdd,
            ← hη_d vfY smooth_vfY (proj2 (mk2 0 s)), Fin.sum_univ_two]
          change c 0 * (1 * 0 + 0 * 1) + c 1 * (0 * 0 + 1 * 1) = c 1; ring
        exact hv ▸ hd.hasDerivAt
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdy s)
        (continuous_const.intervalIntegrable 0 per)
      rw [hpery, sub_self, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      exact (mul_eq_zero.mp hint).resolve_left per_pos.ne'
  · intro alpha ⟨ha_sm, _, ha_d⟩
    let P : Tor2 → ℝ := fun p => alpha p (fun _ => vfX p)
    let Q : Tor2 → ℝ := fun p => alpha p (fun _ => vfY p)
    have hP_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P := ha_sm (fun _ => vfX) (fun _ => smooth_vfX)
    have hQ_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Q := ha_sm (fun _ => vfY) (fun _ => smooth_vfY)
    have hPl : ContDiff ℝ ∞ (P ∘ proj2) := (contMDiff_tor2_iff P).mp hP_sm
    have hQl : ContDiff ℝ ∞ (Q ∘ proj2) := (contMDiff_tor2_iff Q).mp hQ_sm
    have hclosed : ∀ x y : ℝ,
        deriv (fun t => Q (proj2 (mk2 t y))) x = deriv (fun s => P (proj2 (mk2 x s))) y := by
      intro x y
      have hd := (extDeriv_mk1Form hP_sm hQ_sm).2 ![vfX, vfY] (fun _ _ _ => (0 : E2))
        (fun a => by fin_cases a; exacts [smooth_vfX, smooth_vfY])
        (fun a b => by fin_cases a <;> fin_cases b <;> exact lieBracket_const_zero _ _)
        (proj2 (mk2 x y))
      rw [← oneForm_eq_mk1Form alpha] at hd
      have h0 := ha_d ![vfX, vfY] (fun _ _ _ => (0 : E2))
        (fun a => by fin_cases a; exacts [smooth_vfX, smooth_vfY])
        (fun a b => by fin_cases a <;> fin_cases b <;> exact lieBracket_const_zero _ _)
        (proj2 (mk2 x y))
      have heq := hd.trans h0.symm
      rw [mk2Form_apply] at heq
      change (dirDeriv 2 vfX Q (proj2 (mk2 x y)) - dirDeriv 2 vfY P (proj2 (mk2 x y))) *
        ((1 : ℝ) * 1 - 0 * 0) = 0 at heq
      rw [dirDeriv_tor2 vfX hQ_sm (mk2 x y), dirDeriv_tor2 vfY hP_sm (mk2 x y)] at heq
      dsimp only [vfX, vfY] at heq
      rw [(fderiv_mk2_dir hQl x y).1, (fderiv_mk2_dir hPl x y).2] at heq
      change (deriv (fun t => Q (proj2 (mk2 t y))) x -
        deriv (fun s => P (proj2 (mk2 x s))) y) * (1 * 1 - 0 * 0) = 0 at heq
      linarith
    let Pr : ℝ → ℝ → ℝ := fun x y => P (proj2 (mk2 x y))
    let Qr : ℝ → ℝ → ℝ := fun x y => Q (proj2 (mk2 x y))
    have hPr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Pr z.1 z.2) := hPl.comp mk2CLM.contDiff
    have hQr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Qr z.1 z.2) := hQl.comp mk2CLM.contDiff
    let c0 : ℝ := per⁻¹ * ∫ t in (0 : ℝ)..per, Pr t 0
    let c1 : ℝ := per⁻¹ * ∫ s in (0 : ℝ)..per, Qr 0 s
    let P0 : ℝ → ℝ → ℝ := fun x y => Pr x y - c0
    let Q0 : ℝ → ℝ → ℝ := fun x y => Qr x y - c1
    have hmk_px : ∀ x y, proj2 (mk2 (x + per) y) = proj2 (mk2 x y) := fun x y =>
      (proj2_eq_iff _ _).mpr ⟨1, 0, by simp [mk2], by simp [mk2]⟩
    have hmk_py : ∀ x y, proj2 (mk2 x (y + per)) = proj2 (mk2 x y) := fun x y =>
      (proj2_eq_iff _ _).mpr ⟨0, 1, by simp [mk2], by simp [mk2]⟩
    have hP0_per1 : ∀ x y, P0 (x + per) y = P0 x y := fun x y => by simp only [P0, Pr, hmk_px]
    have hP0_per2 : ∀ x y, P0 x (y + per) = P0 x y := fun x y => by simp only [P0, Pr, hmk_py]
    have hQ0_per1 : ∀ x y, Q0 (x + per) y = Q0 x y := fun x y => by simp only [Q0, Qr, hmk_px]
    have hQ0_per2 : ∀ x y, Q0 x (y + per) = Q0 x y := fun x y => by simp only [Q0, Qr, hmk_py]
    have hP0_int : ∫ t in (0 : ℝ)..per, P0 t 0 = 0 := by
      have hi : IntervalIntegrable (fun t => Pr t 0) volume 0 per :=
        (hPr_sm.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 per
      dsimp only [P0]
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [c0]
      rw [← mul_assoc, mul_inv_cancel₀ per_pos.ne', one_mul, sub_self]
    have hQ0_int : ∫ s in (0 : ℝ)..per, Q0 0 s = 0 := by
      have hi : IntervalIntegrable (fun s => Qr 0 s) volume 0 per :=
        (hQr_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 per
      dsimp only [Q0]
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [c1]
      rw [← mul_assoc, mul_inv_cancel₀ per_pos.ne', one_mul, sub_self]
    let G : ℝ → ℝ → ℝ := fun x y =>
      (∫ t in (0 : ℝ)..x, P0 t 0) + (∫ s in (0 : ℝ)..y, Q0 x s)
    have hG_dy : ∀ x y, HasDerivAt (fun s => G x s) (Q0 x y) y := fun x y => by
      have hc : Continuous (fun s => Q0 x s) :=
        (hQr_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
      exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _
    have hG_dx : ∀ x y, HasDerivAt (fun t => G t y) (P0 x y) x := fun x y => by
      have hcP : Continuous (fun t => P0 t 0) :=
        (hPr_sm.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
      have hd1 : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, P0 u 0) (P0 x 0) x :=
        intervalIntegral.integral_hasDerivAt_right (hcP.intervalIntegrable 0 x)
          (hcP.stronglyMeasurableAtFilter volume (𝓝 x)) hcP.continuousAt
      let dQ : ℝ → ℝ → ℝ := fun t s => deriv (fun u => Qr u s) t
      have hdQ_cont : Continuous (fun z : ℝ × ℝ => dQ z.1 z.2) := by
        have heq : (fun z : ℝ × ℝ => dQ z.1 z.2) =
            fun z : ℝ × ℝ => fderiv ℝ (fun w : ℝ × ℝ => Qr w.1 w.2) z (1, 0) := by
          ext ⟨t, s⟩
          have hd := (hQr_sm.differentiable smooth_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
          exact hd.deriv
        rw [heq]; exact ((hQr_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
      let K : Set (ℝ × ℝ) := Set.Icc (x - 1) (x + 1) ×ˢ Set.uIcc 0 y
      rcases isCompact_Icc.prod isCompact_uIcc |>.exists_bound_of_continuousOn hdQ_cont.continuousOn
        with ⟨M, hM⟩
      have hd2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..y, Q0 t s)
          (∫ s in (0 : ℝ)..y, dQ x s) x := by
        refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (s := Set.Icc (x - 1) (x + 1)) (bound := fun _ => M)
          (Icc_mem_nhds (by linarith) (by linarith))
          (Filter.Eventually.of_forall fun t =>
            ((hQr_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub
              continuous_const).aestronglyMeasurable)
          (((hQr_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub
            continuous_const).intervalIntegrable 0 y)
          (hdQ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun s hs t ht =>
            hM (t, s) ⟨ht, Set.uIoc_subset_uIcc hs⟩)
          intervalIntegrable_const
          (Filter.Eventually.of_forall fun s _ t _ => by
            have hd : HasDerivAt (fun u => Qr u s) (dQ t s) t :=
              ((hQr_sm.comp (contDiff_id.prodMk contDiff_const)).differentiable
                smooth_ne_zero t).hasDerivAt
            exact hd.sub_const c1)).2
      have hftc : ∫ s in (0 : ℝ)..y, dQ x s = P0 x y - P0 x 0 := by
        have hcongr : ∀ s : ℝ, dQ x s = deriv (fun v => Pr x v) s := fun s => hclosed x s
        simp_rw [hcongr]
        have hdP_s : ∀ s : ℝ, HasDerivAt (fun v => P0 x v) (deriv (fun v => Pr x v) s) s :=
          fun s => ((hPr_sm.comp (contDiff_const.prodMk contDiff_id)).differentiable
            smooth_ne_zero s).hasDerivAt.sub_const c0
        have hc_dP : Continuous (fun s => deriv (fun v => Pr x v) s) := by
          simp_rw [← hcongr]; exact hdQ_cont.comp (continuous_const.prodMk continuous_id)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdP_s s)
          (hc_dP.intervalIntegrable 0 y)
      rw [hftc] at hd2
      exact (hd1.add hd2).congr_deriv (by ring)
    have hG_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => G z.1 z.2) :=
      contDiff_of_partials (hPr_sm.sub contDiff_const) (hQr_sm.sub contDiff_const) hG_dx hG_dy
    have hG_per1 : ∀ x y, G (x + per) y = G x y := fun x y => by
      have h1 : (∫ t in (0 : ℝ)..(x + per), P0 t 0) = ∫ t in (0 : ℝ)..x, P0 t 0 := by
        have hp : Function.Periodic (fun t => P0 t 0) per := fun t => hP0_per1 t 0
        have hc : Continuous (fun t => P0 t 0) :=
          (hPr_sm.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
          (hc.intervalIntegrable x (x + per))]
        have hsh := hp.intervalIntegral_add_eq x 0
        rw [zero_add] at hsh; rw [hsh, hP0_int, add_zero]
      simp only [G, h1, hQ0_per1]
    have hG_per2 : ∀ x y, G x (y + per) = G x y := fun x y => by
      have hconst : G x (y + per) - G x y = G 0 (y + per) - G 0 y :=
        is_const_of_deriv_eq_zero
          (fun t => ((hG_dx t (y + per)).sub (hG_dx t y)).differentiableAt)
          (fun t => by rw [((hG_dx t (y + per)).sub (hG_dx t y)).deriv, hP0_per2, sub_self])
          x 0
      have h0 : G 0 (y + per) - G 0 y = 0 := by
        have hp : Function.Periodic (fun s => Q0 0 s) per := fun s => hQ0_per2 0 s
        have hc : Continuous (fun s => Q0 0 s) :=
          (hQr_sm.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
        simp only [G, intervalIntegral.integral_same, zero_add]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
          (hc.intervalIntegrable y (y + per))]
        have hsh := hp.intervalIntegral_add_eq y 0
        rw [zero_add] at hsh; rw [hsh, hQ0_int, add_zero, sub_self]
      linarith
    rcases biperiodic_lift G hG_sm hG_per1 hG_per2 with ⟨g0, hg0, hg0_sm⟩
    let c : Fin 2 → ℝ := ![c0, c1]
    have hdiff_sm : IsSmoothForm 2 1 (alpha - ∑ i, c i • basis i) := by
      intro Xs hXs
      simp only [Pi.sub_apply, AlternatingMap.sub_apply, Fin.sum_univ_two]
      exact fun p => (ha_sm Xs hXs p).sub
        (((contMDiff_const.mul (smooth_mk1Form contMDiff_const contMDiff_const Xs hXs)) p).add
          ((contMDiff_const.mul (smooth_mk1Form contMDiff_const contMDiff_const Xs hXs)) p))
    refine ⟨c, hdiff_sm, fun p => AlternatingMap.constOfIsEmpty ℝ E2 (Fin 0) (g0 p),
      fun _ _ => hg0_sm, hdiff_sm, ?_⟩
    intro X hX p
    rcases proj2_surjective p with ⟨u, rfl⟩
    change (alpha - ∑ i, c i • basis i) (proj2 u) (fun _ => X (proj2 u)) =
      dirDeriv 2 X g0 (proj2 u)
    have hg0l := (contMDiff_tor2_iff g0).mp hg0_sm
    have hf1 : fderiv ℝ (g0 ∘ proj2) u (mk2 1 0) =
        deriv (fun t => (g0 ∘ proj2) (mk2 t (u 1))) (u 0) := by
      simpa only [e2_eta u] using (fderiv_mk2_dir hg0l (u 0) (u 1)).1
    have hf2 : fderiv ℝ (g0 ∘ proj2) u (mk2 0 1) =
        deriv (fun s => (g0 ∘ proj2) (mk2 (u 0) s)) (u 1) := by
      simpa only [e2_eta u] using (fderiv_mk2_dir hg0l (u 0) (u 1)).2
    rw [dirDeriv_tor2 X hg0_sm u, fderiv_tor2_apply hg0l u (X (proj2 u)), hf1, hf2]
    have hgx : (fun t => (g0 ∘ proj2) (mk2 t (u 1))) = fun t => G t (u 1) :=
      funext fun t => hg0 t (u 1)
    have hgy : (fun s => (g0 ∘ proj2) (mk2 (u 0) s)) = fun s => G (u 0) s :=
      funext fun s => hg0 (u 0) s
    rw [hgx, hgy, (hG_dx (u 0) (u 1)).deriv, (hG_dy (u 0) (u 1)).deriv]
    let x0 : ℝ := ev2CLM 0 (X (proj2 u))
    let x1 : ℝ := ev2CLM 1 (X (proj2 u))
    have h1f : alpha (proj2 u) (fun _ => X (proj2 u)) = P (proj2 u) * x0 + Q (proj2 u) * x1 :=
      congrArg (fun a : DiffForm 2 Tor2 1 => a (proj2 u) (fun _ => X (proj2 u)))
        (oneForm_eq_mk1Form alpha)
    have hsum2 : (∑ i : Fin 2, c i • basis i) (proj2 u) (fun _ => X (proj2 u)) =
        c0 * (1 * x0 + 0 * x1) + c1 * (0 * x0 + 1 * x1) := by
      rw [Fin.sum_univ_two]; rfl
    change alpha (proj2 u) (fun _ => X (proj2 u)) -
      (∑ i : Fin 2, c i • basis i) (proj2 u) (fun _ => X (proj2 u)) =
      x0 * P0 (u 0) (u 1) + x1 * Q0 (u 0) (u 1)
    rw [h1f, hsum2]
    dsimp only [P0, Q0, Pr, Qr]
    rw [e2_eta u]; ring

lemma threeForm_tor2_eq_zero (alpha : DiffForm 2 Tor2 3) : alpha = 0 := by
  ext p v
  let b : Fin 2 → TangentSpace (𝓡 2) p := ![mk2 1 0, mk2 0 1]
  have hdecomp : ∀ i : Fin 3, v i = ev2CLM 0 (v i) • b 0 + ev2CLM 1 (v i) • b 1 := fun i => by
    apply tv2_ext; intro j
    rw [ev2_add, ev2_smul, ev2_smul]
    fin_cases j <;> simp [b, ev2CLM_apply, mk2]
  have hsum : v = fun i : Fin 3 => ∑ s : Fin 2, ev2CLM s (v i) • b s := by
    funext i; rw [Fin.sum_univ_two]; exact hdecomp i
  conv_lhs => rw [hsum]
  change (alpha p).toMultilinearMap (fun i : Fin 3 => ∑ s : Fin 2, ev2CLM s (v i) • b s) = 0
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun f _ => ?_
  have hsm : (alpha p) (fun i => ev2CLM (f i) (v i) • b (f i)) =
      (∏ i : Fin 3, ev2CLM (f i) (v i)) * (alpha p) (fun i => b (f i)) :=
    (alpha p).map_smul_univ (fun i => ev2CLM (f i) (v i)) (fun i => b (f i))
  change (alpha p) (fun i => ev2CLM (f i) (v i) • b (f i)) = 0
  rw [hsm]
  obtain ⟨i, j, hij, hfij⟩ : ∃ i j : Fin 3, i ≠ j ∧ f i = f j :=
    Fintype.exists_ne_map_eq_of_card_lt f (by norm_num)
  rw [(alpha p).map_eq_zero_of_eq (fun r => b (f r)) (congrArg b hfij) hij, mul_zero]

lemma cartan2_alg (h gx gy x0 y0 x1 y1 x2 y2
    d10x d10y d20x d20y d01x d01y d21x d21y d02x d02y d12x d12y : ℝ) :
    (0 : ℝ) =
      (-1 : ℝ) ^ 0 *
        ((x0 * gx + y0 * gy) * (x1 * y2 - y1 * x2) +
          h * (d10x * y2 + x1 * d20y - d10y * x2 - y1 * d20x)) +
      (-1 : ℝ) ^ 1 *
        ((x1 * gx + y1 * gy) * (x0 * y2 - y0 * x2) +
          h * (d01x * y2 + x0 * d21y - d01y * x2 - y0 * d21x)) +
      (-1 : ℝ) ^ 2 *
        ((x2 * gx + y2 * gy) * (x0 * y1 - y0 * x1) +
          h * (d02x * y1 + x0 * d12y - d02y * x1 - y0 * d12x)) +
      (((-1 : ℝ) ^ (0 + 0 + 1) *
          (h * ((d10x - d01x) * y2 - (d10y - d01y) * x2)) +
        (-1 : ℝ) ^ (0 + 1 + 1) *
          (h * ((d20x - d02x) * y1 - (d20y - d02y) * x1))) +
        (-1 : ℝ) ^ (1 + 1 + 1) *
          (h * ((d21x - d12x) * y0 - (d21y - d12y) * x0))) := by
  ring

lemma smooth2Form_isClosed (alpha : DiffForm 2 Tor2 2) (ha : IsSmoothForm 2 2 alpha) :
    IsClosedForm 2 2 alpha := by
  refine ⟨ha, fun _ _ => contMDiff_const, fun Xs B hXs hB p => ?_⟩
  let dA : DiffForm 2 Tor2 3 := fun q =>
    AlternatingMap.mk
      { toFun := fun _ => 0
        map_update_add' := fun _ _ _ _ => by simp
        map_update_smul' := fun _ _ _ _ => by simp }
      (fun _ _ _ _ _ => rfl)
  rcases proj2_surjective p with ⟨u, rfl⟩
  rw [twoForm_eq_mk2Form alpha]
  let H : Tor2 → ℝ := fun q => alpha q ![mk2 1 0, mk2 0 1]
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := by
    convert ha ![vfX, vfY] (fun i => by fin_cases i; exacts [smooth_vfX, smooth_vfY]) using 1
    funext q; exact congrArg (alpha q) (funext fun i => by fin_cases i <;> rfl)
  have hHl : ContDiff ℝ ∞ (H ∘ proj2) := (contMDiff_tor2_iff H).mp hH
  let Xl : Fin 3 → E2 → E2 := fun a w => Xs a (proj2 w)
  have hXl : ∀ a, ContDiff ℝ ∞ (Xl a) := fun a => (isSmoothVF_tor2_iff _).mp (hXs a)
  have hBeq : ∀ a b : Fin 3, (B a b (proj2 u) : E2) =
      fderiv ℝ (Xl b) u (Xl a u) - fderiv ℝ (Xl a) u (Xl b u) := by
    intro a b
    rw [lieBracket_tor2_unique (hB a b) (lieBracket_tor2 (Xs a) (Xs b) (hXs a) (hXs b)) (proj2 u)]
    have hsh : ∀ c : Fin 3, fderiv ℝ (Xl c) (tor2Rep (proj2 u)) = fderiv ℝ (Xl c) u := by
      intro c
      rcases (proj2_eq_iff (tor2Rep (proj2 u)) u).mp (proj2_tor2Rep (proj2 u)) with ⟨k₁, k₂, h1, h2⟩
      let d : E2 := mk2 (k₁ * per) (k₂ * per)
      have hwd : tor2Rep (proj2 u) = u + d := by
        ext i; fin_cases i
        · change (tor2Rep (proj2 u)) 0 = u 0 + k₁ * per; linarith
        · change (tor2Rep (proj2 u)) 1 = u 1 + k₂ * per; linarith
      have heq : (fun w : E2 => Xl c (w + d)) = Xl c := by
        funext w; dsimp only [Xl]
        have hp : proj2 (w + d) = proj2 w := (proj2_eq_iff _ _).mpr
          ⟨k₁, k₂, by change (w 0 + k₁ * per) - w 0 = _; ring,
            by change (w 1 + k₂ * per) - w 1 = _; ring⟩
        rw [hp]
      have hfc : fderiv ℝ (fun w : E2 => Xl c (w + d)) u =
          fderiv ℝ (Xl c) (u + d) := fderiv_comp_add_right d
      rw [hwd, ← hfc, heq]
    change fderiv ℝ (Xl b) _ (Xl a u) - fderiv ℝ (Xl a) _ (Xl b u) = _
    rw [hsh b, hsh a]
  have hterm : ∀ (a b c : Fin 3),
      dirDeriv 2 (Xs a) (fun q => mk2Form H q ![Xs b q, Xs c q]) (proj2 u) =
        fderiv ℝ (H ∘ proj2) u (Xl a u) *
          ((Xl b u) 0 * (Xl c u) 1 - (Xl b u) 1 * (Xl c u) 0) +
        (H ∘ proj2) u *
          ((fderiv ℝ (Xl b) u (Xl a u)) 0 * (Xl c u) 1 +
           (Xl b u) 0 * (fderiv ℝ (Xl c) u (Xl a u)) 1 -
           (fderiv ℝ (Xl b) u (Xl a u)) 1 * (Xl c u) 0 -
           (Xl b u) 1 * (fderiv ℝ (Xl c) u (Xl a u)) 0) := by
    intro a b c
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => mk2Form H q ![Xs b q, Xs c q]) := by
      convert smooth_mk2Form hH ![Xs b, Xs c] (fun i => by fin_cases i; exacts [hXs b, hXs c])
        using 1
      funext q; exact congrArg (mk2Form H q) (funext fun i => by fin_cases i <;> rfl)
    rw [dirDeriv_tor2 (Xs a) hsm u]
    have hdH := (hHl.differentiable smooth_ne_zero u).hasFDerivAt
    have hb0 := (ev2CLM 0).hasFDerivAt.comp u ((hXl b).differentiable smooth_ne_zero u).hasFDerivAt
    have hb1 := (ev2CLM 1).hasFDerivAt.comp u ((hXl b).differentiable smooth_ne_zero u).hasFDerivAt
    have hc0 := (ev2CLM 0).hasFDerivAt.comp u ((hXl c).differentiable smooth_ne_zero u).hasFDerivAt
    have hc1 := (ev2CLM 1).hasFDerivAt.comp u ((hXl c).differentiable smooth_ne_zero u).hasFDerivAt
    have htot := hdH.mul ((hb0.mul hc1).sub (hb1.mul hc0))
    have hap : fderiv ℝ ((fun q => mk2Form H q ![Xs b q, Xs c q]) ∘ proj2) u (Xl a u) =
        (H ∘ proj2) u *
          (((Xl b u) 0 * (fderiv ℝ (Xl c) u (Xl a u)) 1 +
            (Xl c u) 1 * (fderiv ℝ (Xl b) u (Xl a u)) 0) -
           ((Xl b u) 1 * (fderiv ℝ (Xl c) u (Xl a u)) 0 +
            (Xl c u) 0 * (fderiv ℝ (Xl b) u (Xl a u)) 1)) +
        ((Xl b u) 0 * (Xl c u) 1 - (Xl b u) 1 * (Xl c u) 0) *
          fderiv ℝ (H ∘ proj2) u (Xl a u) :=
      congrFun (congrArg DFunLike.coe htot.fderiv) (Xl a u)
    rw [hap]; ring
  have hr0 : ∀ q, Fin.removeNth (0 : Fin 3) (fun r => Xs r q) = ![Xs 1 q, Xs 2 q] :=
    fun _ => funext fun i => by fin_cases i <;> rfl
  have hr1 : ∀ q, Fin.removeNth (1 : Fin 3) (fun r => Xs r q) = ![Xs 0 q, Xs 2 q] :=
    fun _ => funext fun i => by fin_cases i <;> rfl
  have hr2 : ∀ q, Fin.removeNth (2 : Fin 3) (fun r => Xs r q) = ![Xs 0 q, Xs 1 q] :=
    fun _ => funext fun i => by fin_cases i <;> rfl
  have hf0 : (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) ≤ j)) = {0, 1} := by
    ext j; fin_cases j <;> simp
  have hf1 : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j)) = {1} := by
    ext j; fin_cases j <;> simp
  have hc00 : Fin.cons (B 0 1 (proj2 u))
      (Fin.removeNth (0 : Fin 2) ![Xs 0 (proj2 u), Xs 2 (proj2 u)]) =
      ![B 0 1 (proj2 u), Xs 2 (proj2 u)] := funext fun i => by fin_cases i <;> rfl
  have hc01 : Fin.cons (B 0 2 (proj2 u))
      (Fin.removeNth (0 : Fin 2) ![Xs 0 (proj2 u), Xs 1 (proj2 u)]) =
      ![B 0 2 (proj2 u), Xs 1 (proj2 u)] := funext fun i => by fin_cases i <;> rfl
  have hc11 : Fin.cons (B 1 2 (proj2 u))
      (Fin.removeNth (1 : Fin 2) ![Xs 0 (proj2 u), Xs 1 (proj2 u)]) =
      ![B 1 2 (proj2 u), Xs 0 (proj2 u)] := funext fun i => by fin_cases i <;> rfl
  change (0 : ℝ) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.isValue, hf0, hf1, Finset.sum_pair (by omega : (0 : Fin 2) ≠ 1),
    Finset.sum_singleton, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hr0, hr1, hr2]
  rw [hc00, hc01, hc11]
  have ht0 := hterm 0 1 2; have ht1 := hterm 1 0 2; have ht2 := hterm 2 0 1
  dsimp only [H] at ht0 ht1 ht2 ⊢
  rw [ht0, ht1, ht2]
  rw [mk2Form_apply, mk2Form_apply, mk2Form_apply]
  have hBc : ∀ (a b : Fin 3) (i : Fin 2), ev2CLM i (B a b (proj2 u)) =
      (fderiv ℝ (Xl b) u (Xl a u)) i - (fderiv ℝ (Xl a) u (Xl b u)) i := fun a b i => by
    have := congrArg (ev2CLM i) (hBeq a b); simpa [ev2CLM_apply] using this
  have hevX : ∀ (a : Fin 3) (i : Fin 2), ev2CLM i (Xs a (proj2 u)) = (Xl a u) i := fun _ _ => rfl
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hBc 0 1 0, hBc 0 1 1, hBc 0 2 0, hBc 0 2 1, hBc 1 2 0, hBc 1 2 1,
    hevX 0 0, hevX 0 1, hevX 1 0, hevX 1 1, hevX 2 0, hevX 2 1,
    fderiv_tor2_apply hHl u (Xl 0 u), fderiv_tor2_apply hHl u (Xl 1 u),
    fderiv_tor2_apply hHl u (Xl 2 u)]
  exact cartan2_alg ((H ∘ proj2) u)
    (fderiv ℝ (H ∘ proj2) u (mk2 1 0)) (fderiv ℝ (H ∘ proj2) u (mk2 0 1))
    ((Xl 0 u) 0) ((Xl 0 u) 1) ((Xl 1 u) 0) ((Xl 1 u) 1) ((Xl 2 u) 0) ((Xl 2 u) 1)
    ((fderiv ℝ (Xl 1) u (Xl 0 u)) 0) ((fderiv ℝ (Xl 1) u (Xl 0 u)) 1)
    ((fderiv ℝ (Xl 2) u (Xl 0 u)) 0) ((fderiv ℝ (Xl 2) u (Xl 0 u)) 1)
    ((fderiv ℝ (Xl 0) u (Xl 1 u)) 0) ((fderiv ℝ (Xl 0) u (Xl 1 u)) 1)
    ((fderiv ℝ (Xl 2) u (Xl 1 u)) 0) ((fderiv ℝ (Xl 2) u (Xl 1 u)) 1)
    ((fderiv ℝ (Xl 0) u (Xl 2 u)) 0) ((fderiv ℝ (Xl 0) u (Xl 2 u)) 1)
    ((fderiv ℝ (Xl 1) u (Xl 2 u)) 0) ((fderiv ℝ (Xl 1) u (Xl 2 u)) 1)

lemma betti2_tor2 : HasBettiNumber 2 Tor2 2 1 := by
  let volF : DiffForm 2 Tor2 2 := mk2Form (fun _ => 1)
  have hcl : IsClosedForm 2 2 volF := smooth2Form_isClosed volF (smooth_mk2Form contMDiff_const)
  refine ⟨fun _ => volF, fun _ => hcl, ?_, ?_⟩
  · intro c ⟨_, η, hη_sm, hη_d⟩ i; fin_cases i
    let P : Tor2 → ℝ := fun p => η p (fun _ => vfX p)
    let Q : Tor2 → ℝ := fun p => η p (fun _ => vfY p)
    have hP_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ P := hη_sm (fun _ => vfX) (fun _ => smooth_vfX)
    have hQ_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ Q := hη_sm (fun _ => vfY) (fun _ => smooth_vfY)
    have hPl : ContDiff ℝ ∞ (P ∘ proj2) := (contMDiff_tor2_iff P).mp hP_sm
    have hQl : ContDiff ℝ ∞ (Q ∘ proj2) := (contMDiff_tor2_iff Q).mp hQ_sm
    have hceq : ∀ x y : ℝ, c 0 =
        deriv (fun t => Q (proj2 (mk2 t y))) x - deriv (fun s => P (proj2 (mk2 x s))) y := by
      intro x y
      have h1 := hη_d.2 ![vfX, vfY] (fun _ _ _ => (0 : E2))
        (fun a => by fin_cases a; exacts [smooth_vfX, smooth_vfY])
        (fun a b => by fin_cases a <;> fin_cases b <;> exact lieBracket_const_zero _ _)
        (proj2 (mk2 x y))
      have h2 := (extDeriv_mk1Form hP_sm hQ_sm).2 ![vfX, vfY] (fun _ _ _ => (0 : E2))
        (fun a => by fin_cases a; exacts [smooth_vfX, smooth_vfY])
        (fun a b => by fin_cases a <;> fin_cases b <;> exact lieBracket_const_zero _ _)
        (proj2 (mk2 x y))
      rw [← oneForm_eq_mk1Form η] at h2
      have h3 := h1.trans h2.symm
      rw [Fin.sum_univ_one] at h3
      have h3' : c 0 = dirDeriv 2 vfX Q (proj2 (mk2 x y)) -
          dirDeriv 2 vfY P (proj2 (mk2 x y)) := by
        have hl : ((c 0 • volF) (proj2 (mk2 x y)))
            (fun a => ![vfX, vfY] a (proj2 (mk2 x y))) = c 0 * (1 * (1 * 1 - 0 * 0)) := rfl
        have hr : mk2Form (fun p => dirDeriv 2 vfX Q p - dirDeriv 2 vfY P p) (proj2 (mk2 x y))
            (fun a => ![vfX, vfY] a (proj2 (mk2 x y))) =
            (dirDeriv 2 vfX Q (proj2 (mk2 x y)) - dirDeriv 2 vfY P (proj2 (mk2 x y))) *
              (1 * 1 - 0 * 0) := rfl
        rw [hl, hr] at h3; linarith
      rw [dirDeriv_tor2 vfX hQ_sm (mk2 x y), dirDeriv_tor2 vfY hP_sm (mk2 x y)] at h3'
      dsimp only [vfX, vfY] at h3'
      rw [(fderiv_mk2_dir hQl x y).1, (fderiv_mk2_dir hPl x y).2] at h3'
      exact h3'
    have hintQ : ∀ y : ℝ, ∫ x in (0 : ℝ)..per, deriv (fun t => Q (proj2 (mk2 t y))) x = 0 := by
      intro y
      have hsm : ContDiff ℝ ∞ (fun t => Q (proj2 (mk2 t y))) :=
        hQl.comp (contDiff_mk2 contDiff_id contDiff_const)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hsm.differentiable smooth_ne_zero x).hasDerivAt)
        ((hsm.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable 0 per)
      have hper : Q (proj2 (mk2 per y)) = Q (proj2 (mk2 0 y)) :=
        congrArg Q ((proj2_eq_iff _ _).mpr ⟨1, 0, by simp [mk2], by simp [mk2]⟩)
      rw [h, hper, sub_self]
    have hintP : ∀ x : ℝ, ∫ y in (0 : ℝ)..per, deriv (fun s => P (proj2 (mk2 x s))) y = 0 := by
      intro x
      have hsm : ContDiff ℝ ∞ (fun s => P (proj2 (mk2 x s))) :=
        hPl.comp (contDiff_mk2 contDiff_const contDiff_id)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => (hsm.differentiable smooth_ne_zero y).hasDerivAt)
        ((hsm.continuous_deriv (WithTop.coe_le_coe.mpr le_top)).intervalIntegrable 0 per)
      have hper : P (proj2 (mk2 x per)) = P (proj2 (mk2 x 0)) :=
        congrArg P ((proj2_eq_iff _ _).mpr ⟨0, 1, by simp [mk2], by simp [mk2]⟩)
      rw [h, hper, sub_self]
    have hcQ : Continuous (fun z : ℝ × ℝ => deriv (fun t => Q (proj2 (mk2 t z.2))) z.1) := by
      have : (fun z : ℝ × ℝ => deriv (fun t => Q (proj2 (mk2 t z.2))) z.1) =
          fun z => fderiv ℝ (Q ∘ proj2) (mk2 z.1 z.2) (mk2 1 0) :=
        funext fun z => (fderiv_mk2_dir hQl z.1 z.2).1.symm
      rw [this]
      exact (((hQl.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp mk2CLM.contDiff).continuous
    have hcP : Continuous (fun z : ℝ × ℝ => deriv (fun s => P (proj2 (mk2 z.1 s))) z.2) := by
      have : (fun z : ℝ × ℝ => deriv (fun s => P (proj2 (mk2 z.1 s))) z.2) =
          fun z => fderiv ℝ (P ∘ proj2) (mk2 z.1 z.2) (mk2 0 1) :=
        funext fun z => (fderiv_mk2_dir hPl z.1 z.2).2.symm
      rw [this]
      exact (((hPl.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp mk2CLM.contDiff).continuous
    have htot : per * (per * c 0) = 0 := by
      have h1 : per * (per * c 0) =
          ∫ y in (0 : ℝ)..per, ∫ x in (0 : ℝ)..per, c 0 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [h1]
      have h2 : (∫ y in (0 : ℝ)..per, ∫ x in (0 : ℝ)..per, c 0) =
          (∫ y in (0 : ℝ)..per, ∫ x in (0 : ℝ)..per,
            deriv (fun t => Q (proj2 (mk2 t y))) x) -
          (∫ y in (0 : ℝ)..per, ∫ x in (0 : ℝ)..per,
            deriv (fun s => P (proj2 (mk2 x s))) y) := by
        have hci1 : Continuous (fun y : ℝ =>
            ∫ x in (0 : ℝ)..per, deriv (fun t => Q (proj2 (mk2 t y))) x) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun y x => deriv (fun t => Q (proj2 (mk2 t y))) x)
            (hcQ.comp continuous_swap) 0 per
        have hci2 : Continuous (fun y : ℝ =>
            ∫ x in (0 : ℝ)..per, deriv (fun s => P (proj2 (mk2 x s))) y) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun y x => deriv (fun s => P (proj2 (mk2 x s))) y)
            (hcP.comp continuous_swap) 0 per
        rw [← intervalIntegral.integral_sub (hci1.intervalIntegrable 0 per)
          (hci2.intervalIntegrable 0 per)]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have hi1 : IntervalIntegrable (fun x => deriv (fun t => Q (proj2 (mk2 t y))) x)
            volume 0 per :=
          (hcQ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 per
        have hi2 : IntervalIntegrable (fun x => deriv (fun s => P (proj2 (mk2 x s))) y)
            volume 0 per :=
          (hcP.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 per
        rw [← intervalIntegral.integral_sub hi1 hi2]
        exact intervalIntegral.integral_congr fun x _ => hceq x y
      have hswap : (∫ y in (0 : ℝ)..per, ∫ x in (0 : ℝ)..per,
            deriv (fun s => P (proj2 (mk2 x s))) y) =
          (∫ x in (0 : ℝ)..per, ∫ y in (0 : ℝ)..per,
            deriv (fun s => P (proj2 (mk2 x s))) y) := by
        simp only [intervalIntegral.integral_of_le per_pos.le]
        have hint : Integrable (Function.uncurry
            (fun y x : ℝ => deriv (fun s => P (proj2 (mk2 x s))) y))
            ((volume.restrict (Set.Ioc (0 : ℝ) per)).prod
              (volume.restrict (Set.Ioc (0 : ℝ) per))) := by
          rw [Measure.prod_restrict]
          exact ((hcP.comp continuous_swap).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        exact MeasureTheory.integral_integral_swap hint
      rw [h2, hswap]
      simp [hintQ, hintP]
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left per_pos.ne')).resolve_left
      per_pos.ne')
  · intro alpha ⟨ha_sm, _⟩
    let H : Tor2 → ℝ := fun p => alpha p ![mk2 1 0, mk2 0 1]
    have hH_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := by
      convert ha_sm ![vfX, vfY] (fun i => by fin_cases i; exacts [smooth_vfX, smooth_vfY]) using 1
      funext q; exact congrArg (alpha q) (funext fun i => by fin_cases i <;> rfl)
    have hHl : ContDiff ℝ ∞ (H ∘ proj2) := (contMDiff_tor2_iff H).mp hH_sm
    let Hr : ℝ → ℝ → ℝ := fun x y => H (proj2 (mk2 x y))
    have hHr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Hr z.1 z.2) := hHl.comp mk2CLM.contDiff
    have hHr_per1 : ∀ x y, Hr (x + per) y = Hr x y := fun x y => by
      have hp : proj2 (mk2 (x + per) y) = proj2 (mk2 x y) :=
        (proj2_eq_iff _ _).mpr ⟨1, 0, by simp [mk2], by simp [mk2]⟩
      simp only [Hr, hp]
    have hHr_per2 : ∀ x y, Hr x (y + per) = Hr x y := fun x y => by
      have hp : proj2 (mk2 x (y + per)) = proj2 (mk2 x y) :=
        (proj2_eq_iff _ _).mpr ⟨0, 1, by simp [mk2], by simp [mk2]⟩
      simp only [Hr, hp]
    let gAvg : ℝ → ℝ := fun x => per⁻¹ * ∫ s in (0 : ℝ)..per, Hr x s
    have hparam_smooth : ∀ (F : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) →
        ∀ k : ℕ, ContDiff ℝ k (fun x => ∫ s in (0 : ℝ)..per, F x s) := by
      intro F hF k
      induction k generalizing F with
      | zero =>
        exact contDiff_zero.mpr
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := F) hF.continuous 0 per)
      | succ k ih =>
        let dF : ℝ → ℝ → ℝ := fun x s =>
          fderiv ℝ (fun z : ℝ × ℝ => F z.1 z.2) (x, s) (1, 0)
        have hdF : ContDiff ℝ ∞ (fun z : ℝ × ℝ => dF z.1 z.2) :=
          (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        have hd : ∀ x : ℝ, HasDerivAt (fun t => ∫ s in (0 : ℝ)..per, F t s)
            (∫ s in (0 : ℝ)..per, dF x s) x := fun x => by
          rcases (isCompact_Icc (a := x - 1) (b := x + 1)).prod isCompact_uIcc
            |>.exists_bound_of_continuousOn hdF.continuous.continuousOn with ⟨M, hM⟩
          exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (s := Set.Icc (x - 1) (x + 1)) (bound := fun _ => M)
            (Icc_mem_nhds (by linarith) (by linarith))
            (Filter.Eventually.of_forall fun t =>
              (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 per)
            (hdF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun s hs t ht =>
              hM (t, s) ⟨ht, Set.uIoc_subset_uIcc hs⟩)
            intervalIntegrable_const
            (Filter.Eventually.of_forall fun s _ t _ =>
              (hF.differentiable smooth_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt t
                ((hasDerivAt_id t).prodMk (hasDerivAt_const t s)))).2
        have hdeq : deriv (fun t => ∫ s in (0 : ℝ)..per, F t s) =
            fun x => ∫ s in (0 : ℝ)..per, dF x s := funext fun x => (hd x).deriv
        exact (contDiff_succ_iff_deriv (n := (k : ℕ∞))).mpr
          ⟨fun x => (hd x).differentiableAt, by simp, hdeq ▸ ih dF hdF⟩
    have hgAvg_sm : ContDiff ℝ ∞ gAvg :=
      contDiff_const.mul (contDiff_infty.mpr fun k => hparam_smooth Hr hHr_sm k)
    have hgAvg_per : Function.Periodic gAvg per := fun x => by simp only [gAvg, hHr_per1]
    let c0 : ℝ := per⁻¹ * ∫ t in (0 : ℝ)..per, gAvg t
    let Qr : ℝ → ℝ → ℝ := fun x _ => ∫ t in (0 : ℝ)..x, (gAvg t - c0)
    have hQr_dx : ∀ x : ℝ, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, (gAvg u - c0))
        (gAvg x - c0) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right
        ((hgAvg_sm.continuous.sub continuous_const).intervalIntegrable 0 x)
        ((hgAvg_sm.continuous.sub continuous_const).stronglyMeasurableAtFilter volume (𝓝 x))
        (hgAvg_sm.continuous.sub continuous_const).continuousAt
    have hQr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Qr z.1 z.2) :=
      contDiff_of_partials (P := fun z : ℝ × ℝ => gAvg z.1 - c0) (Q := fun _ => 0)
        ((hgAvg_sm.sub contDiff_const).comp contDiff_fst) contDiff_const
        (fun x _ => hQr_dx x) (fun x y => hasDerivAt_const y (Qr x y))
    have hQr_per1 : ∀ x y, Qr (x + per) y = Qr x y := fun x y => by
      have hp : Function.Periodic (fun t => gAvg t - c0) per := fun t => by simp [hgAvg_per t]
      have hc : Continuous (fun t => gAvg t - c0) := hgAvg_sm.continuous.sub continuous_const
      dsimp only [Qr]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
        (hc.intervalIntegrable x (x + per))]
      have hsh := hp.intervalIntegral_add_eq x 0
      have h0 : ∫ t in (0 : ℝ)..per, (gAvg t - c0) = 0 := by
        rw [intervalIntegral.integral_sub (hgAvg_sm.continuous.intervalIntegrable 0 per)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [c0]; rw [← mul_assoc, mul_inv_cancel₀ per_pos.ne', one_mul, sub_self]
      rw [zero_add] at hsh; rw [hsh, h0, add_zero]
    let Mr : ℝ → ℝ → ℝ := fun x y => gAvg x - Hr x y
    have hMr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Mr z.1 z.2) :=
      (hgAvg_sm.comp contDiff_fst).sub hHr_sm
    let Pr : ℝ → ℝ → ℝ := fun x y => ∫ s in (0 : ℝ)..y, Mr x s
    have hPr_dy : ∀ x y, HasDerivAt (fun s => Pr x s) (Mr x y) y := fun x y => by
      have hc : Continuous (fun s => Mr x s) :=
        hMr_sm.continuous.comp (continuous_const.prodMk continuous_id)
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt
    have hPr_sm : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Pr z.1 z.2) := by
      have hunit : ∀ (F : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) →
          ∀ k : ℕ, ContDiff ℝ k (fun z : ℝ × ℝ => z.2 * ∫ u in (0 : ℝ)..(1 : ℝ), F z.1 (z.2 * u)) := by
        intro F hF k
        have hsub : ∀ (G : (ℝ × ℝ) → ℝ → ℝ), ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G p.1 p.2) →
            ∀ m : ℕ, ContDiff ℝ m (fun z : ℝ × ℝ => ∫ u in (0 : ℝ)..(1 : ℝ), G z u) := by
          intro G hG m
          induction m generalizing G with
          | zero =>
            exact contDiff_zero.mpr
              (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := G)
                hG.continuous 0 1)
          | succ m ihm =>
            let G1 : (ℝ × ℝ) → ℝ → ℝ := fun z u =>
              fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => G p.1 p.2) (z, u) ((1, 0), 0)
            let G2 : (ℝ × ℝ) → ℝ → ℝ := fun z u =>
              fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => G p.1 p.2) (z, u) ((0, 1), 0)
            have hG1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G1 p.1 p.2) :=
              (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
            have hG2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => G2 p.1 p.2) :=
              (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
            have hd1 : ∀ x y, HasDerivAt (fun t => ∫ u in (0 : ℝ)..(1 : ℝ), G (t, y) u)
                (∫ u in (0 : ℝ)..(1 : ℝ), G1 (x, y) u) x := fun x y => by
              rcases (isCompact_Icc (a := x - 1) (b := x + 1)).prod isCompact_uIcc
                |>.exists_bound_of_continuousOn
                (hG1.continuous.comp ((continuous_id.prodMk continuous_const).prodMap
                  continuous_id)).continuousOn with ⟨M, hM⟩
              exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
                (s := Set.Icc (x - 1) (x + 1)) (bound := fun _ => M)
                (Icc_mem_nhds (by linarith) (by linarith))
                (Filter.Eventually.of_forall fun t =>
                  (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
                ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                (hG1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun u hu t ht =>
                  hM (t, u) ⟨ht, Set.uIoc_subset_uIcc hu⟩)
                intervalIntegrable_const
                (Filter.Eventually.of_forall fun u _ t _ =>
                  (hG.differentiable smooth_ne_zero ((t, y), u)).hasFDerivAt.comp_hasDerivAt t
                    (((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).prodMk
                      (hasDerivAt_const t u)))).2
            have hd2 : ∀ x y, HasDerivAt (fun s => ∫ u in (0 : ℝ)..(1 : ℝ), G (x, s) u)
                (∫ u in (0 : ℝ)..(1 : ℝ), G2 (x, y) u) y := fun x y => by
              rcases (isCompact_Icc (a := y - 1) (b := y + 1)).prod isCompact_uIcc
                |>.exists_bound_of_continuousOn
                (hG2.continuous.comp ((continuous_const.prodMk continuous_id).prodMap
                  continuous_id)).continuousOn with ⟨M, hM⟩
              exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
                (s := Set.Icc (y - 1) (y + 1)) (bound := fun _ => M)
                (Icc_mem_nhds (by linarith) (by linarith))
                (Filter.Eventually.of_forall fun s =>
                  (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
                ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
                (hG2.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun u hu s hs =>
                  hM (s, u) ⟨hs, Set.uIoc_subset_uIcc hu⟩)
                intervalIntegrable_const
                (Filter.Eventually.of_forall fun u _ s _ =>
                  (hG.differentiable smooth_ne_zero ((x, s), u)).hasFDerivAt.comp_hasDerivAt s
                    (((hasDerivAt_const s x).prodMk (hasDerivAt_id s)).prodMk
                      (hasDerivAt_const s u)))).2
            let I1 : ℝ × ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..(1 : ℝ), G1 z u
            let I2 : ℝ × ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..(1 : ℝ), G2 z u
            have hI1 : ContDiff ℝ m I1 := ihm G1 hG1
            have hI2 : ContDiff ℝ m I2 := ihm G2 hG2
            have hfd := hasFDerivAt_of_partials
              (F := fun w => ∫ u in (0 : ℝ)..(1 : ℝ), G w u) hI1.continuous hI2.continuous hd1 hd2
            refine (contDiff_succ_iff_fderiv (n := (m : ℕ∞))).mpr
              ⟨fun z => (hfd z).differentiableAt, by simp, ?_⟩
            have hfeq : fderiv ℝ (fun w => ∫ u in (0 : ℝ)..(1 : ℝ), G w u) = fun z =>
                I1 z • ContinuousLinearMap.fst ℝ ℝ ℝ + I2 z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
              funext fun z => (hfd z).fderiv
            rw [hfeq]
            exact (hI1.smul contDiff_const).add (hI2.smul contDiff_const)
        exact contDiff_snd.mul (hsub (fun z u => F z.1 (z.2 * u))
          (hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))) k)
      have heq : (fun z : ℝ × ℝ => Pr z.1 z.2) =
          fun z : ℝ × ℝ => z.2 * ∫ u in (0 : ℝ)..(1 : ℝ), Mr z.1 (z.2 * u) := by
        ext ⟨x, y⟩; dsimp only [Pr]
        by_cases hy : y = 0
        · simp [hy]
        · have hsc : ∫ u in (0 : ℝ)..(1 : ℝ), Mr x (y * u) = y⁻¹ * ∫ s in (0 : ℝ)..y, Mr x s := by
            simpa only [mul_zero, mul_one, smul_eq_mul] using
              intervalIntegral.integral_comp_mul_left (fun s => Mr x s) (a := (0 : ℝ)) (b := 1) hy
          rw [hsc, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
      rw [heq]; exact contDiff_infty.mpr (hunit Mr hMr_sm)
    have hPr_per1 : ∀ x y, Pr (x + per) y = Pr x y := fun x y => by
      simp only [Pr, Mr, hgAvg_per x, hHr_per1]
    have hPr_per2 : ∀ x y, Pr x (y + per) = Pr x y := fun x y => by
      have hp : Function.Periodic (fun s => Mr x s) per := fun s => by simp [Mr, hHr_per2]
      have hc : Continuous (fun s => Mr x s) :=
        hMr_sm.continuous.comp (continuous_const.prodMk continuous_id)
      dsimp only [Pr]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
        (hc.intervalIntegrable y (y + per))]
      have hsh := hp.intervalIntegral_add_eq y 0
      have h0 : ∫ s in (0 : ℝ)..per, Mr x s = 0 := by
        simp only [Mr]
        have hiH : IntervalIntegrable (fun s => Hr x s) volume 0 per :=
          (hHr_sm.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 per
        rw [intervalIntegral.integral_sub intervalIntegrable_const hiH,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        dsimp only [gAvg]; rw [← mul_assoc, mul_inv_cancel₀ per_pos.ne', one_mul, sub_self]
      rw [zero_add] at hsh; rw [hsh, h0, add_zero]
    rcases biperiodic_lift Pr hPr_sm hPr_per1 hPr_per2 with ⟨Pf, hPf, hPf_sm⟩
    rcases biperiodic_lift Qr hQr_sm hQr_per1 (fun _ _ => rfl) with ⟨Qf, hQf, hQf_sm⟩
    have hdiff_eq : alpha - ∑ i : Fin 1, (fun _ => c0) i • (fun _ => volF) i =
        mk2Form (fun p => dirDeriv 2 vfX Qf p - dirDeriv 2 vfY Pf p) := by
      ext p v
      rcases proj2_surjective p with ⟨u, rfl⟩
      conv_lhs => rw [twoForm_eq_mk2Form alpha]
      simp only [Pi.sub_apply, AlternatingMap.sub_apply, Fin.sum_univ_one, Pi.smul_apply,
        AlternatingMap.smul_apply, smul_eq_mul, volF, mk2Form_apply]
      rw [dirDeriv_tor2 vfX hQf_sm u, dirDeriv_tor2 vfY hPf_sm u]
      dsimp only [vfX, vfY]
      have hQfl := (contMDiff_tor2_iff Qf).mp hQf_sm
      have hPfl := (contMDiff_tor2_iff Pf).mp hPf_sm
      have hd1 := (fderiv_mk2_dir hQfl (u 0) (u 1)).1
      have hd2 := (fderiv_mk2_dir hPfl (u 0) (u 1)).2
      rw [e2_eta u] at hd1 hd2
      rw [hd1, hd2,
        show (fun t => (Qf ∘ proj2) (mk2 t (u 1))) = fun t => ∫ r in (0 : ℝ)..t, (gAvg r - c0) from
          funext fun t => hQf t (u 1),
        show (fun s => (Pf ∘ proj2) (mk2 (u 0) s)) = fun s => Pr (u 0) s from
          funext fun s => hPf (u 0) s,
        (hQr_dx (u 0)).deriv, (hPr_dy (u 0) (u 1)).deriv]
      dsimp only [Mr, Hr, H]; rw [e2_eta u]; ring
    refine ⟨fun _ => c0, ?_, mk1Form Pf Qf, smooth_mk1Form hPf_sm hQf_sm, ?_⟩
    · rw [hdiff_eq]; exact (extDeriv_mk1Form hPf_sm hQf_sm).1
    · rw [hdiff_eq]; exact extDeriv_mk1Form hPf_sm hQf_sm

lemma eulerCharZero_tor2 : HasEulerCharZero 2 Tor2 := by
  refine ⟨![1, 2, 1], fun k => ?_, by simp [Fin.sum_univ_three]⟩
  fin_cases k
  · exact betti0_tor2
  · exact betti1_tor2
  · exact betti2_tor2

def sinT2 : Tor2 → ℝ := fun p =>
  (show Function.Periodic Real.sin per from fun x => by
    unfold per; exact Real.sin_add_two_pi x).lift p.1

def cosT2 : Tor2 → ℝ := fun p =>
  (show Function.Periodic Real.cos per from fun x => by
    unfold per; exact Real.cos_add_two_pi x).lift p.1

lemma smooth_sinT2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ sinT2 :=
  (contMDiff_tor2_iff sinT2).mpr (Real.contDiff_sin.comp (ev2CLM 0).contDiff)

lemma smooth_cosT2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ cosT2 :=
  (contMDiff_tor2_iff cosT2).mpr (Real.contDiff_cos.comp (ev2CLM 0).contDiff)

def warpedMetric : RiemannianMetric 2 Tor2 where
  inner p :=
    { toFun := fun u =>
        { toFun := fun v => ev2CLM 0 u * ev2CLM 0 v +
            Real.exp (2 * sinT2 p) * (ev2CLM 1 u * ev2CLM 1 v)
          map_add' := fun v w => by
            change ev2CLM 0 u * (ev2CLM 0 v + ev2CLM 0 w) +
              Real.exp (2 * sinT2 p) * (ev2CLM 1 u * (ev2CLM 1 v + ev2CLM 1 w)) = _; ring
          map_smul' := fun r v => by
            change ev2CLM 0 u * (r * ev2CLM 0 v) +
              Real.exp (2 * sinT2 p) * (ev2CLM 1 u * (r * ev2CLM 1 v)) = _; simp; ring }
      map_add' := fun u w => by
        ext v
        change (ev2CLM 0 u + ev2CLM 0 w) * ev2CLM 0 v +
            Real.exp (2 * sinT2 p) * ((ev2CLM 1 u + ev2CLM 1 w) * ev2CLM 1 v) =
          (ev2CLM 0 u * ev2CLM 0 v + Real.exp (2 * sinT2 p) * (ev2CLM 1 u * ev2CLM 1 v)) +
          (ev2CLM 0 w * ev2CLM 0 v + Real.exp (2 * sinT2 p) * (ev2CLM 1 w * ev2CLM 1 v))
        ring
      map_smul' := fun r u => by
        ext v
        change (r * ev2CLM 0 u) * ev2CLM 0 v +
          Real.exp (2 * sinT2 p) * ((r * ev2CLM 1 u) * ev2CLM 1 v) = _; simp; ring }
  symm p u v := by dsimp; ring
  pos p v hv := by
    have hne : ev2CLM 0 v ≠ 0 ∨ ev2CLM 1 v ≠ 0 := by
      by_contra h; push Not at h
      apply hv; apply tv2_ext; intro i; fin_cases i; exacts [h.1, h.2]
    have he : 0 < Real.exp (2 * sinT2 p) := Real.exp_pos _
    dsimp
    rcases hne with h0 | h1
    · have : 0 < ev2CLM 0 v * ev2CLM 0 v := mul_self_pos.mpr h0
      nlinarith [mul_self_nonneg (ev2CLM 1 v)]
    · have : 0 < ev2CLM 1 v * ev2CLM 1 v := mul_self_pos.mpr h1
      nlinarith [mul_self_nonneg (ev2CLM 0 v)]
  smooth X Y hX hY := by
    rw [contMDiff_tor2_iff]
    have hXl := (isSmoothVF_tor2_iff X).mp hX
    have hYl := (isSmoothVF_tor2_iff Y).mp hY
    change ContDiff ℝ ∞ (fun u : E2 =>
      ev2CLM 0 (X (proj2 u)) * ev2CLM 0 (Y (proj2 u)) +
      Real.exp (2 * Real.sin (ev2CLM 0 u)) *
        (ev2CLM 1 (X (proj2 u)) * ev2CLM 1 (Y (proj2 u))))
    exact (((ev2CLM 0).contDiff.comp hXl).mul ((ev2CLM 0).contDiff.comp hYl)).add
      ((Real.contDiff_exp.comp (contDiff_const.mul (Real.contDiff_sin.comp (ev2CLM 0).contDiff))).mul
        (((ev2CLM 1).contDiff.comp hXl).mul ((ev2CLM 1).contDiff.comp hYl)))

def christoffel (p : Tor2) (u v : E2) : E2 :=
  mk2 (-cosT2 p * Real.exp (2 * sinT2 p) * u 1 * v 1)
      (cosT2 p * (u 0 * v 1 + u 1 * v 0))

def warpedConn (X Y : VectorField 2 Tor2) : VectorField 2 Tor2 := fun p =>
  fderiv ℝ (fun w : E2 => (Y (proj2 w) : E2)) (tor2Rep p) (X p) +
    christoffel p (X p) (Y p)

lemma warpedConn_proj (X Y : VectorField 2 Tor2) (u : E2) :
    (warpedConn X Y (proj2 u) : E2) =
      fderiv ℝ (fun w : E2 => (Y (proj2 w) : E2)) u (X (proj2 u)) +
        christoffel (proj2 u) (X (proj2 u)) (Y (proj2 u)) := by
  dsimp only [warpedConn]
  congr 1
  rcases (proj2_eq_iff (tor2Rep (proj2 u)) u).mp (proj2_tor2Rep (proj2 u)) with ⟨k₁, k₂, h1, h2⟩
  let d : E2 := mk2 (k₁ * per) (k₂ * per)
  have hwd : tor2Rep (proj2 u) = u + d := by
    ext i; fin_cases i
    · change (tor2Rep (proj2 u)) 0 = u 0 + k₁ * per; linarith
    · change (tor2Rep (proj2 u)) 1 = u 1 + k₂ * per; linarith
  have heq : (fun w : E2 => (Y (proj2 (w + d)) : E2)) = fun w => (Y (proj2 w) : E2) := by
    funext w
    have hp : proj2 (w + d) = proj2 w := (proj2_eq_iff _ _).mpr
      ⟨k₁, k₂, by change (w 0 + k₁ * per) - w 0 = _; ring,
        by change (w 1 + k₂ * per) - w 1 = _; ring⟩
    rw [hp]
  let Yl : E2 → E2 := fun w => Y (proj2 w)
  have hfc : fderiv ℝ (fun w : E2 => Yl (w + d)) u = fderiv ℝ Yl (u + d) :=
    fderiv_comp_add_right d
  rw [hwd, ← hfc, heq]

lemma warpedConn_isLeviCivita : IsLeviCivitaConn 2 warpedMetric warpedConn where
  smooth X Y hX hY := by
    rw [isSmoothVF_tor2_iff]
    have hXl := (isSmoothVF_tor2_iff X).mp hX
    have hYl := (isSmoothVF_tor2_iff Y).mp hY
    have heq : (fun u : E2 => (warpedConn X Y (proj2 u) : E2)) = fun u =>
        fderiv ℝ (fun w : E2 => (Y (proj2 w) : E2)) u (X (proj2 u)) +
          christoffel (proj2 u) (X (proj2 u)) (Y (proj2 u)) := funext (warpedConn_proj X Y)
    rw [heq]
    refine ((hYl.fderiv_right (m := ∞) (by simp)).clm_apply hXl).add (contDiff_mk2 ?_ ?_)
    · have hc : ContDiff ℝ ∞ (fun u : E2 => -Real.cos (ev2CLM 0 u) *
          Real.exp (2 * Real.sin (ev2CLM 0 u))) :=
        (Real.contDiff_cos.comp (ev2CLM 0).contDiff).neg.mul
          (Real.contDiff_exp.comp (contDiff_const.mul (Real.contDiff_sin.comp (ev2CLM 0).contDiff)))
      exact (hc.mul ((ev2CLM 1).contDiff.comp hXl)).mul ((ev2CLM 1).contDiff.comp hYl)
    · exact (Real.contDiff_cos.comp (ev2CLM 0).contDiff).mul
        ((((ev2CLM 0).contDiff.comp hXl).mul ((ev2CLM 1).contDiff.comp hYl)).add
          (((ev2CLM 1).contDiff.comp hXl).mul ((ev2CLM 0).contDiff.comp hYl)))
  add_left X₁ X₂ Y p _ _ _ := by
    let u1 : E2 := X₁ p; let u2 : E2 := X₂ p; let y0 : E2 := Y p
    let L : E2 →L[ℝ] E2 := fderiv ℝ (fun w : E2 => (Y (proj2 w) : E2)) (tor2Rep p)
    change L (u1 + u2) + christoffel p (u1 + u2) y0 =
      (L u1 + christoffel p u1 y0) + (L u2 + christoffel p u2 y0)
    rw [L.map_add]
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, christoffel,
        mk2_zero, mk2_one] <;>
      ring
  smul_left f X Y p _ _ _ := by
    let u0 : E2 := X p; let y0 : E2 := Y p
    let L : E2 →L[ℝ] E2 := fderiv ℝ (fun w : E2 => (Y (proj2 w) : E2)) (tor2Rep p)
    change L (f p • u0) + christoffel p (f p • u0) y0 =
      f p • (L u0 + christoffel p u0 y0)
    rw [L.map_smul]
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, christoffel, mk2_zero, mk2_one] <;>
      ring
  add_right X Y₁ Y₂ p _ hY₁ hY₂ := by
    have hd1 := ((isSmoothVF_tor2_iff Y₁).mp hY₁).differentiable smooth_ne_zero (tor2Rep p)
    have hd2 := ((isSmoothVF_tor2_iff Y₂).mp hY₂).differentiable smooth_ne_zero (tor2Rep p)
    have hf : fderiv ℝ (fun w : E2 => (Y₁ (proj2 w) : E2) + (Y₂ (proj2 w) : E2)) (tor2Rep p) =
        fderiv ℝ (fun w : E2 => (Y₁ (proj2 w) : E2)) (tor2Rep p) +
        fderiv ℝ (fun w : E2 => (Y₂ (proj2 w) : E2)) (tor2Rep p) :=
      (hd1.hasFDerivAt.add hd2.hasFDerivAt).fderiv
    let u0 : E2 := X p; let y1 : E2 := Y₁ p; let y2 : E2 := Y₂ p
    change fderiv ℝ (fun w : E2 => (Y₁ (proj2 w) : E2) + (Y₂ (proj2 w) : E2)) (tor2Rep p) u0 +
      christoffel p u0 (y1 + y2) =
      (fderiv ℝ (fun w : E2 => (Y₁ (proj2 w) : E2)) (tor2Rep p) u0 + christoffel p u0 y1) +
      (fderiv ℝ (fun w : E2 => (Y₂ (proj2 w) : E2)) (tor2Rep p) u0 + christoffel p u0 y2)
    rw [hf, add_apply]
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, christoffel,
        mk2_zero, mk2_one] <;>
      ring
  leibniz f X Y p hf _ hY := by
    rcases proj2_surjective p with ⟨u, rfl⟩
    have hfl := ((contMDiff_tor2_iff f).mp hf).differentiable smooth_ne_zero u
    have hYl := ((isSmoothVF_tor2_iff Y).mp hY).differentiable smooth_ne_zero u
    have h1 := warpedConn_proj X (fun q => f q • Y q) u
    have h2 := warpedConn_proj X Y u
    let xu : E2 := X (proj2 u); let yu : E2 := Y (proj2 u)
    have hprod : fderiv ℝ (fun w => f (proj2 w) • (Y (proj2 w) : E2)) u xu =
        f (proj2 u) • fderiv ℝ (fun w => (Y (proj2 w) : E2)) u xu +
        fderiv ℝ (f ∘ proj2) u xu • yu :=
      congrFun (congrArg DFunLike.coe (hfl.hasFDerivAt.smul hYl.hasFDerivAt).fderiv) xu
    rw [show (warpedConn X (fun q => f q • Y q) (proj2 u) : E2) = _ from h1,
      show (warpedConn X Y (proj2 u) : E2) = _ from h2, dirDeriv_tor2 X hf u]
    change fderiv ℝ (fun w => f (proj2 w) • (Y (proj2 w) : E2)) u xu +
        christoffel (proj2 u) xu (f (proj2 u) • yu) =
      fderiv ℝ (f ∘ proj2) u xu • yu +
        f (proj2 u) • (fderiv ℝ (fun w => (Y (proj2 w) : E2)) u xu + christoffel (proj2 u) xu yu)
    rw [hprod]
    ext i; fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, christoffel, mk2_zero, mk2_one] <;>
      ring
  metric_compat X Y Z p _ hY hZ := by
    rcases proj2_surjective p with ⟨u, rfl⟩
    have hsm := warpedMetric.smooth Y Z hY hZ
    rw [dirDeriv_tor2 X hsm u]
    have hfg : ((fun q => warpedMetric.inner q (Y q) (Z q)) ∘ proj2) = fun w : E2 =>
        ev2CLM 0 (Y (proj2 w)) * ev2CLM 0 (Z (proj2 w)) +
        Real.exp (2 * Real.sin (ev2CLM 0 w)) *
          (ev2CLM 1 (Y (proj2 w)) * ev2CLM 1 (Z (proj2 w))) := rfl
    rw [hfg]
    have hdY := ((isSmoothVF_tor2_iff Y).mp hY).differentiable smooth_ne_zero u |>.hasFDerivAt
    have hdZ := ((isSmoothVF_tor2_iff Z).mp hZ).differentiable smooth_ne_zero u |>.hasFDerivAt
    have hY0 := (ev2CLM 0).hasFDerivAt.comp u hdY
    have hY1 := (ev2CLM 1).hasFDerivAt.comp u hdY
    have hZ0 := (ev2CLM 0).hasFDerivAt.comp u hdZ
    have hZ1 := (ev2CLM 1).hasFDerivAt.comp u hdZ
    have hexp : HasFDerivAt (fun w : E2 => Real.exp (2 * Real.sin (ev2CLM 0 w)))
        ((Real.exp (2 * Real.sin (u 0)) * (2 * Real.cos (u 0))) • ev2CLM 0) u := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * Real.sin t))
          (Real.exp (2 * Real.sin (u 0)) * (2 * Real.cos (u 0))) (u 0) :=
        ((Real.hasDerivAt_sin (u 0)).const_mul 2).exp
      exact h1.comp_hasFDerivAt u (ev2CLM 0).hasFDerivAt
    let xu : E2 := X (proj2 u)
    let dy : E2 := fderiv ℝ (fun w => (Y (proj2 w) : E2)) u xu
    let dz : E2 := fderiv ℝ (fun w => (Z (proj2 w) : E2)) u xu
    have hap : fderiv ℝ (fun w : E2 =>
        ev2CLM 0 (Y (proj2 w)) * ev2CLM 0 (Z (proj2 w)) +
        Real.exp (2 * Real.sin (ev2CLM 0 w)) *
          (ev2CLM 1 (Y (proj2 w)) * ev2CLM 1 (Z (proj2 w)))) u xu =
        (ev2CLM 0 (Y (proj2 u)) * dz 0 + ev2CLM 0 (Z (proj2 u)) * dy 0) +
        (Real.exp (2 * Real.sin (ev2CLM 0 u)) *
          (ev2CLM 1 (Y (proj2 u)) * dz 1 + ev2CLM 1 (Z (proj2 u)) * dy 1) +
         (ev2CLM 1 (Y (proj2 u)) * ev2CLM 1 (Z (proj2 u))) *
          ((Real.exp (2 * Real.sin (u 0)) * (2 * Real.cos (u 0))) * ev2CLM 0 xu)) :=
      congrFun (congrArg DFunLike.coe ((hY0.mul hZ0).add (hexp.mul (hY1.mul hZ1))).fderiv) xu
    change fderiv ℝ _ u xu = _
    rw [hap]
    have hc1 := warpedConn_proj X Y u
    have hc2 := warpedConn_proj X Z u
    have hc10 := congrArg (ev2CLM 0) hc1
    have hc11 := congrArg (ev2CLM 1) hc1
    have hc20 := congrArg (ev2CLM 0) hc2
    have hc21 := congrArg (ev2CLM 1) hc2
    have hrhs : warpedMetric.inner (proj2 u) (warpedConn X Y (proj2 u)) (Z (proj2 u)) +
        warpedMetric.inner (proj2 u) (Y (proj2 u)) (warpedConn X Z (proj2 u)) =
        ev2CLM 0 (warpedConn X Y (proj2 u)) * ev2CLM 0 (Z (proj2 u)) +
        Real.exp (2 * Real.sin (u 0)) *
          (ev2CLM 1 (warpedConn X Y (proj2 u)) * ev2CLM 1 (Z (proj2 u))) +
        (ev2CLM 0 (Y (proj2 u)) * ev2CLM 0 (warpedConn X Z (proj2 u)) +
         Real.exp (2 * Real.sin (u 0)) *
          (ev2CLM 1 (Y (proj2 u)) * ev2CLM 1 (warpedConn X Z (proj2 u)))) := rfl
    rw [hrhs]
    let y0 : ℝ := ev2CLM 0 (Y (proj2 u))
    let y1 : ℝ := ev2CLM 1 (Y (proj2 u))
    let z0 : ℝ := ev2CLM 0 (Z (proj2 u))
    let z1 : ℝ := ev2CLM 1 (Z (proj2 u))
    let x0 : ℝ := ev2CLM 0 (X (proj2 u))
    let x1 : ℝ := ev2CLM 1 (X (proj2 u))
    have hc10' : ev2CLM 0 (warpedConn X Y (proj2 u)) =
        dy 0 + (-Real.cos (u 0) * Real.exp (2 * Real.sin (u 0)) * x1 * y1) := hc10
    have hc11' : ev2CLM 1 (warpedConn X Y (proj2 u)) =
        dy 1 + Real.cos (u 0) * (x0 * y1 + x1 * y0) := hc11
    have hc20' : ev2CLM 0 (warpedConn X Z (proj2 u)) =
        dz 0 + (-Real.cos (u 0) * Real.exp (2 * Real.sin (u 0)) * x1 * z1) := hc20
    have hc21' : ev2CLM 1 (warpedConn X Z (proj2 u)) =
        dz 1 + Real.cos (u 0) * (x0 * z1 + x1 * z0) := hc21
    change (y0 * dz 0 + z0 * dy 0) +
      (Real.exp (2 * Real.sin (u 0)) * (y1 * dz 1 + z1 * dy 1) +
       (y1 * z1) * ((Real.exp (2 * Real.sin (u 0)) * (2 * Real.cos (u 0))) * x0)) =
      ev2CLM 0 (warpedConn X Y (proj2 u)) * z0 +
      Real.exp (2 * Real.sin (u 0)) * (ev2CLM 1 (warpedConn X Y (proj2 u)) * z1) +
      (y0 * ev2CLM 0 (warpedConn X Z (proj2 u)) +
       Real.exp (2 * Real.sin (u 0)) * (y1 * ev2CLM 1 (warpedConn X Z (proj2 u))))
    rw [hc10', hc11', hc20', hc21']
    ring
  torsion_free X Y hX hY := by
    have hsym : ∀ p : Tor2, christoffel p (X p) (Y p) = christoffel p (Y p) (X p) := fun p => by
      ext i; fin_cases i <;> dsimp [christoffel, mk2] <;> ring
    have heq : (fun p => warpedConn X Y p - warpedConn Y X p) =
        (fun p => fderiv ℝ (fun w => (Y (proj2 w) : E2)) (tor2Rep p) (X p) -
          fderiv ℝ (fun w => (X (proj2 w) : E2)) (tor2Rep p) (Y p)) := by
      funext p; dsimp only [warpedConn]; rw [hsym p]; abel
    rw [heq]; exact lieBracket_tor2 X Y hX hY

lemma no_nonzero_generalized_orthonormal_tor2 (X : VectorField 2 Tor2)
    (hX : IsGeneralizedOrthonormalVF 2 warpedMetric warpedConn X) :
    ∀ p : Tor2, X p = 0 := by
  rcases hX with ⟨hX_sm, lam, hlam⟩
  have hcov : ∀ Y : VectorField 2 Tor2, IsSmoothVF 2 Y → ∀ p : Tor2,
      warpedMetric.inner p (warpedConn Y X p) (warpedConn Y X p) =
        (lam - 1) * warpedMetric.inner p (Y p) (Y p) := by
    intro Y hY p; have := hlam Y Y hY hY p; dsimp only [sasakiPullback] at this; linarith
  by_cases h1 : lam = 1
  · have hpar : ∀ Y : VectorField 2 Tor2, IsSmoothVF 2 Y → ∀ p : Tor2, warpedConn Y X p = 0 := by
      intro Y hY p
      have h0 := hcov Y hY p; rw [h1, sub_self, zero_mul] at h0
      by_contra hne; linarith [warpedMetric.pos p _ hne]
    let Xl : E2 → E2 := fun u => X (proj2 u)
    have hXl : ContDiff ℝ ∞ Xl := (isSmoothVF_tor2_iff X).mp hX_sm
    let a : ℝ → ℝ → ℝ := fun x y => (Xl (mk2 x y)) 0
    let b : ℝ → ℝ → ℝ := fun x y => (Xl (mk2 x y)) 1
    have ha_sm : ContDiff ℝ ∞ (fun u : E2 => (Xl u) 0) := (ev2CLM 0).contDiff.comp hXl
    have hb_sm : ContDiff ℝ ∞ (fun u : E2 => (Xl u) 1) := (ev2CLM 1).contDiff.comp hXl
    have hfderiv_coord : ∀ (x y : ℝ) (v : E2) (i : Fin 2),
        (fderiv ℝ Xl (mk2 x y) v) i = fderiv ℝ (fun u : E2 => (Xl u) i) (mk2 x y) v := by
      intro x y v i
      exact (((ev2CLM i).hasFDerivAt.comp (mk2 x y)
        (hXl.differentiable smooth_ne_zero (mk2 x y)).hasFDerivAt).fderiv ▸ rfl)
    have hdX_eq : ∀ x y : ℝ,
        deriv (fun t => a t y) x = 0 ∧
        deriv (fun t => b t y) x + Real.cos x * b x y = 0 := fun x y => by
      have h0 : (warpedConn vfX X (proj2 (mk2 x y)) : E2) = 0 := hpar vfX smooth_vfX _
      rw [warpedConn_proj] at h0
      have h00 := congrArg (fun w : E2 => w 0) h0
      have h01 := congrArg (fun w : E2 => w 1) h0
      simp only [PiLp.add_apply, vfX] at h00 h01
      rw [hfderiv_coord x y (mk2 1 0) 0, (fderiv_mk2_dir ha_sm x y).1] at h00
      rw [hfderiv_coord x y (mk2 1 0) 1, (fderiv_mk2_dir hb_sm x y).1] at h01
      have hsx : sinT2 (proj2 (mk2 x y)) = Real.sin x := rfl
      have hcx : cosT2 (proj2 (mk2 x y)) = Real.cos x := rfl
      simp only [christoffel, hsx, hcx, mk2_zero, mk2_one] at h00 h01
      change deriv (fun t => a t y) x +
        (-Real.cos x * Real.exp (2 * Real.sin x) * 0 * b x y) = 0 at h00
      change deriv (fun t => b t y) x +
        Real.cos x * (1 * b x y + 0 * a x y) = 0 at h01
      exact ⟨by linarith, by linarith⟩
    have hdY_eq : ∀ x y : ℝ,
        deriv (fun s => a x s) y - Real.cos x * Real.exp (2 * Real.sin x) * b x y = 0 ∧
        deriv (fun s => b x s) y + Real.cos x * a x y = 0 := fun x y => by
      have h0 : (warpedConn vfY X (proj2 (mk2 x y)) : E2) = 0 := hpar vfY smooth_vfY _
      rw [warpedConn_proj] at h0
      have h00 := congrArg (fun w : E2 => w 0) h0
      have h01 := congrArg (fun w : E2 => w 1) h0
      simp only [PiLp.add_apply, vfY] at h00 h01
      rw [hfderiv_coord x y (mk2 0 1) 0, (fderiv_mk2_dir ha_sm x y).2] at h00
      rw [hfderiv_coord x y (mk2 0 1) 1, (fderiv_mk2_dir hb_sm x y).2] at h01
      have hsx : sinT2 (proj2 (mk2 x y)) = Real.sin x := rfl
      have hcx : cosT2 (proj2 (mk2 x y)) = Real.cos x := rfl
      simp only [christoffel, hsx, hcx, mk2_zero, mk2_one] at h00 h01
      change deriv (fun s => a x s) y +
        (-Real.cos x * Real.exp (2 * Real.sin x) * 1 * b x y) = 0 at h00
      change deriv (fun s => b x s) y +
        Real.cos x * (0 * b x y + 1 * a x y) = 0 at h01
      exact ⟨by linarith, by linarith⟩
    have ha_indep : ∀ x y : ℝ, a x y = a 0 y := fun x y =>
      is_const_of_deriv_eq_zero
        (fun t => (ha_sm.comp (contDiff_mk2 contDiff_id contDiff_const)).differentiable smooth_ne_zero t)
        (fun t => (hdX_eq t y).1) x 0
    have hb_law : ∀ x y : ℝ, Real.exp (Real.sin x) * b x y = b 0 y := fun x y => by
      have hd : ∀ t : ℝ, HasDerivAt (fun r => Real.exp (Real.sin r) * b r y) 0 t := fun t => by
        have h1 : HasDerivAt (fun r => Real.exp (Real.sin r))
            (Real.exp (Real.sin t) * Real.cos t) t := (Real.hasDerivAt_sin t).exp
        have h2 : HasDerivAt (fun r => b r y) (deriv (fun r => b r y) t) t :=
          ((hb_sm.comp (contDiff_mk2 contDiff_id contDiff_const)).differentiable
            smooth_ne_zero t).hasDerivAt
        refine (h1.mul h2).congr_deriv ?_
        linear_combination Real.exp (Real.sin t) * (hdX_eq t y).2
      have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) x 0
      simpa using hc
    have hb0 : ∀ y : ℝ, b 0 y = 0 := fun y => by
      have hpi2 := (hdY_eq (Real.pi / 2) y).1
      rw [Real.cos_pi_div_two, zero_mul, zero_mul, sub_zero,
        show (fun s => a (Real.pi / 2) s) = fun s => a 0 s from funext (ha_indep _)] at hpi2
      have h0 := (hdY_eq 0 y).1
      rw [hpi2, Real.cos_zero, Real.sin_zero, mul_zero, Real.exp_zero] at h0
      linarith
    have hb_zero : ∀ x y : ℝ, b x y = 0 := fun x y => by
      have := hb_law x y; rw [hb0 y] at this
      exact (mul_eq_zero.mp this).resolve_left (Real.exp_ne_zero _)
    have ha_zero : ∀ x y : ℝ, a x y = 0 := fun x y => by
      rw [ha_indep x y]
      have h0 := (hdY_eq 0 y).2
      simp only [hb_zero, deriv_const', Real.cos_zero, one_mul, zero_add] at h0
      exact h0
    intro p; rcases proj2_surjective p with ⟨u, rfl⟩
    rw [← e2_eta u]
    apply tv2_ext; intro i; fin_cases i
    · exact ha_zero (u 0) (u 1)
    · exact hb_zero (u 0) (u 1)
  · exfalso
    have hμ_pos : 0 < lam - 1 := by
      have h0 := hcov vfX smooth_vfX (proj2 0)
      have hx : warpedMetric.inner (proj2 0) (vfX (proj2 0)) (vfX (proj2 0)) = 1 := by
        simp [warpedMetric, vfX, mk2, ev2CLM_apply]
      rw [hx, mul_one] at h0
      have hge : 0 ≤ warpedMetric.inner (proj2 0) (warpedConn vfX X (proj2 0))
          (warpedConn vfX X (proj2 0)) := by
        by_cases hz : warpedConn vfX X (proj2 0) = 0
        · rw [hz, map_zero]
        · exact (warpedMetric.pos _ _ hz).le
      exact lt_of_le_of_ne (h0 ▸ hge) (Ne.symm (sub_ne_zero.mpr h1))
    let N : Tor2 → ℝ := fun p => warpedMetric.inner p (X p) (X p)
    have hN_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ N := warpedMetric.smooth X X hX_sm hX_sm
    obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hN_sm.continuous.continuousOn
    rcases proj2_surjective p₀ with ⟨u₀, rfl⟩
    have horth : ∀ Y : VectorField 2 Tor2, IsSmoothVF 2 Y →
        warpedMetric.inner (proj2 u₀) (warpedConn Y X (proj2 u₀)) (X (proj2 u₀)) = 0 := by
      intro Y hY
      have hmax : IsLocalMax (N ∘ proj2) u₀ :=
        Filter.Eventually.of_forall fun w => hp₀ (Set.mem_univ (proj2 w))
      have hfd0 : fderiv ℝ (N ∘ proj2) u₀ = 0 := hmax.fderiv_eq_zero
      have hmc := warpedConn_isLeviCivita.metric_compat Y X X (proj2 u₀) hY hX_sm hX_sm
      rw [dirDeriv_tor2 Y hN_sm u₀, hfd0, warpedMetric.symm (proj2 u₀) (X (proj2 u₀))] at hmc
      change (0 : ℝ) = _ at hmc
      linarith
    have hXp0 : X (proj2 u₀) = 0 := by
      let W : VectorField 2 Tor2 := fun _ => X (proj2 u₀)
      have hW : IsSmoothVF 2 W := (isSmoothVF_tor2_iff _).mpr contDiff_const
      let v1 := warpedConn vfX X (proj2 u₀)
      let v2 := warpedConn vfY X (proj2 u₀)
      have h11 : warpedMetric.inner (proj2 u₀) v1 v1 = lam - 1 := by
        simpa [v1, warpedMetric, vfX, mk2, ev2CLM_apply] using hcov vfX smooth_vfX (proj2 u₀)
      have he2 : 0 < Real.exp (2 * sinT2 (proj2 u₀)) := Real.exp_pos _
      have h22 : warpedMetric.inner (proj2 u₀) v2 v2 =
          (lam - 1) * Real.exp (2 * sinT2 (proj2 u₀)) := by
        simpa [v2, warpedMetric, vfY, mk2, ev2CLM_apply] using hcov vfY smooth_vfY (proj2 u₀)
      have h12 : warpedMetric.inner (proj2 u₀) v1 v2 = 0 := by
        have := hlam vfX vfY smooth_vfX smooth_vfY (proj2 u₀)
        simp only [sasakiPullback, warpedMetric, vfX, vfY, ev2CLM_apply, mk2_zero, mk2_one,
          LinearMap.coe_mk, AddHom.coe_mk, mul_zero, add_zero, zero_mul, zero_add] at this
        exact this
      have ho1 : warpedMetric.inner (proj2 u₀) v1 (X (proj2 u₀)) = 0 := horth vfX smooth_vfX
      have ho2 : warpedMetric.inner (proj2 u₀) v2 (X (proj2 u₀)) = 0 := horth vfY smooth_vfY
      have hspan : ∃ a b : ℝ, X (proj2 u₀) = a • v1 + b • v2 := by
        by_contra hns
        have hdet : ev2CLM 0 v1 * ev2CLM 1 v2 - ev2CLM 1 v1 * ev2CLM 0 v2 = 0 := by
          by_contra hd
          apply hns
          let d := ev2CLM 0 v1 * ev2CLM 1 v2 - ev2CLM 1 v1 * ev2CLM 0 v2
          refine ⟨(ev2CLM 0 (X (proj2 u₀)) * ev2CLM 1 v2 -
              ev2CLM 1 (X (proj2 u₀)) * ev2CLM 0 v2) / d,
            (ev2CLM 0 v1 * ev2CLM 1 (X (proj2 u₀)) -
              ev2CLM 1 v1 * ev2CLM 0 (X (proj2 u₀))) / d, ?_⟩
          apply tv2_ext; intro i
          rw [ev2_add, ev2_smul, ev2_smul]
          fin_cases i <;>
            (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]; field_simp [d, hd]; ring)
        have hgram : warpedMetric.inner (proj2 u₀) v1 v1 * warpedMetric.inner (proj2 u₀) v2 v2 -
            warpedMetric.inner (proj2 u₀) v1 v2 ^ 2 =
            Real.exp (2 * sinT2 (proj2 u₀)) *
              (ev2CLM 0 v1 * ev2CLM 1 v2 - ev2CLM 1 v1 * ev2CLM 0 v2) ^ 2 := by
          dsimp [warpedMetric]; ring
        rw [hdet, zero_pow two_ne_zero, mul_zero, h11, h22, h12] at hgram
        nlinarith [mul_pos (mul_pos hμ_pos hμ_pos) he2]
      rcases hspan with ⟨a, b, hxab⟩
      have hself : warpedMetric.inner (proj2 u₀) (X (proj2 u₀)) (X (proj2 u₀)) = 0 := by
        calc warpedMetric.inner (proj2 u₀) (X (proj2 u₀)) (X (proj2 u₀))
          _ = warpedMetric.inner (proj2 u₀) (a • v1 + b • v2) (X (proj2 u₀)) := by rw [hxab]
          _ = a * warpedMetric.inner (proj2 u₀) v1 (X (proj2 u₀)) +
              b * warpedMetric.inner (proj2 u₀) v2 (X (proj2 u₀)) := by
              simp [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = 0 := by rw [ho1, ho2]; ring
      by_contra hne; linarith [warpedMetric.pos (proj2 u₀) _ hne]
    have hX_all : ∀ p : Tor2, X p = 0 := by
      intro p
      have hle : N p ≤ 0 := by
        have hmp : N p ≤ N (proj2 u₀) := hp₀ (Set.mem_univ p)
        have h0 : N (proj2 u₀) = 0 := by dsimp only [N]; rw [hXp0, map_zero]
        linarith
      by_contra hne; linarith [show 0 < N p from warpedMetric.pos p _ hne]
    have hcov0 : warpedConn vfX X (proj2 0) = 0 := by
      have hze : (fun w : E2 => (X (proj2 w) : E2)) = Function.const E2 (0 : E2) :=
        funext fun w => hX_all (proj2 w)
      have hc0 := warpedConn_proj vfX X 0
      rw [hze, fderiv_const, hX_all] at hc0
      have hi0 : ev2CLM 0 (warpedConn vfX X (proj2 0)) =
          0 + (-cosT2 (proj2 0) * Real.exp (2 * sinT2 (proj2 0)) * 0 * 0) :=
        congrArg (ev2CLM 0) hc0
      have hi1 : ev2CLM 1 (warpedConn vfX X (proj2 0)) =
          0 + cosT2 (proj2 0) * (1 * 0 + 0 * 0) :=
        congrArg (ev2CLM 1) hc0
      have hz0 : ev2CLM 0 (0 : TangentSpace (𝓡 2) (proj2 0)) = 0 := rfl
      have hz1 : ev2CLM 1 (0 : TangentSpace (𝓡 2) (proj2 0)) = 0 := rfl
      apply tv2_ext; intro i; fin_cases i
      · exact hi0.trans ((by ring : _ = (0 : ℝ)).trans hz0.symm)
      · exact hi1.trans ((by ring : _ = (0 : ℝ)).trans hz1.symm)
    have h0 := hcov vfX smooth_vfX (proj2 0)
    have hx : warpedMetric.inner (proj2 0) (vfX (proj2 0)) (vfX (proj2 0)) = 1 := by
      simp [warpedMetric, vfX, mk2, ev2CLM_apply]
    have hzz : warpedMetric.inner (proj2 0) (warpedConn vfX X (proj2 0))
        (warpedConn vfX X (proj2 0)) = 0 := by rw [hcov0, map_zero]
    rw [hzz, hx, mul_one] at h0
    linarith

theorem not_question1 : ¬ Question1 := by
  intro hQ1
  obtain ⟨X, ⟨hX_sm, hX_on⟩, hX_ne⟩ :=
    hQ1 2 (by omega) Tor2 eulerCharZero_tor2 warpedMetric warpedConn warpedConn_isLeviCivita
  have hgen : IsGeneralizedOrthonormalVF 2 warpedMetric warpedConn X :=
    ⟨hX_sm, 1, fun Y Z hY hZ p => by rw [one_mul]; exact hX_on Y Z hY hZ p⟩
  exact hX_ne (proj2 0) (no_nonzero_generalized_orthonormal_tor2 X hgen (proj2 0))

/-! ### Part 2: Refutation of `Question2` via `X(x, y, z) = (-y, x, z)` on `(R^3, g_eucl)` -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def mk3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

def mk3CLM : ℝ × ℝ × ℝ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => mk3 p.1 p.2.1 p.2.2
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }

def ev3CLM (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma ev3CLM_apply (i : Fin 3) (u : E3) : ev3CLM i u = u i := rfl

lemma tv3_ext {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {p : M}
    {u v : TangentSpace (𝓡 3) p} (h : ∀ i : Fin 3, ev3CLM i u = ev3CLM i v) : u = v :=
  PiLp.ext h

lemma isSmoothVF_e3_iff (X : VectorField 3 E3) :
    IsSmoothVF 3 X ↔ ContDiff ℝ ∞ (fun p : E3 => (X p : E3)) := by
  have htriv : ∀ p₀ p : E3,
      (trivializationAt E3 (TangentSpace (𝓡 3)) p₀ ⟨p, X p⟩).2 = (X p : E3) := by
    intro p₀ p
    change (tangentBundleCore (𝓡 3) E3).coordChange (achart E3 p) (achart E3 p₀) p (X p) = X p
    rw [tangentBundleCore_coordChange_achart]
    simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    change fderiv ℝ (id : E3 → E3) p (X p) = X p
    rw [fderiv_id]; rfl
  constructor
  · intro hX
    exact contDiff_iff_contDiffAt.mpr fun p₀ =>
      (by simpa only [htriv p₀] using (contMDiffAt_section p₀).mp (hX p₀) :
        ContMDiffAt (𝓡 3) 𝓘(ℝ, E3) ∞ (fun p : E3 => (X p : E3)) p₀).contDiffAt
  · intro hX p₀
    exact (contMDiffAt_section p₀).mpr (by simpa only [htriv p₀] using hX.contDiffAt.contMDiffAt)

def euclMetric3 : RiemannianMetric 3 E3 where
  inner _ :=
    { toFun := fun u =>
        { toFun := fun v => ∑ i : Fin 3, ev3CLM i u * ev3CLM i v
          map_add' := fun v w => by
            have ha : ∀ i, ev3CLM i (v + w) = ev3CLM i v + ev3CLM i w :=
              fun i => (ev3CLM i).map_add v w
            simp only [Fin.sum_univ_three, ha]; ring
          map_smul' := fun r v => by
            have hs : ∀ i, ev3CLM i (r • v) = r * ev3CLM i v :=
              fun i => (ev3CLM i).map_smul r v
            simp only [Fin.sum_univ_three, hs, RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u w => by
        ext v
        have ha : ∀ i, ev3CLM i (u + w) = ev3CLM i u + ev3CLM i w :=
          fun i => (ev3CLM i).map_add u w
        simp only [Fin.sum_univ_three, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, ha]; ring
      map_smul' := fun r u => by
        ext v
        have hs : ∀ i, ev3CLM i (r • u) = r * ev3CLM i u :=
          fun i => (ev3CLM i).map_smul r u
        simp only [Fin.sum_univ_three, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, hs, RingHom.id_apply, smul_eq_mul]; ring }
  symm _ u v := by simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]; ring
  pos _ v hv := by
    have hne : ev3CLM 0 v ≠ 0 ∨ ev3CLM 1 v ≠ 0 ∨ ev3CLM 2 v ≠ 0 := by
      by_contra h; push Not at h
      apply hv; apply tv3_ext; intro i; fin_cases i; exacts [h.1, h.2.1, h.2.2]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three]
    have h0 := mul_self_nonneg (ev3CLM 0 v)
    have h1 := mul_self_nonneg (ev3CLM 1 v)
    have h2 := mul_self_nonneg (ev3CLM 2 v)
    rcases hne with h | h | h <;> linarith [mul_self_pos.mpr h]
  smooth X Y hX hY := by
    have h1 := (isSmoothVF_e3_iff X).mp hX
    have h2 := (isSmoothVF_e3_iff Y).mp hY
    refine ContDiff.contMDiff ?_
    exact ContDiff.sum (s := Finset.univ) fun i _ =>
      ((ev3CLM i).contDiff.comp h1).mul ((ev3CLM i).contDiff.comp h2)

def euclConn3 (X Y : VectorField 3 E3) : VectorField 3 E3 := fun p =>
  fderiv ℝ (fun q : E3 => (Y q : E3)) p (X p)

lemma euclConn3_isLeviCivita : IsLeviCivitaConn 3 euclMetric3 euclConn3 where
  smooth X Y hX hY := (isSmoothVF_e3_iff _).mpr
    ((((isSmoothVF_e3_iff Y).mp hY).fderiv_right (m := ∞) (by simp)).clm_apply ((isSmoothVF_e3_iff X).mp hX))
  add_left _ _ _ _ _ _ _ := map_add _ _ _
  smul_left _ _ _ _ _ _ _ := map_smul _ _ _
  add_right X Y₁ Y₂ p _ hY₁ hY₂ := by
    have h1 := ((isSmoothVF_e3_iff Y₁).mp hY₁).differentiable smooth_ne_zero p |>.hasFDerivAt
    have h2 := ((isSmoothVF_e3_iff Y₂).mp hY₂).differentiable smooth_ne_zero p |>.hasFDerivAt
    dsimp only [euclConn3]
    have hfd : fderiv ℝ (fun q : E3 => (Y₁ q : E3) + (Y₂ q : E3)) p = _ := (h1.add h2).fderiv
    rw [hfd]; rfl
  leibniz f X Y p hf _ hY := by
    have h1 := (hf.contDiff.differentiable smooth_ne_zero p).hasFDerivAt
    have h2 := ((isSmoothVF_e3_iff Y).mp hY).differentiable smooth_ne_zero p |>.hasFDerivAt
    dsimp only [euclConn3, dirDeriv]
    rw [mfderiv_eq_fderiv]
    let yp : E3 := Y p; let xp : E3 := X p
    have hap : fderiv ℝ (fun q : E3 => f q • (Y q : E3)) p xp =
        f p • fderiv ℝ (fun q => (Y q : E3)) p xp + fderiv ℝ f p xp • yp :=
      congrFun (congrArg DFunLike.coe (h1.smul h2).fderiv) xp
    exact hap.trans (add_comm _ _)
  metric_compat X Y Z p _ hY hZ := by
    have hdd : dirDeriv 3 X (fun q => euclMetric3.inner q (Y q) (Z q)) p =
        fderiv ℝ (fun q : E3 => ∑ i : Fin 3, ev3CLM i (Y q) * ev3CLM i (Z q)) p (X p) := by
      dsimp only [dirDeriv]; rw [mfderiv_eq_fderiv]; rfl
    rw [hdd]
    have hdY := ((isSmoothVF_e3_iff Y).mp hY).differentiable smooth_ne_zero p |>.hasFDerivAt
    have hdZ := ((isSmoothVF_e3_iff Z).mp hZ).differentiable smooth_ne_zero p |>.hasFDerivAt
    have hsum : HasFDerivAt (fun q : E3 => ∑ i : Fin 3, ev3CLM i (Y q) * ev3CLM i (Z q))
        (∑ i : Fin 3, (ev3CLM i (Y p) • ((ev3CLM i).comp (fderiv ℝ (fun q => (Z q : E3)) p)) +
          ev3CLM i (Z p) • ((ev3CLM i).comp (fderiv ℝ (fun q => (Y q : E3)) p)))) p :=
      HasFDerivAt.fun_sum fun i _ => ((ev3CLM i).hasFDerivAt.comp p hdY).mul
        ((ev3CLM i).hasFDerivAt.comp p hdZ)
    have hsf : fderiv ℝ (fun q : E3 => ∑ i : Fin 3, ev3CLM i (Y q) * ev3CLM i (Z q)) p (X p) =
        ∑ i : Fin 3, (ev3CLM i (Y p) * ev3CLM i (fderiv ℝ (fun q => (Z q : E3)) p (X p)) +
          ev3CLM i (Z p) * ev3CLM i (fderiv ℝ (fun q => (Y q : E3)) p (X p))) := by
      exact (congrFun (congrArg DFunLike.coe hsum.fderiv) (X p)).trans
        ((sum_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => rfl))
    rw [hsf]
    dsimp only [euclMetric3, euclConn3]
    simp only [Fin.sum_univ_three, Fin.isValue, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  torsion_free X Y hX hY := by
    have hXc := (isSmoothVF_e3_iff X).mp hX
    have hYc := (isSmoothVF_e3_iff Y).mp hY
    refine ⟨(isSmoothVF_e3_iff _).mpr
      (((hYc.fderiv_right (m := ∞) (by simp)).clm_apply hXc).sub
        ((hXc.fderiv_right (m := ∞) (by simp)).clm_apply hYc)), ?_⟩
    intro f hf p
    have hfc : ContDiff ℝ ∞ f := hf.contDiff
    have hdd : ∀ (Z : VectorField 3 E3) (g : E3 → ℝ) (q : E3),
        dirDeriv 3 Z g q = fderiv ℝ g q (Z q) :=
      fun Z g q => congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv (f := g) (x := q))) (Z q)
    let xp : E3 := X p; let yp : E3 := Y p
    have hlhs : dirDeriv 3 (fun q => euclConn3 X Y q - euclConn3 Y X q) f p =
        fderiv ℝ f p (fderiv ℝ (fun q => (Y q : E3)) p xp) -
        fderiv ℝ f p (fderiv ℝ (fun q => (X q : E3)) p yp) :=
      (hdd (fun q => euclConn3 X Y q - euclConn3 Y X q) f p).trans
        ((fderiv ℝ f p).map_sub
          (fderiv ℝ (fun q => (Y q : E3)) p xp) (fderiv ℝ (fun q => (X q : E3)) p yp))
    have hdF2 := ((hfc.fderiv_right (m := ∞) (by simp)).differentiable smooth_ne_zero p).hasFDerivAt
    have hfY := ((hdF2.clm_apply
      (hYc.differentiable smooth_ne_zero p).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (hdd Y f))).fderiv
    have hfX := ((hdF2.clm_apply
      (hXc.differentiable smooth_ne_zero p).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (hdd X f))).fderiv
    have hr1 : dirDeriv 3 X (dirDeriv 3 Y f) p =
        fderiv ℝ f p (fderiv ℝ (fun q => (Y q : E3)) p xp) +
        fderiv ℝ (fderiv ℝ f) p xp yp :=
      (hdd X (dirDeriv 3 Y f) p).trans (congrFun (congrArg DFunLike.coe hfY) xp)
    have hr2 : dirDeriv 3 Y (dirDeriv 3 X f) p =
        fderiv ℝ f p (fderiv ℝ (fun q => (X q : E3)) p yp) +
        fderiv ℝ (fderiv ℝ f) p yp xp :=
      (hdd Y (dirDeriv 3 X f) p).trans (congrFun (congrArg DFunLike.coe hfX) yp)
    rw [hlhs, hr1, hr2]
    have hsym : fderiv ℝ (fderiv ℝ f) p (X p) (Y p) = fderiv ℝ (fderiv ℝ f) p (Y p) (X p) :=
      (hfc.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt
        (by simp) (X p) (Y p)
    linarith

def orthoCLM : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => mk3 (-p 1) (p 0) (p 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mk3, neg_add_rev, add_comm]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mk3, mul_neg] }

lemma orthoCLM_apply (p : E3) : orthoCLM p = mk3 (-p 1) (p 0) (p 2) := rfl

def orthoVF : VectorField 3 E3 := fun p => orthoCLM p

lemma orthoVF_generalized : IsGeneralizedOrthonormalVF 3 euclMetric3 euclConn3 orthoVF := by
  refine ⟨(isSmoothVF_e3_iff _).mpr orthoCLM.contDiff, 2, fun Y Z _ _ p => ?_⟩
  have hfd : euclConn3 Y orthoVF p = orthoCLM (Y p) := by
    dsimp only [euclConn3, orthoVF]; rw [orthoCLM.fderiv]
  have hfd2 : euclConn3 Z orthoVF p = orthoCLM (Z p) := by
    dsimp only [euclConn3, orthoVF]; rw [orthoCLM.fderiv]
  dsimp only [sasakiPullback]
  rw [hfd, hfd2]
  have ho0 : ∀ w : E3, ev3CLM 0 (orthoCLM w) = -ev3CLM 1 w := fun _ => rfl
  have ho1 : ∀ w : E3, ev3CLM 1 (orthoCLM w) = ev3CLM 0 w := fun _ => rfl
  have ho2 : ∀ w : E3, ev3CLM 2 (orthoCLM w) = ev3CLM 2 w := fun _ => rfl
  change (∑ i : Fin 3, ev3CLM i (Y p) * ev3CLM i (Z p)) +
      (∑ i : Fin 3, ev3CLM i (orthoCLM (Y p)) * ev3CLM i (orthoCLM (Z p))) =
      2 * (∑ i : Fin 3, ev3CLM i (Y p) * ev3CLM i (Z p))
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [ho0 (Y p), ho0 (Z p), ho1 (Y p), ho1 (Z p), ho2 (Y p), ho2 (Z p)]
  ring

def puncE3 : TopologicalSpace.Opens E3 := ⟨{p : E3 | p ≠ 0}, isOpen_ne⟩

lemma mem_puncE3_iff (p : E3) : p ∈ puncE3 ↔ orthoVF p ≠ 0 := by
  change p ≠ 0 ↔ orthoCLM p ≠ 0
  refine not_iff_not.mpr ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  ext i
  have h0 := congrArg (fun w : E3 => w 0) h
  have h1 := congrArg (fun w : E3 => w 1) h
  have h2 := congrArg (fun w : E3 => w 2) h
  change -p 1 = 0 at h0
  change p 0 = 0 at h1
  change p 2 = 0 at h2
  fin_cases i
  · change p 0 = 0; linarith
  · change p 1 = 0; linarith
  · change p 2 = 0; linarith

lemma punc_triv_snd (q₀ q : puncE3) (v : TangentSpace (𝓡 3) q) :
    (trivializationAt E3 (TangentSpace (𝓡 3)) q₀ ⟨q, v⟩).2 = (v : E3) := by
  change (tangentBundleCore (𝓡 3) puncE3).coordChange (achart E3 q) (achart E3 q₀) q v = v
  rw [tangentBundleCore_coordChange_achart]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hev : (extChartAt (𝓡 3) q₀ ∘ (extChartAt (𝓡 3) q).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) q q)] id := by
    have hmem : (puncE3 : Set E3) ∈ 𝓝 q.1 := puncE3.2.mem_nhds q.2
    have hq : extChartAt (𝓡 3) q q = q.1 := rfl
    rw [hq]
    filter_upwards [hmem] with w hw
    have hwt : w ∈ (chartAt E3 q).target := by
      refine ⟨Set.mem_univ w, ?_⟩
      simpa [chartAt_self_eq] using (show w ∈ puncE3 from hw)
    exact (chartAt E3 q).right_inv hwt
  rw [(hasFDerivAt_id _).congr_of_eventuallyEq hev |>.fderiv]; rfl

lemma isSmoothVF_punc_iff (Z : VectorField 3 puncE3) :
    IsSmoothVF 3 Z ↔ ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ (fun q : puncE3 => (Z q : E3)) := by
  constructor
  · intro hZ q₀
    simpa only [punc_triv_snd q₀] using (contMDiffAt_section q₀).mp (hZ q₀)
  · intro hZ q₀
    exact (contMDiffAt_section q₀).mpr (by simpa only [punc_triv_snd q₀] using hZ q₀)

lemma contMDiff_punc_val : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ (Subtype.val : puncE3 → E3) := by
  intro q
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev : (Subtype.val ∘ (extChartAt (𝓡 3) q).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) q q)] id := by
    have hq : extChartAt (𝓡 3) q q = q.1 := rfl
    rw [hq]
    filter_upwards [puncE3.2.mem_nhds q.2] with w hw
    have hwt : w ∈ (chartAt E3 q).target := by
      refine ⟨Set.mem_univ w, ?_⟩
      simpa [chartAt_self_eq] using (show w ∈ puncE3 from hw)
    exact (chartAt E3 q).right_inv hwt
  exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

lemma contMDiff_punc_mk {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f : N → E3} (hf : ContDiff ℝ ∞ f) (hmem : ∀ x, f x ∈ puncE3) :
    ContMDiff 𝓘(ℝ, N) (𝓡 3) ∞ (fun x => (⟨f x, hmem x⟩ : puncE3)) := by
  intro x
  rw [contMDiffAt_iff]
  have hcont : Continuous (fun y => (⟨f y, hmem y⟩ : puncE3)) :=
    Continuous.subtype_mk hf.continuous hmem
  exact ⟨hcont.continuousAt, hf.contDiffAt.contDiffWithinAt⟩

lemma hasMFDerivAt_punc_curve {g : ℝ → E3} (hg : ∀ t, g t ∈ puncE3) {t : ℝ} {v : E3}
    (hd : HasDerivAt g v t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (⟨g u, hg u⟩ : puncE3)) t
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
  ⟨by rw [ContinuousAt, tendsto_subtype_rng]; exact hd.continuousAt,
   hd.hasFDerivAt.hasFDerivWithinAt⟩

lemma curveVelocity_punc {γ : ℝ → E3} (hγ : ∀ t, γ t ∈ puncE3) {t : ℝ} {v : E3}
    (hd : HasDerivAt γ v t) :
    (curveVelocity 3 (fun u => (⟨γ u, hγ u⟩ : puncE3)) t : E3) = v := by
  dsimp only [curveVelocity]
  rw [(hasMFDerivAt_punc_curve hγ hd).mfderiv]
  exact one_smul ℝ v

lemma dirDeriv_punc_along (g : ℝ → E3) (hg : ∀ t, g t ∈ puncE3) {t : ℝ} {v : E3}
    (hd : HasDerivAt g v t) {φ : puncE3 → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (W : VectorField 3 puncE3) (hW : (W ⟨g t, hg t⟩ : E3) = v) :
    HasDerivAt (fun u => φ ⟨g u, hg u⟩) (dirDeriv 3 W φ ⟨g t, hg t⟩) t := by
  let gp : ℝ → puncE3 := fun u => ⟨g u, hg u⟩
  have hmg := hasMFDerivAt_punc_curve hg hd
  have hmφ : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t)) :=
    ((hφ (gp t)).mdifferentiableAt smooth_ne_zero).hasMFDerivAt
  have hcomp : HasFDerivAt (φ ∘ gp)
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)) t := by
    have h2 := (hmφ.comp t hmg).2
    have h3 : HasFDerivWithinAt (φ ∘ gp)
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t)).comp (ContinuousLinearMap.toSpanSingleton ℝ v))
        (Set.range (id : ℝ → ℝ)) t := h2
    exact hasFDerivWithinAt_univ.mp (Set.range_id (α := ℝ) ▸ h3)
  have hclm : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t)).comp (ContinuousLinearMap.toSpanSingleton ℝ v) =
      ContinuousLinearMap.toSpanSingleton ℝ (dirDeriv 3 W φ (gp t)) :=
    ContinuousLinearMap.ext fun r => by
      let L : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (gp t)
      have hLv : dirDeriv 3 W φ (gp t) = L v := congrArg L hW
      rw [hLv]
      change L (r • v) = r * L v
      rw [L.map_smul, smul_eq_mul]
  rw [hclm] at hcomp
  exact hasDerivAt_iff_hasFDerivAt.mpr hcomp

theorem not_question2 : ¬ Question2 := by
  intro hQ2
  obtain ⟨h, nablaH, hLC, hgeod⟩ :=
    hQ2 3 (by omega) E3 euclMetric3 euclConn3 euclConn3_isLeviCivita
      orthoVF orthoVF_generalized puncE3 mem_puncE3_iff
  let Y0 : VectorField 3 puncE3 := restrictVF 3 orthoVF puncE3
  have hY0_sm : IsSmoothVF 3 Y0 :=
    (isSmoothVF_punc_iff Y0).mpr (orthoCLM.contDiff.contMDiff.comp contMDiff_punc_val)
  have hY0_ne : ∀ q : puncE3, Y0 q ≠ 0 := fun q => (mem_puncE3_iff q.1).mp q.2
  have hcollin : ∀ q : puncE3, ∃ c : ℝ, nablaH Y0 Y0 q = c • Y0 q := by
    intro q
    let γe : ℝ → E3 := fun t => mk3
      (q.1 0 * Real.cos t - q.1 1 * Real.sin t)
      (q.1 0 * Real.sin t + q.1 1 * Real.cos t)
      (q.1 2 * Real.exp t)
    have hγm : ∀ t : ℝ, γe t ∈ puncE3 := fun t h0 => by
      apply q.2
      have h00 := congrArg (fun w : E3 => w 0) h0
      have h01 := congrArg (fun w : E3 => w 1) h0
      have h02 : q.1 2 * Real.exp t = 0 := congrArg (fun w : E3 => w 2) h0
      change q.1 0 * Real.cos t - q.1 1 * Real.sin t = 0 at h00
      change q.1 0 * Real.sin t + q.1 1 * Real.cos t = 0 at h01
      have hq2 : q.1 2 = 0 := (mul_eq_zero.mp h02).resolve_right (Real.exp_ne_zero t)
      have hsq : q.1 0 ^ 2 + q.1 1 ^ 2 = 0 := by
        calc q.1 0 ^ 2 + q.1 1 ^ 2
          _ = (q.1 0 ^ 2 + q.1 1 ^ 2) * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
              rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = (q.1 0 * Real.cos t - q.1 1 * Real.sin t) ^ 2 +
              (q.1 0 * Real.sin t + q.1 1 * Real.cos t) ^ 2 := by ring
          _ = 0 := by rw [h00, h01]; ring
      ext i; fin_cases i
      · change q.1 0 = 0; nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
      · change q.1 1 = 0; nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
      · exact hq2
    have hγ_sm : ContDiff ℝ ∞ γe := mk3CLM.contDiff.comp <|
      ((contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin)).prodMk <|
      ((contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)).prodMk <|
      (contDiff_const.mul Real.contDiff_exp)
    have hγ_d : ∀ t : ℝ, HasDerivAt γe (orthoCLM (γe t)) t := fun t => by
      have hd0 : HasDerivAt (fun u => q.1 0 * Real.cos u - q.1 1 * Real.sin u)
          (-(q.1 0 * Real.sin t + q.1 1 * Real.cos t)) t :=
        (((Real.hasDerivAt_cos t).const_mul (q.1 0)).sub
          ((Real.hasDerivAt_sin t).const_mul (q.1 1))).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun u => q.1 0 * Real.sin u + q.1 1 * Real.cos u)
          (q.1 0 * Real.cos t - q.1 1 * Real.sin t) t :=
        (((Real.hasDerivAt_sin t).const_mul (q.1 0)).add
          ((Real.hasDerivAt_cos t).const_mul (q.1 1))).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u => q.1 2 * Real.exp u) (q.1 2 * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul (q.1 2)
      exact (mk3CLM.hasFDerivAt.comp_hasDerivAt t (hd0.prodMk (hd1.prodMk hd2))).congr_deriv rfl
    let γ : ℝ → puncE3 := fun t => ⟨γe t, hγm t⟩
    have hγ0 : γ 0 = q := by
      apply Subtype.ext; ext i; fin_cases i
      · change q.1 0 * Real.cos 0 - q.1 1 * Real.sin 0 = q.1 0; simp
      · change q.1 0 * Real.sin 0 + q.1 1 * Real.cos 0 = q.1 1; simp
      · change q.1 2 * Real.exp 0 = q.1 2; simp
    have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ Set.univ :=
      (contMDiff_punc_mk hγ_sm hγm).contMDiffOn
    have hint : IsIntegralCurveOn 3 Y0 γ Set.univ :=
      ⟨isOpen_univ, Set.ordConnected_univ, hγ_cmd,
        fun t _ => curveVelocity_punc hγm (hγ_d t)⟩
    obtain ⟨J, τ, s₀, hJ, hs₀, _, hτ0, hτ_sm, hτ_pos, _, hη_sm, D, hD, hD0⟩ :=
      hgeod γ Set.univ hint 0 (Set.mem_univ 0)
    let η : ℝ → puncE3 := γ ∘ τ
    have hηs₀ : η s₀ = q := by simp only [η, Function.comp_apply, hτ0, hγ0]
    have hvel : ∀ u ∈ J, curveVelocity 3 η u = deriv τ u • Y0 (η u) := fun u hu => by
      have hdτ : HasDerivAt τ (deriv τ u) u :=
        (hτ_sm.differentiableOn smooth_ne_zero u hu).differentiableAt (hJ.mem_nhds hu) |>.hasDerivAt
      have hdc : HasDerivAt (γe ∘ τ) (deriv τ u • orthoCLM (γe (τ u))) u := by
        simpa [mul_comm] using (hγ_d (τ u)).scomp u hdτ
      exact curveVelocity_punc (fun s => hγm (τ s)) hdc
    have hτ'_sm : ContDiffOn ℝ ∞ (deriv τ) J := hτ_sm.deriv_of_isOpen hJ (m := ∞) (by simp)
    have halong : IsSmoothAlong 3 η J (fun u => Y0 (η u)) :=
      hY0_sm.comp_contMDiffOn hη_sm
    have h0 := hD0 s₀ hs₀
    rw [hD.congr_on _ _ s₀ hs₀ hvel, hD.leibniz (deriv τ) _ s₀ hs₀ hτ'_sm halong] at h0
    let a : ℝ := deriv τ s₀
    have ha : 0 < a := hτ_pos s₀ hs₀
    have hW_sm : IsSmoothVF 3 (fun r => a • Y0 r) :=
      (isSmoothVF_punc_iff _).mpr
        ((contMDiff_const : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ => a).smul ((isSmoothVF_punc_iff Y0).mp hY0_sm))
    rw [hD.comp_vf Y0 (fun r => a • Y0 r) s₀ hs₀ hY0_sm hW_sm (hvel s₀ hs₀).symm,
      hLC.smul_left (fun _ => a) Y0 Y0 (η s₀) contMDiff_const hY0_sm hY0_sm, hηs₀] at h0
    refine ⟨-(deriv (deriv τ) s₀) / (a ^ 2), ?_⟩
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha.ne'
    have h1 : (a ^ 2) • nablaH Y0 Y0 q = (-(deriv (deriv τ) s₀)) • Y0 q := by
      rw [sq, mul_smul, neg_smul]; exact eq_neg_of_add_eq_zero_right h0
    calc nablaH Y0 Y0 q = (a ^ 2)⁻¹ • ((a ^ 2) • nablaH Y0 Y0 q) := by
          rw [inv_smul_smul₀ ha2]
      _ = (-(deriv (deriv τ) s₀) / a ^ 2) • Y0 q := by rw [h1, smul_smul, div_eq_inv_mul]
  let f : puncE3 → ℝ := fun q => Real.sqrt (h.inner q (Y0 q) (Y0 q))
  have hf_pos : ∀ q : puncE3, 0 < f q := fun q => Real.sqrt_pos.mpr (h.pos q _ (hY0_ne q))
  have hf_sm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun q =>
    (Real.contDiffAt_sqrt (h.pos q _ (hY0_ne q)).ne').contMDiffAt.comp q
      (h.smooth Y0 Y0 hY0_sm hY0_sm q)
  have hfinv_sm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => (f q)⁻¹) := fun q =>
    (contDiffAt_inv ℝ (hf_pos q).ne').contMDiffAt.comp q (hf_sm q)
  let Y : VectorField 3 puncE3 := fun q => (f q)⁻¹ • Y0 q
  have hY_sm : IsSmoothVF 3 Y :=
    (isSmoothVF_punc_iff Y).mpr (hfinv_sm.smul ((isSmoothVF_punc_iff Y0).mp hY0_sm))
  have hY_unit : ∀ q : puncE3, h.inner q (Y q) (Y q) = 1 := fun q => by
    have hpos := h.pos q _ (hY0_ne q)
    simp only [Y, map_smul, LinearMap.smul_apply, smul_eq_mul, f]
    have hsq : Real.sqrt (h.inner q (Y0 q) (Y0 q)) * Real.sqrt (h.inner q (Y0 q) (Y0 q)) =
        h.inner q (Y0 q) (Y0 q) := Real.mul_self_sqrt hpos.le
    field_simp [(hf_pos q).ne']; linarith
  have hY_orth : ∀ W : VectorField 3 puncE3, IsSmoothVF 3 W → ∀ q : puncE3,
      h.inner q (nablaH W Y q) (Y q) = 0 := by
    intro W hW q
    have hmc := hLC.metric_compat W Y Y q hW hY_sm hY_sm
    simp only [hY_unit] at hmc
    have hd0 : dirDeriv 3 W (fun _ : puncE3 => (1 : ℝ)) q = 0 := by
      dsimp only [dirDeriv]; rw [mfderiv_const]; rfl
    rw [hd0, h.symm q (Y q)] at hmc; linarith
  have hY_geod : ∀ q : puncE3, nablaH Y Y q = 0 := by
    intro q
    rcases hcollin q with ⟨c, hc⟩
    have hexp : nablaH Y Y q =
        ((f q)⁻¹ * (dirDeriv 3 Y0 (fun r => (f r)⁻¹) q + (f q)⁻¹ * c)) • Y0 q := by
      calc nablaH Y Y q = (f q)⁻¹ • nablaH Y0 (fun r => (f r)⁻¹ • Y0 r) q :=
            hLC.smul_left _ Y0 Y q hfinv_sm hY0_sm hY_sm
        _ = (f q)⁻¹ • (dirDeriv 3 Y0 (fun r => (f r)⁻¹) q • Y0 q + (f q)⁻¹ • (c • Y0 q)) := by
            rw [hLC.leibniz _ Y0 Y0 q hfinv_sm hY0_sm hY0_sm, hc]
        _ = _ := by simp only [smul_add, smul_smul, add_smul, mul_add]
    have hcol : ∃ α : ℝ, nablaH Y Y q = α • Y q :=
      ⟨f q * ((f q)⁻¹ * (dirDeriv 3 Y0 (fun r => (f r)⁻¹) q + (f q)⁻¹ * c)), by
        rw [hexp]; simp only [Y, smul_smul]
        congr 1; field_simp [(hf_pos q).ne']⟩
    rcases hcol with ⟨α, hα⟩
    have ho : h.inner q (α • Y q) (Y q) = 0 := hα ▸ hY_orth Y hY_sm q
    have hsm : h.inner q (α • Y q) (Y q) = α * h.inner q (Y q) (Y q) :=
      congrFun (congrArg DFunLike.coe ((h.inner q).map_smul α (Y q))) (Y q)
    rw [hsm, hY_unit q, mul_one] at ho
    rw [hα, ho, zero_smul]
  let B : Fin 3 → VectorField 3 puncE3 :=
    ![fun _ => mk3 1 0 0, fun _ => mk3 0 1 0, fun _ => mk3 0 0 1]
  have hB_sm : ∀ i, IsSmoothVF 3 (B i) := fun i => by
    fin_cases i <;> exact (isSmoothVF_punc_iff _).mpr contMDiff_const
  have hB_decomp : ∀ (q : puncE3) (u : E3),
      (u : TangentSpace (𝓡 3) q) = u 0 • B 0 q + u 1 • B 1 q + u 2 • B 2 q := fun q u => by
    apply tv3_ext; intro k; fin_cases k
    · change u 0 = (u 0 * 1 + u 1 * 0) + u 2 * 0; ring
    · change u 1 = (u 0 * 0 + u 1 * 1) + u 2 * 0; ring
    · change u 2 = (u 0 * 0 + u 1 * 0) + u 2 * 1; ring
  have hB_sym : ∀ (i j : Fin 3) (q : puncE3), nablaH (B i) (B j) q = nablaH (B j) (B i) q := by
    intro i j q
    have htf := hLC.torsion_free (B i) (B j) (hB_sm i) (hB_sm j)
    have htest : ∀ k : Fin 3, ev3CLM k (nablaH (B i) (B j) q - nablaH (B j) (B i) q) = 0 := by
      intro k
      let φ : puncE3 → ℝ := fun r => ev3CLM k r.1
      have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ := (ev3CLM k).contDiff.contMDiff.comp contMDiff_punc_val
      have hmφ : ∀ r : puncE3, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) φ r (ev3CLM k) := fun r => by
        refine ⟨hφ.continuous.continuousAt, ?_⟩
        have hev : writtenInExtChartAt (𝓡 3) 𝓘(ℝ, ℝ) r φ =ᶠ[𝓝 (extChartAt (𝓡 3) r r)] ev3CLM k := by
          have hr : extChartAt (𝓡 3) r r = r.1 := rfl
          rw [hr]
          filter_upwards [puncE3.2.mem_nhds r.2] with w hw
          have hwt : w ∈ (chartAt E3 r).target :=
            ⟨Set.mem_univ w, by simpa [chartAt_self_eq] using (show w ∈ puncE3 from hw)⟩
          exact congrArg (ev3CLM k) ((chartAt E3 r).right_inv hwt)
        exact ((ev3CLM k).hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt
      have hd_const : ∀ (m : Fin 3) (r : puncE3),
          dirDeriv 3 (B m) φ r = ev3CLM k (B m r) := fun m r => by
        dsimp only [dirDeriv]; rw [(hmφ r).mfderiv]; rfl
      have h1 := htf.2 φ hφ q
      have hc1 : dirDeriv 3 (B j) φ = fun _ => ev3CLM k (B j q) :=
        funext fun r => by rw [hd_const]; fin_cases j <;> rfl
      have hc2 : dirDeriv 3 (B i) φ = fun _ => ev3CLM k (B i q) :=
        funext fun r => by rw [hd_const]; fin_cases i <;> rfl
      have hd_diff : dirDeriv 3 (fun r => nablaH (B i) (B j) r - nablaH (B j) (B i) r) φ q =
          ev3CLM k (nablaH (B i) (B j) q - nablaH (B j) (B i) q) := by
        dsimp only [dirDeriv]; rw [(hmφ q).mfderiv]; rfl
      have hd0 : ∀ (m : Fin 3) (c : ℝ), dirDeriv 3 (B m) (fun _ : puncE3 => c) q = 0 :=
        fun m c => by dsimp only [dirDeriv]; rw [mfderiv_const]; rfl
      rw [hd_diff, hc1, hc2, hd0 i, hd0 j, sub_self] at h1
      exact h1
    exact tv3_ext fun k => sub_eq_zero.mp (by
      have hm : ev3CLM k (nablaH (B i) (B j) q - nablaH (B j) (B i) q) =
          ev3CLM k (nablaH (B i) (B j) q) - ev3CLM k (nablaH (B j) (B i) q) :=
        (ev3CLM k).map_sub _ _
      rw [← hm]; exact htest k)
  let covAt : VectorField 3 puncE3 → puncE3 → E3 → E3 := fun Z q v =>
    v 0 • (nablaH (B 0) Z q : E3) + v 1 • (nablaH (B 1) Z q : E3) +
      v 2 • (nablaH (B 2) Z q : E3)
  have hcovAt_eq : ∀ (W Z : VectorField 3 puncE3), IsSmoothVF 3 W → IsSmoothVF 3 Z →
      ∀ q : puncE3, (nablaH W Z q : E3) = covAt Z q (W q) := by
    intro W Z hW hZ q
    have hWc := (isSmoothVF_punc_iff W).mp hW
    have hc : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun r : puncE3 => ev3CLM i (W r)) :=
      fun i => (ev3CLM i).contDiff.contMDiff.comp hWc
    have hsm : ∀ i : Fin 3, IsSmoothVF 3 (fun r => (ev3CLM i (W r)) • B i r) := fun i =>
      (isSmoothVF_punc_iff _).mpr ((hc i).smul ((isSmoothVF_punc_iff _).mp (hB_sm i)))
    let W0 : VectorField 3 puncE3 := fun r => ev3CLM 0 (W r) • B 0 r
    let W1 : VectorField 3 puncE3 := fun r => ev3CLM 1 (W r) • B 1 r
    let W2 : VectorField 3 puncE3 := fun r => ev3CLM 2 (W r) • B 2 r
    have hdecomp : W = fun r => (W0 r + W1 r) + W2 r := by
      funext r; apply tv3_ext; intro k; fin_cases k
      · change ev3CLM 0 (W r) = (ev3CLM 0 (W r) * 1 + ev3CLM 1 (W r) * 0) + ev3CLM 2 (W r) * 0
        ring
      · change ev3CLM 1 (W r) = (ev3CLM 0 (W r) * 0 + ev3CLM 1 (W r) * 1) + ev3CLM 2 (W r) * 0
        ring
      · change ev3CLM 2 (W r) = (ev3CLM 0 (W r) * 0 + ev3CLM 1 (W r) * 0) + ev3CLM 2 (W r) * 1
        ring
    have hsm01 : IsSmoothVF 3 (fun r => W0 r + W1 r) :=
      (isSmoothVF_punc_iff _).mpr
        (((isSmoothVF_punc_iff W0).mp (hsm 0)).add ((isSmoothVF_punc_iff W1).mp (hsm 1)))
    have h0 : (nablaH W Z q : E3) = (nablaH (fun r => (W0 r + W1 r) + W2 r) Z q : E3) :=
      congrArg (fun U => (nablaH U Z q : E3)) hdecomp
    have h1 : (nablaH (fun r => (W0 r + W1 r) + W2 r) Z q : E3) =
        (nablaH (fun r => W0 r + W1 r) Z q : E3) + (nablaH W2 Z q : E3) :=
      congrArg (fun v : TangentSpace (𝓡 3) q => (v : E3))
        (hLC.add_left (fun r => W0 r + W1 r) W2 Z q hsm01 (hsm 2) hZ)
    have h2 : (nablaH (fun r => W0 r + W1 r) Z q : E3) =
        (nablaH W0 Z q : E3) + (nablaH W1 Z q : E3) :=
      congrArg (fun v : TangentSpace (𝓡 3) q => (v : E3))
        (hLC.add_left W0 W1 Z q (hsm 0) (hsm 1) hZ)
    have hs0 : (nablaH W0 Z q : E3) = ev3CLM 0 (W q) • (nablaH (B 0) Z q : E3) :=
      congrArg (fun v : TangentSpace (𝓡 3) q => (v : E3))
        (hLC.smul_left (fun r => ev3CLM 0 (W r)) (B 0) Z q (hc 0) (hB_sm 0) hZ)
    have hs1 : (nablaH W1 Z q : E3) = ev3CLM 1 (W q) • (nablaH (B 1) Z q : E3) :=
      congrArg (fun v : TangentSpace (𝓡 3) q => (v : E3))
        (hLC.smul_left (fun r => ev3CLM 1 (W r)) (B 1) Z q (hc 1) (hB_sm 1) hZ)
    have hs2 : (nablaH W2 Z q : E3) = ev3CLM 2 (W q) • (nablaH (B 2) Z q : E3) :=
      congrArg (fun v : TangentSpace (𝓡 3) q => (v : E3))
        (hLC.smul_left (fun r => ev3CLM 2 (W r)) (B 2) Z q (hc 2) (hB_sm 2) hZ)
    exact h0.trans (h1.trans ((congrArg (· + (nablaH W2 Z q : E3))
      (h2.trans (congrArg₂ (· + ·) hs0 hs1))).trans (congrArg (_ + ·) hs2)))
  have hcovAt_lin : ∀ (Z : VectorField 3 puncE3) (q : puncE3),
      (∀ u v, covAt Z q (u + v) = covAt Z q u + covAt Z q v) ∧
      (∀ (a : ℝ) u, covAt Z q (a • u) = a • covAt Z q u) := fun Z q =>
    ⟨fun u v => by dsimp only [covAt]; simp only [PiLp.add_apply, add_smul]; abel,
     fun a u => by
       ext k
       change ((a * u 0) * ev3CLM k (nablaH (B 0) Z q) +
           (a * u 1) * ev3CLM k (nablaH (B 1) Z q)) +
           (a * u 2) * ev3CLM k (nablaH (B 2) Z q) =
         a * ((u 0 * ev3CLM k (nablaH (B 0) Z q) +
           u 1 * ev3CLM k (nablaH (B 1) Z q)) +
           u 2 * ev3CLM k (nablaH (B 2) Z q))
       ring⟩
  have hcovAt_orth : ∀ (q : puncE3) (v : E3), h.inner q (covAt Y q v) (Y q) = 0 := fun q v => by
    rw [← hcovAt_eq (fun _ => v) Y ((isSmoothVF_punc_iff _).mpr contMDiff_const) hY_sm q]
    exact hY_orth _ ((isSmoothVF_punc_iff _).mpr contMDiff_const) q
  have hcovAt_geod : ∀ q : puncE3, covAt Y q (Y q) = 0 := fun q => by
    rw [← hcovAt_eq Y Y hY_sm hY_sm q]; exact hY_geod q
  have hderiv_hY : ∀ (g : ℝ → E3) (hg : ∀ t, g t ∈ puncE3) (t : ℝ) (v : E3),
      HasDerivAt g v t → ∀ (w : ℝ → E3) (w' : E3), HasDerivAt w w' t →
      HasDerivAt (fun u => h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (w u))
        (h.inner ⟨g t, hg t⟩ (covAt Y ⟨g t, hg t⟩ v) (w t) +
         h.inner ⟨g t, hg t⟩ (Y ⟨g t, hg t⟩) (w' +
           ((w t) 0 • covAt (B 0) ⟨g t, hg t⟩ v +
            (w t) 1 • covAt (B 1) ⟨g t, hg t⟩ v +
            (w t) 2 • covAt (B 2) ⟨g t, hg t⟩ v))) t := by
    intro g hg t v hdg w w' hdw
    let Wv : VectorField 3 puncE3 := fun _ => v
    have hWv : IsSmoothVF 3 Wv := (isSmoothVF_punc_iff _).mpr contMDiff_const
    have hterm : ∀ i : Fin 3,
        HasDerivAt (fun u => (w u) i * h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (B i ⟨g u, hg u⟩))
          ((w' i) * h.inner ⟨g t, hg t⟩ (Y ⟨g t, hg t⟩) (B i ⟨g t, hg t⟩) +
           (w t) i * (h.inner ⟨g t, hg t⟩ (covAt Y ⟨g t, hg t⟩ v) (B i ⟨g t, hg t⟩) +
             h.inner ⟨g t, hg t⟩ (Y ⟨g t, hg t⟩) (covAt (B i) ⟨g t, hg t⟩ v))) t := by
      intro i
      have hwi : HasDerivAt (fun u => (w u) i) (w' i) t :=
        (ev3CLM i).hasFDerivAt.comp_hasDerivAt t hdw
      have hhi := dirDeriv_punc_along g hg hdg (h.smooth Y (B i) hY_sm (hB_sm i)) Wv rfl
      rw [hLC.metric_compat Wv Y (B i) ⟨g t, hg t⟩ hWv hY_sm (hB_sm i),
        hcovAt_eq Wv Y hWv hY_sm, hcovAt_eq Wv (B i) hWv (hB_sm i)] at hhi
      exact hwi.mul hhi
    have heq : (fun u => h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (w u)) = fun u =>
        (w u) 0 * h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (B 0 ⟨g u, hg u⟩) +
        (w u) 1 * h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (B 1 ⟨g u, hg u⟩) +
        (w u) 2 * h.inner ⟨g u, hg u⟩ (Y ⟨g u, hg u⟩) (B 2 ⟨g u, hg u⟩) := by
      funext u
      have hw_eq := hB_decomp ⟨g u, hg u⟩ (w u)
      conv_lhs => rw [hw_eq]
      simp [map_add, map_smul, smul_eq_mul]
    rw [heq]
    refine (((hterm 0).add (hterm 1)).add (hterm 2)).congr_deriv ?_
    have hwt := hB_decomp ⟨g t, hg t⟩ (w t)
    have hw't := hB_decomp ⟨g t, hg t⟩ w'
    have halg : ∀ (a0 a1 a2 b0 b1 b2 y0 y1 y2 c0 c1 c2 d0 d1 d2 : ℝ),
        (a0 * y0 + b0 * (c0 + d0)) + (a1 * y1 + b1 * (c1 + d1)) + (a2 * y2 + b2 * (c2 + d2)) =
        (b0 * c0 + b1 * c1 + b2 * c2) + ((a0 * y0 + a1 * y1 + a2 * y2) + (b0 * d0 + b1 * d1 + b2 * d2)) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    let qt : puncE3 := ⟨g t, hg t⟩
    let L1 : TangentSpace (𝓡 3) qt →ₗ[ℝ] ℝ := h.inner qt (covAt Y qt v)
    let L2 : TangentSpace (𝓡 3) qt →ₗ[ℝ] ℝ := h.inner qt (Y qt)
    have hrhs1 : L1 (w t) =
        (w t) 0 * L1 (B 0 qt) + (w t) 1 * L1 (B 1 qt) + (w t) 2 * L1 (B 2 qt) := by
      change L1 (w t : TangentSpace (𝓡 3) qt) = _
      conv_lhs => rw [hwt]
      rw [L1.map_add, L1.map_add, L1.map_smul, L1.map_smul, L1.map_smul]; rfl
    have hrhs2 : L2 w' =
        w' 0 * L2 (B 0 qt) + w' 1 * L2 (B 1 qt) + w' 2 * L2 (B 2 qt) := by
      change L2 (w' : TangentSpace (𝓡 3) qt) = _
      conv_lhs => rw [hw't]
      rw [L2.map_add, L2.map_add, L2.map_smul, L2.map_smul, L2.map_smul]; rfl
    let c0 : TangentSpace (𝓡 3) qt := covAt (B 0) qt v
    let c1 : TangentSpace (𝓡 3) qt := covAt (B 1) qt v
    let c2 : TangentSpace (𝓡 3) qt := covAt (B 2) qt v
    let csum : TangentSpace (𝓡 3) qt := ((w t) 0 • c0 + (w t) 1 • c1) + (w t) 2 • c2
    have hrhs3 : L2 csum = (w t) 0 * L2 c0 + (w t) 1 * L2 c1 + (w t) 2 * L2 c2 := by
      dsimp only [csum]
      rw [L2.map_add, L2.map_add, L2.map_smul, L2.map_smul, L2.map_smul]; rfl
    let w't : TangentSpace (𝓡 3) qt := w'
    have hrhs23 : L2 (w't + csum) = L2 w' + L2 csum := L2.map_add w't csum
    change _ = L1 (w t) + L2 (w't + csum)
    rw [hrhs1, hrhs23, hrhs2, hrhs3]
    exact halg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hcovB_sym : ∀ (q : puncE3) (u v : E3),
      u 0 • covAt (B 0) q v + u 1 • covAt (B 1) q v + u 2 • covAt (B 2) q v =
      v 0 • covAt (B 0) q u + v 1 • covAt (B 1) q u + v 2 • covAt (B 2) q u := by
    intro q u v
    have halg : ∀ (u0 u1 u2 v0 v1 v2 a00 a01 a02 a11 a12 a22 : ℝ),
        (u0 * ((v0 * a00 + v1 * a01) + v2 * a02) +
         u1 * ((v0 * a01 + v1 * a11) + v2 * a12)) +
         u2 * ((v0 * a02 + v1 * a12) + v2 * a22) =
        (v0 * ((u0 * a00 + u1 * a01) + u2 * a02) +
         v1 * ((u0 * a01 + u1 * a11) + u2 * a12)) +
         v2 * ((u0 * a02 + u1 * a12) + u2 * a22) :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
    ext k
    dsimp only [covAt]
    rw [hB_sym 1 0 q, hB_sym 2 0 q, hB_sym 2 1 q]
    exact halg (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
      (ev3CLM k (nablaH (B 0) (B 0) q)) (ev3CLM k (nablaH (B 0) (B 1) q))
      (ev3CLM k (nablaH (B 0) (B 2) q)) (ev3CLM k (nablaH (B 1) (B 1) q))
      (ev3CLM k (nablaH (B 1) (B 2) q)) (ev3CLM k (nablaH (B 2) (B 2) q))
  let γc : ℝ → ℝ → ℝ → E3 := fun r s θ => mk3 (r * Real.cos θ) (r * Real.sin θ) s
  let vθ : ℝ → ℝ → E3 := fun r θ => mk3 (-r * Real.sin θ) (r * Real.cos θ) 0
  let vr : ℝ → E3 := fun θ => mk3 (Real.cos θ) (Real.sin θ) 0
  let vs : E3 := mk3 0 0 1
  have hγc_mem : ∀ {r s : ℝ}, (0 < r ∨ 0 < s) → ∀ θ : ℝ, γc r s θ ∈ puncE3 := by
    intro r s hrs θ h0
    have h00 := congrArg (fun w : E3 => w 0) h0
    have h01 := congrArg (fun w : E3 => w 1) h0
    have h02 : s = 0 := congrArg (fun w : E3 => w 2) h0
    change r * Real.cos θ = 0 at h00
    change r * Real.sin θ = 0 at h01
    rcases hrs with hr | hs
    · have : r ^ 2 = 0 := by
        calc r ^ 2 = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
              rw [Real.sin_sq_add_cos_sq, mul_one]
          _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by ring
          _ = 0 := by rw [h00, h01]; ring
      nlinarith
    · linarith
  let loopI : ℝ → ℝ → ℝ := fun r s =>
    if hrs : 0 < r ∨ 0 < s then
      ∫ θ in (0 : ℝ)..per, h.inner ⟨γc r s θ, hγc_mem hrs θ⟩
        (Y ⟨γc r s θ, hγc_mem hrs θ⟩) (vθ r θ)
    else 0
  have hcont_hinner : Continuous (fun p : puncE3 × E3 × E3 => h.inner p.1 p.2.1 p.2.2) := by
    have heq : (fun p : puncE3 × E3 × E3 => h.inner p.1 p.2.1 p.2.2) = fun p =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          (p.2.1 i * p.2.2 j) * h.inner p.1 (B i p.1) (B j p.1) := by
      ext ⟨q, u, v⟩
      have hu : (u : TangentSpace (𝓡 3) q) = ∑ i : Fin 3, u i • B i q := by
        rw [Fin.sum_univ_three]; exact hB_decomp q u
      have hv : (v : TangentSpace (𝓡 3) q) = ∑ j : Fin 3, v j • B j q := by
        rw [Fin.sum_univ_three]; exact hB_decomp q v
      let L := h.inner q
      change L (u : TangentSpace (𝓡 3) q) (v : TangentSpace (𝓡 3) q) =
        ∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) * L (B i q) (B j q)
      conv_lhs => rw [hu, hv]
      rw [map_sum L]
      change (∑ i : Fin 3, (L (u i • B i q)) (∑ j : Fin 3, v j • B j q)) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : L (u i • B i q) (∑ j : Fin 3, v j • B j q) =
          u i * L (B i q) (∑ j : Fin 3, v j • B j q) :=
        congrFun (congrArg DFunLike.coe (L.map_smul (u i) (B i q))) _
      rw [hs, map_sum (L (B i q)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(L (B i q)).map_smul, smul_eq_mul, mul_assoc]
    rw [heq]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((ev3CLM i).continuous.comp continuous_snd.fst).mul
      ((ev3CLM j).continuous.comp continuous_snd.snd)).mul
      ((h.smooth (B i) (B j) (hB_sm i) (hB_sm j)).continuous.comp continuous_fst)
  have hcont_cov : ∀ (Z : VectorField 3 puncE3), IsSmoothVF 3 Z →
      Continuous (fun p : puncE3 × E3 => covAt Z p.1 p.2) := by
    intro Z hZ
    have hnb : ∀ i : Fin 3, Continuous (fun q : puncE3 => (nablaH (B i) Z q : E3)) :=
      fun i => ((isSmoothVF_punc_iff _).mp (hLC.smooth (B i) Z (hB_sm i) hZ)).continuous
    exact ((((ev3CLM 0).continuous.comp continuous_snd).smul ((hnb 0).comp continuous_fst)).add
      (((ev3CLM 1).continuous.comp continuous_snd).smul ((hnb 1).comp continuous_fst))).add
      (((ev3CLM 2).continuous.comp continuous_snd).smul ((hnb 2).comp continuous_fst))
  have hY_cont : Continuous (fun q : puncE3 => (Y q : E3)) :=
    ((isSmoothVF_punc_iff Y).mp hY_sm).continuous
  have hIr0_const : ∀ r : ℝ, 0 < r → loopI r 0 = loopI 1 0 := by
    have hdI : ∀ r₀ : ℝ, 0 < r₀ → HasDerivAt (fun r => loopI r 0) 0 r₀ := by
      intro r₀ hr₀
      let rlo : ℝ := r₀ / 2
      let rhi : ℝ := r₀ + 1
      have hrlo : 0 < rlo := half_pos hr₀
      let G' : {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ → ℝ := fun p =>
        let r := p.1.1
        let θ := p.2
        let q : puncE3 := ⟨γc r 0 θ, hγc_mem (Or.inl (lt_of_lt_of_le hrlo p.1.2.1)) θ⟩
        h.inner q (covAt Y q (vr θ)) (vθ r θ) +
        h.inner q (Y q) (mk3 (-Real.sin θ) (Real.cos θ) 0 +
          ((vθ r θ) 0 • covAt (B 0) q (vr θ) +
           (vθ r θ) 1 • covAt (B 1) q (vr θ) +
           (vθ r θ) 2 • covAt (B 2) q (vr θ)))
      have hq_c : Continuous (fun p : {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ =>
          (⟨γc p.1.1 0 p.2, hγc_mem (Or.inl (lt_of_lt_of_le hrlo p.1.2.1)) p.2⟩ : puncE3)) :=
        Continuous.subtype_mk (mk3CLM.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).mul
            (Real.continuous_cos.comp continuous_snd)).prodMk
            (((continuous_subtype_val.comp continuous_fst).mul
              (Real.continuous_sin.comp continuous_snd)).prodMk continuous_const))) _
      have hvr_c : Continuous vr := mk3CLM.continuous.comp
        (Real.continuous_cos.prodMk (Real.continuous_sin.prodMk continuous_const))
      have hvθ_c : Continuous (fun p : ℝ × ℝ => vθ p.1 p.2) := mk3CLM.continuous.comp
        ((continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd)).prodMk
          ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk continuous_const))
      have hG'_c : Continuous G' := by
        have hvv : Continuous (fun p : {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ => vθ p.1.1 p.2) :=
          hvθ_c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        have hrr : Continuous (fun p : {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ => vr p.2) :=
          hvr_c.comp continuous_snd
        have ht1 := hcont_hinner.comp (hq_c.prodMk
          (((hcont_cov Y hY_sm).comp (hq_c.prodMk hrr)).prodMk hvv))
        let DomR := {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ
        let qR : DomR → puncE3 := fun p =>
          ⟨γc p.1.1 0 p.2, hγc_mem (Or.inl (lt_of_lt_of_le hrlo p.1.2.1)) p.2⟩
        have hqrr : Continuous (fun p : DomR => (qR p, vr p.2)) := hq_c.prodMk hrr
        have hcb : ∀ i : Fin 3, Continuous (fun p : DomR =>
            ((vθ p.1.1 p.2) i) • covAt (B i) (qR p) (vr p.2)) := fun i => by
          have h1 : Continuous (fun p : DomR => (vθ p.1.1 p.2) i) := (ev3CLM i).continuous.comp hvv
          have h2 : Continuous (fun p : DomR => covAt (B i) (qR p) (vr p.2)) :=
            Continuous.comp (g := fun x : puncE3 × E3 => covAt (B i) x.1 x.2)
              (f := fun p : DomR => (qR p, vr p.2)) (hcont_cov (B i) (hB_sm i)) hqrr
          exact h1.smul h2
        have hvd : Continuous (fun p : {r : ℝ // r ∈ Set.Icc rlo rhi} × ℝ =>
            mk3 (-Real.sin p.2) (Real.cos p.2) 0) :=
          mk3CLM.continuous.comp ((Real.continuous_sin.neg.comp continuous_snd).prodMk
            ((Real.continuous_cos.comp continuous_snd).prodMk continuous_const))
        have ht2 := hcont_hinner.comp (hq_c.prodMk ((hY_cont.comp hq_c).prodMk
          (hvd.add (((hcb 0).add (hcb 1)).add (hcb 2)))))
        exact ht1.add ht2
      have : CompactSpace {r : ℝ // r ∈ Set.Icc rlo rhi} := isCompact_iff_compactSpace.mp isCompact_Icc
      rcases (isCompact_univ.prod (isCompact_uIcc (a := (0 : ℝ)) (b := per))).exists_bound_of_continuousOn
        hG'_c.continuousOn with ⟨M, hM⟩
      have hF_c : ∀ (r : ℝ) (hr : 0 < r), Continuous (fun θ : ℝ =>
          h.inner ⟨γc r 0 θ, hγc_mem (Or.inl hr) θ⟩
            (Y ⟨γc r 0 θ, hγc_mem (Or.inl hr) θ⟩) (vθ r θ)) := fun r hr => by
        have hqc : Continuous (fun θ : ℝ => (⟨γc r 0 θ, hγc_mem (Or.inl hr) θ⟩ : puncE3)) :=
          Continuous.subtype_mk (mk3CLM.continuous.comp
            ((continuous_const.mul Real.continuous_cos).prodMk
              ((continuous_const.mul Real.continuous_sin).prodMk continuous_const))) _
        exact hcont_hinner.comp (hqc.prodMk ((hY_cont.comp hqc).prodMk
          (hvθ_c.comp (continuous_const.prodMk continuous_id))))
      have hmem_Icc : Set.Icc rlo rhi ∈ 𝓝 r₀ :=
        Icc_mem_nhds (by dsimp [rlo]; linarith) (by dsimp [rhi]; linarith)
      have hr0_in : r₀ ∈ Set.Icc rlo rhi := ⟨by dsimp [rlo]; linarith, by dsimp [rhi]; linarith⟩
      have hF'_eq : ∀ r (hr : r ∈ Set.Icc rlo rhi) θ,
          G' (⟨r, hr⟩, θ) =
            deriv (fun u => h.inner ⟨γc r 0 u, hγc_mem (Or.inl (lt_of_lt_of_le hrlo hr.1)) u⟩
              (Y ⟨γc r 0 u, hγc_mem (Or.inl (lt_of_lt_of_le hrlo hr.1)) u⟩) (vr u)) θ := by
        intro r hr θ
        have hrp : 0 < r := lt_of_lt_of_le hrlo hr.1
        let q : puncE3 := ⟨γc r 0 θ, hγc_mem (Or.inl hrp) θ⟩
        have hdθ_g : HasDerivAt (fun u => γc r 0 u) (vθ r θ) θ := by
          have h1 : HasDerivAt (fun u => r * Real.cos u) (-r * Real.sin θ) θ := by
            simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
          have h2 : HasDerivAt (fun u => r * Real.sin u) (r * Real.cos θ) θ :=
            (Real.hasDerivAt_sin θ).const_mul r
          exact (mk3CLM.hasFDerivAt.comp_hasDerivAt θ
            (h1.prodMk (h2.prodMk (hasDerivAt_const θ 0)))).congr_deriv rfl
        have hdθ_vr : HasDerivAt vr (mk3 (-Real.sin θ) (Real.cos θ) 0) θ :=
          (mk3CLM.hasFDerivAt.comp_hasDerivAt θ
            ((Real.hasDerivAt_cos θ).prodMk
              ((Real.hasDerivAt_sin θ).prodMk (hasDerivAt_const θ 0)))).congr_deriv rfl
        have hψ := hderiv_hY (fun u => γc r 0 u) (hγc_mem (Or.inl hrp)) θ (vθ r θ)
          hdθ_g vr _ hdθ_vr
        rw [hψ.deriv, ← hcovB_sym q (vθ r θ) (vr θ)]
        have hvθ_Y : vθ r θ = f q • (Y q : E3) := by
          simp only [Y, smul_smul, mul_inv_cancel₀ (hf_pos q).ne', one_smul]
          ext k; fin_cases k <;> simp [vθ, Y0, restrictVF, orthoVF, orthoCLM_apply, q, γc, mk3]
        dsimp only [G']
        have ht1 : h.inner q (covAt Y q (vr θ)) (vθ r θ) = 0 := by
          change h.inner q (covAt Y q (vr θ)) (vθ r θ : E3) = 0
          rw [hvθ_Y, map_smul, smul_eq_mul, hcovAt_orth q (vr θ), mul_zero]
        have ht2 : h.inner q (covAt Y q (vθ r θ)) (vr θ) = 0 := by
          let yq : E3 := Y q
          have hc0 : (covAt Y q (vθ r θ) : TangentSpace (𝓡 3) q) = 0 :=
            (congrArg (covAt Y q) hvθ_Y).trans
              (((hcovAt_lin Y q).2 (f q) yq).trans
                ((congrArg (f q • ·) (hcovAt_geod q)).trans (smul_zero (f q))))
          change h.inner q (covAt Y q (vθ r θ) : TangentSpace (𝓡 3) q) (vr θ) = 0
          rw [hc0]; exact congrFun (congrArg DFunLike.coe (h.inner q).map_zero) (vr θ)
        linarith
      have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r θ => if hr : 0 < r then
          h.inner ⟨γc r 0 θ, hγc_mem (Or.inl hr) θ⟩
            (Y ⟨γc r 0 θ, hγc_mem (Or.inl hr) θ⟩) (vθ r θ) else 0)
        (F' := fun r θ => if hr : r ∈ Set.Icc rlo rhi then G' (⟨r, hr⟩, θ) else 0)
        (μ := MeasureTheory.volume) (s := Set.Icc rlo rhi) (bound := fun _ => M) (x₀ := r₀) (a := 0) (b := per)
        hmem_Icc
        (by filter_upwards [hmem_Icc] with r hr
            have hrp : 0 < r := lt_of_lt_of_le hrlo hr.1
            have hfn : (fun θ => if h' : 0 < r then
                h.inner ⟨γc r 0 θ, hγc_mem (Or.inl h') θ⟩
                  (Y ⟨γc r 0 θ, hγc_mem (Or.inl h') θ⟩) (vθ r θ) else 0) =
                fun θ => h.inner ⟨γc r 0 θ, hγc_mem (Or.inl hrp) θ⟩
                  (Y ⟨γc r 0 θ, hγc_mem (Or.inl hrp) θ⟩) (vθ r θ) :=
              funext fun θ => dif_pos hrp
            rw [hfn]; exact (hF_c r hrp).aestronglyMeasurable)
        (by have hfn : (fun θ => if h' : 0 < r₀ then
                h.inner ⟨γc r₀ 0 θ, hγc_mem (Or.inl h') θ⟩
                  (Y ⟨γc r₀ 0 θ, hγc_mem (Or.inl h') θ⟩) (vθ r₀ θ) else 0) =
                fun θ => h.inner ⟨γc r₀ 0 θ, hγc_mem (Or.inl hr₀) θ⟩
                  (Y ⟨γc r₀ 0 θ, hγc_mem (Or.inl hr₀) θ⟩) (vθ r₀ θ) :=
              funext fun θ => dif_pos hr₀
            rw [hfn]; exact (hF_c r₀ hr₀).intervalIntegrable (μ := MeasureTheory.volume) 0 per)
        (by have hfn : (fun θ => if hr : r₀ ∈ Set.Icc rlo rhi then G' (⟨r₀, hr⟩, θ) else 0) =
                fun θ => G' (⟨r₀, hr0_in⟩, θ) := funext fun θ => dif_pos hr0_in
            rw [hfn]
            exact (hG'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ hθ r hr => by
          simp only [dif_pos hr]; exact hM (⟨r, hr⟩, θ) ⟨trivial, Set.uIoc_subset_uIcc hθ⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun θ _ r hr => by
          have hrp : 0 < r := lt_of_lt_of_le hrlo hr.1
          simp only [dif_pos hr]
          let rpos : ℝ → ℝ := fun u => max u (rlo / 2)
          have hrp_all : ∀ u, 0 < rpos u := fun u => lt_of_lt_of_le (half_pos hrlo) (le_max_right _ _)
          have hdr_g : HasDerivAt (fun u => γc (rpos u) 0 θ) (vr θ) r := by
            have hmax : rpos =ᶠ[𝓝 r] id := by
              filter_upwards [Ioi_mem_nhds (show rlo / 2 < r by linarith [hrlo, hr.1])] with u hu
              exact max_eq_left hu.le
            have hid : HasDerivAt rpos 1 r := (hasDerivAt_id r).congr_of_eventuallyEq hmax
            exact (mk3CLM.hasFDerivAt.comp_hasDerivAt r
              (((hid.mul_const _).congr_deriv (one_mul _)).prodMk
                (((hid.mul_const _).congr_deriv (one_mul _)).prodMk
                  (hasDerivAt_const r 0)))).congr_deriv rfl
          have hdr_v : HasDerivAt (fun u => vθ u θ) (mk3 (-Real.sin θ) (Real.cos θ) 0) r :=
            (mk3CLM.hasFDerivAt.comp_hasDerivAt r
              ((((hasDerivAt_id r).neg.mul_const _).congr_deriv (by ring)).prodMk
                ((((hasDerivAt_id r).mul_const _).congr_deriv (one_mul _)).prodMk
                  (hasDerivAt_const r 0)))).congr_deriv rfl
          have hmain := hderiv_hY (fun u => γc (rpos u) 0 θ)
            (fun u => hγc_mem (Or.inl (hrp_all u)) θ) r (vr θ) hdr_g (fun u => vθ u θ) _ hdr_v
          have hev : (fun u => if hu : 0 < u then
              h.inner ⟨γc u 0 θ, hγc_mem (Or.inl hu) θ⟩
                (Y ⟨γc u 0 θ, hγc_mem (Or.inl hu) θ⟩) (vθ u θ) else 0) =ᶠ[𝓝 r]
              (fun u => h.inner ⟨γc (rpos u) 0 θ, hγc_mem (Or.inl (hrp_all u)) θ⟩
                (Y ⟨γc (rpos u) 0 θ, hγc_mem (Or.inl (hrp_all u)) θ⟩) (vθ u θ)) := by
            filter_upwards [Ioi_mem_nhds (show rlo / 2 < r by linarith [hrlo, hr.1])] with u hu
            have hup : 0 < u := lt_trans (half_pos hrlo) hu
            have hru : rpos u = u := max_eq_left hu.le
            have hqu : (⟨γc u 0 θ, hγc_mem (Or.inl hup) θ⟩ : puncE3) =
                ⟨γc (rpos u) 0 θ, hγc_mem (Or.inl (hrp_all u)) θ⟩ :=
              Subtype.ext (congrArg (fun x => γc x 0 θ) hru.symm)
            exact (dif_pos hup).trans
              (congrArg (fun p : puncE3 => h.inner p (Y p) (vθ u θ)) hqu)
          have hr0e : rpos r = r := max_eq_left (by linarith [hrlo, hr.1])
          have hqr : (⟨γc (rpos r) 0 θ, hγc_mem (Or.inl (hrp_all r)) θ⟩ : puncE3) =
              ⟨γc r 0 θ, hγc_mem (Or.inl hrp) θ⟩ := Subtype.ext (congrArg (fun x => γc x 0 θ) hr0e)
          refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
          exact congrArg (fun p : puncE3 =>
            h.inner p (covAt Y p (vr θ)) (vθ r θ) +
            h.inner p (Y p) (mk3 (-Real.sin θ) (Real.cos θ) 0 +
              ((vθ r θ) 0 • covAt (B 0) p (vr θ) + (vθ r θ) 1 • covAt (B 1) p (vr θ) +
               (vθ r θ) 2 • covAt (B 2) p (vr θ)))) hqr)).2
      have hint0 : (∫ θ in (0 : ℝ)..per,
          if hr : r₀ ∈ Set.Icc rlo rhi then G' (⟨r₀, hr⟩, θ) else 0) = 0 := by
        simp only [dif_pos hr0_in]
        let ψ : ℝ → ℝ := fun θ =>
          h.inner ⟨γc r₀ 0 θ, hγc_mem (Or.inl hr₀) θ⟩
            (Y ⟨γc r₀ 0 θ, hγc_mem (Or.inl hr₀) θ⟩) (vr θ)
        have hψ_d : ∀ θ, HasDerivAt ψ (G' (⟨r₀, hr0_in⟩, θ)) θ := fun θ => by
          have hdθ_g : HasDerivAt (fun u => γc r₀ 0 u) (vθ r₀ θ) θ := by
            have h1 : HasDerivAt (fun u => r₀ * Real.cos u) (-r₀ * Real.sin θ) θ := by
              simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r₀
            exact (mk3CLM.hasFDerivAt.comp_hasDerivAt θ
              (h1.prodMk (((Real.hasDerivAt_sin θ).const_mul r₀).prodMk
                (hasDerivAt_const θ 0)))).congr_deriv rfl
          have hdθ_vr : HasDerivAt vr (mk3 (-Real.sin θ) (Real.cos θ) 0) θ :=
            (mk3CLM.hasFDerivAt.comp_hasDerivAt θ
              ((Real.hasDerivAt_cos θ).prodMk
                ((Real.hasDerivAt_sin θ).prodMk (hasDerivAt_const θ 0)))).congr_deriv rfl
          have hd := hderiv_hY _ (hγc_mem (Or.inl hr₀)) θ _ hdθ_g vr _ hdθ_vr
          exact hd.congr_deriv (by rw [hF'_eq r₀ hr0_in θ, hd.deriv])
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hψ_d θ)
          ((hG'_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 per)
        have hper : ψ per = ψ 0 := by
          have hg_eq : γc r₀ 0 per = γc r₀ 0 0 := by
            dsimp only [γc, per]; simp [Real.cos_two_pi, Real.sin_two_pi]
          have hv_eq : vr per = vr 0 := by
            dsimp only [vr, per]; simp [Real.cos_two_pi, Real.sin_two_pi]
          have hq_eq : (⟨γc r₀ 0 per, hγc_mem (Or.inl hr₀) per⟩ : puncE3) =
              ⟨γc r₀ 0 0, hγc_mem (Or.inl hr₀) 0⟩ := Subtype.ext hg_eq
          dsimp only [ψ]; rw [hq_eq, hv_eq]
        rw [hftc, hper, sub_self]
      rw [hint0] at hdom
      refine hdom.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr₀] with r hr
      exact (dif_pos (Or.inl hr : 0 < r ∨ 0 < (0 : ℝ))).trans
        (intervalIntegral.integral_congr fun t _ => by rw [dif_pos (show 0 < r from hr)])
    intro r hr
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hdI x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hx]
        exact (hdI x hx).hasFDerivAt.fderiv.trans (by ext; simp))
      (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr zero_lt_one)
  have hIrs_const : ∀ r : ℝ, 0 < r → loopI r 1 = loopI r 0 := by
    intro r hr
    have hdS : ∀ s₀ : ℝ, HasDerivAt (fun s => loopI r s) 0 s₀ := by
      intro s₀
      let slo : ℝ := s₀ - 1
      let shi : ℝ := s₀ + 1
      let Hs : {s : ℝ // s ∈ Set.Icc slo shi} × ℝ → ℝ := fun p =>
        let s := p.1.1
        let θ := p.2
        let q : puncE3 := ⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩
        h.inner q (covAt Y q vs) (vθ r θ) +
        h.inner q (Y q) ((0 : E3) +
          ((vθ r θ) 0 • covAt (B 0) q vs +
           (vθ r θ) 1 • covAt (B 1) q vs +
           (vθ r θ) 2 • covAt (B 2) q vs))
      have hq_c : Continuous (fun p : {s : ℝ // s ∈ Set.Icc slo shi} × ℝ =>
          (⟨γc r p.1.1 p.2, hγc_mem (Or.inl hr) p.2⟩ : puncE3)) :=
        Continuous.subtype_mk (mk3CLM.continuous.comp
          ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).prodMk
            ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).prodMk
              (continuous_subtype_val.comp continuous_fst)))) _
      have hvθ_c : Continuous (fun θ : ℝ => vθ r θ) :=
        mk3CLM.continuous.comp ((continuous_const.mul Real.continuous_sin).prodMk
          ((continuous_const.mul Real.continuous_cos).prodMk continuous_const))
      have hHs_c : Continuous Hs := by
        let DomS := {s : ℝ // s ∈ Set.Icc slo shi} × ℝ
        let qS : DomS → puncE3 := fun p => ⟨γc r p.1.1 p.2, hγc_mem (Or.inl hr) p.2⟩
        have hvv : Continuous (fun p : DomS => vθ r p.2) := hvθ_c.comp continuous_snd
        have hqvs : Continuous (fun p : DomS => (qS p, vs)) :=
          hq_c.prodMk (continuous_const : Continuous fun _ : DomS => vs)
        have ht1 := hcont_hinner.comp (hq_c.prodMk
          (((hcont_cov Y hY_sm).comp hqvs).prodMk hvv))
        have hcb : ∀ i : Fin 3, Continuous (fun p : DomS =>
            ((vθ r p.2) i) • covAt (B i) (qS p) vs) := fun i => by
          have h1 : Continuous (fun p : DomS => (vθ r p.2) i) := (ev3CLM i).continuous.comp hvv
          have h2 : Continuous (fun p : DomS => covAt (B i) (qS p) vs) :=
            Continuous.comp (g := fun x : puncE3 × E3 => covAt (B i) x.1 x.2)
              (f := fun p : DomS => (qS p, vs)) (hcont_cov (B i) (hB_sm i)) hqvs
          exact h1.smul h2
        have ht2 := hcont_hinner.comp (hq_c.prodMk ((hY_cont.comp hq_c).prodMk
          ((continuous_const : Continuous fun _ : DomS => (0 : E3)).add
            (((hcb 0).add (hcb 1)).add (hcb 2)))))
        exact ht1.add ht2
      have : CompactSpace {s : ℝ // s ∈ Set.Icc slo shi} := isCompact_iff_compactSpace.mp isCompact_Icc
      rcases (isCompact_univ.prod (isCompact_uIcc (a := (0 : ℝ)) (b := per))).exists_bound_of_continuousOn
        hHs_c.continuousOn with ⟨M, hM⟩
      have hF_c : ∀ s : ℝ, Continuous (fun θ : ℝ =>
          h.inner ⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩
            (Y ⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩) (vθ r θ)) := fun s => by
        have hqc : Continuous (fun θ : ℝ => (⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩ : puncE3)) :=
          Continuous.subtype_mk (mk3CLM.continuous.comp
            ((continuous_const.mul Real.continuous_cos).prodMk
              ((continuous_const.mul Real.continuous_sin).prodMk continuous_const))) _
        exact hcont_hinner.comp (hqc.prodMk ((hY_cont.comp hqc).prodMk hvθ_c))
      have hmem_Icc : Set.Icc slo shi ∈ 𝓝 s₀ :=
        Icc_mem_nhds (by dsimp [slo]; linarith) (by dsimp [shi]; linarith)
      have hs0_in : s₀ ∈ Set.Icc slo shi := ⟨by dsimp [slo]; linarith, by dsimp [shi]; linarith⟩
      have hdom := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s θ => h.inner ⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩
          (Y ⟨γc r s θ, hγc_mem (Or.inl hr) θ⟩) (vθ r θ))
        (F' := fun s θ => if hs : s ∈ Set.Icc slo shi then Hs (⟨s, hs⟩, θ) else 0)
        (μ := MeasureTheory.volume) (s := Set.Icc slo shi) (bound := fun _ => M) (x₀ := s₀) (a := 0) (b := per)
        hmem_Icc
        (Filter.Eventually.of_forall fun s => (hF_c s).aestronglyMeasurable)
        ((hF_c s₀).intervalIntegrable (μ := MeasureTheory.volume) 0 per)
        (by have hfn : (fun θ => if hs : s₀ ∈ Set.Icc slo shi then Hs (⟨s₀, hs⟩, θ) else 0) =
                fun θ => Hs (⟨s₀, hs0_in⟩, θ) := funext fun θ => dif_pos hs0_in
            rw [hfn]
            exact (hHs_c.comp ((continuous_const :
              Continuous fun _ : ℝ => (⟨s₀, hs0_in⟩ : {s : ℝ // s ∈ Set.Icc slo shi})).prodMk
                continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun θ hθ s hs => by
          simp only [dif_pos hs]; exact hM (⟨s, hs⟩, θ) ⟨trivial, Set.uIoc_subset_uIcc hθ⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun θ _ s hs => by
          simp only [dif_pos hs]
          have hds_g : HasDerivAt (fun u => γc r u θ) vs s :=
            (mk3CLM.hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
                (hasDerivAt_id s)))).congr_deriv rfl
          exact hderiv_hY (fun u => γc r u θ) (fun u => hγc_mem (Or.inl hr) θ) s vs hds_g
            (fun _ => vθ r θ) 0 (hasDerivAt_const s _))).2
      have hint0 : (∫ θ in (0 : ℝ)..per,
          if hs : s₀ ∈ Set.Icc slo shi then Hs (⟨s₀, hs⟩, θ) else 0) = 0 := by
        simp only [dif_pos hs0_in]
        let ψ : ℝ → ℝ := fun θ =>
          h.inner ⟨γc r s₀ θ, hγc_mem (Or.inl hr) θ⟩
            (Y ⟨γc r s₀ θ, hγc_mem (Or.inl hr) θ⟩) vs
        have hψ_d : ∀ θ, HasDerivAt ψ (Hs (⟨s₀, hs0_in⟩, θ)) θ := fun θ => by
          let q : puncE3 := ⟨γc r s₀ θ, hγc_mem (Or.inl hr) θ⟩
          have hdθ_g : HasDerivAt (fun u => γc r s₀ u) (vθ r θ) θ := by
            have h1 : HasDerivAt (fun u => r * Real.cos u) (-r * Real.sin θ) θ := by
              simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
            exact (mk3CLM.hasFDerivAt.comp_hasDerivAt θ
              (h1.prodMk (((Real.hasDerivAt_sin θ).const_mul r).prodMk
                (hasDerivAt_const θ s₀)))).congr_deriv rfl
          have hd := hderiv_hY (fun u => γc r s₀ u) (hγc_mem (Or.inl hr)) θ (vθ r θ) hdθ_g
            (fun _ => vs) 0 (hasDerivAt_const θ vs)
          refine hd.congr_deriv ?_
          dsimp only [Hs]
          rw [← hcovB_sym q (vθ r θ) vs]
          let yq : E3 := Y q
          have hvθ_eq : vθ r θ = f q • yq + (-s₀) • vs := by
            have hfy : f q • yq = (Y0 q : E3) := by
              change f q • ((f q)⁻¹ • (Y0 q : E3)) = (Y0 q : E3)
              rw [smul_smul, mul_inv_cancel₀ (hf_pos q).ne', one_smul]
            rw [hfy]
            ext k; fin_cases k <;>
              simp [vθ, vs, Y0, restrictVF, orthoVF, orthoCLM_apply, q, γc, mk3]
          have hdiff : h.inner q (covAt Y q (vθ r θ)) vs = h.inner q (covAt Y q vs) (vθ r θ) := by
            have hcov_v : (covAt Y q (vθ r θ) : TangentSpace (𝓡 3) q) =
                (-s₀) • (covAt Y q vs : TangentSpace (𝓡 3) q) :=
              (congrArg (covAt Y q) hvθ_eq).trans
                (((hcovAt_lin Y q).1 (f q • yq) ((-s₀) • vs)).trans
                  ((congrArg₂ (· + ·)
                    (((hcovAt_lin Y q).2 (f q) yq).trans
                      ((congrArg (f q • ·) (hcovAt_geod q)).trans (smul_zero (f q))))
                    ((hcovAt_lin Y q).2 (-s₀) vs)).trans (zero_add _)))
            have hl : h.inner q (covAt Y q (vθ r θ)) vs = -s₀ * h.inner q (covAt Y q vs) vs :=
              (congrArg (fun u : TangentSpace (𝓡 3) q => h.inner q u vs) hcov_v).trans
                (congrFun (congrArg DFunLike.coe
                  ((h.inner q).map_smul (-s₀) (covAt Y q vs))) vs)
            have hr' : h.inner q (covAt Y q vs) (vθ r θ) = -s₀ * h.inner q (covAt Y q vs) vs := by
              let L : TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ := h.inner q (covAt Y q vs)
              let vst : TangentSpace (𝓡 3) q := vs
              have hvT : (vθ r θ : TangentSpace (𝓡 3) q) = f q • Y q + (-s₀) • vst := hvθ_eq
              have h1 : L (f q • Y q) = 0 :=
                (L.map_smul (f q) (Y q)).trans
                  ((congrArg (f q * ·) (hcovAt_orth q vs)).trans (mul_zero (f q)))
              have h2 : L ((-s₀) • vst) = -s₀ * L vst := L.map_smul (-s₀) vst
              exact (congrArg L hvT).trans
                ((L.map_add (f q • Y q) ((-s₀) • vst)).trans
                  ((congrArg₂ (· + ·) h1 h2).trans (zero_add _)))
            rw [hl, hr']
          linarith
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hψ_d θ)
          ((hHs_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 per)
        have hper : ψ per = ψ 0 := by
          have hq_eq : (⟨γc r s₀ per, hγc_mem (Or.inl hr) per⟩ : puncE3) =
              ⟨γc r s₀ 0, hγc_mem (Or.inl hr) 0⟩ := by
            apply Subtype.ext; dsimp only [γc, per]; simp [Real.cos_two_pi, Real.sin_two_pi]
          dsimp only [ψ]; rw [hq_eq]
        rw [hftc, hper, sub_self]
      rw [hint0] at hdom
      exact hdom.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        simp only [loopI, dif_pos (Or.inl hr : 0 < r ∨ 0 < s)])
    exact is_const_of_deriv_eq_zero (fun s => (hdS s).differentiableAt)
      (fun s => (hdS s).deriv) 1 0
  have hI10_pos : 0 < loopI 1 0 := by
    have h1 : (0 : ℝ) < 1 ∨ (0 : ℝ) < 0 := Or.inl zero_lt_one
    simp only [loopI, dif_pos h1]
    have heq : ∀ θ : ℝ,
        h.inner ⟨γc 1 0 θ, hγc_mem h1 θ⟩ (Y ⟨γc 1 0 θ, hγc_mem h1 θ⟩) (vθ 1 θ) =
          f ⟨γc 1 0 θ, hγc_mem h1 θ⟩ := fun θ => by
      let q : puncE3 := ⟨γc 1 0 θ, hγc_mem h1 θ⟩
      have hv : (vθ 1 θ : TangentSpace (𝓡 3) q) = f q • Y q := by
        simp only [Y, smul_smul, mul_inv_cancel₀ (hf_pos q).ne', one_smul]
        apply tv3_ext; intro k; fin_cases k <;>
          simp [vθ, Y0, restrictVF, orthoVF, orthoCLM_apply, q, γc, mk3, ev3CLM_apply]
      change h.inner q (Y q) (vθ 1 θ : TangentSpace (𝓡 3) q) = f q
      rw [hv, map_smul, smul_eq_mul, hY_unit q, mul_one]
    simp_rw [heq]
    have hfc : Continuous (fun θ : ℝ => f ⟨γc 1 0 θ, hγc_mem h1 θ⟩) :=
      hf_sm.continuous.comp (Continuous.subtype_mk (mk3CLM.continuous.comp
        ((continuous_const.mul Real.continuous_cos).prodMk
          ((continuous_const.mul Real.continuous_sin).prodMk continuous_const))) _)
    exact intervalIntegral.integral_pos per_pos hfc.continuousOn
      (fun θ _ => (hf_pos _).le) ⟨0, Set.left_mem_Icc.mpr per_pos.le, hf_pos _⟩
  have hI_lim : Continuous (fun r : ℝ => loopI r 1) := by
    have heq : (fun r : ℝ => loopI r 1) = fun r : ℝ =>
        ∫ θ in (0 : ℝ)..per, h.inner ⟨γc r 1 θ, hγc_mem (Or.inr zero_lt_one) θ⟩
          (Y ⟨γc r 1 θ, hγc_mem (Or.inr zero_lt_one) θ⟩) (vθ r θ) :=
      funext fun r => by simp only [loopI, dif_pos (Or.inr zero_lt_one : 0 < r ∨ 0 < (1 : ℝ))]
    rw [heq]
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        h.inner ⟨γc p.1 1 p.2, hγc_mem (Or.inr zero_lt_one) p.2⟩
          (Y ⟨γc p.1 1 p.2, hγc_mem (Or.inr zero_lt_one) p.2⟩) (vθ p.1 p.2)) := by
      have hqc : Continuous (fun p : ℝ × ℝ =>
          (⟨γc p.1 1 p.2, hγc_mem (Or.inr zero_lt_one) p.2⟩ : puncE3)) :=
        Continuous.subtype_mk (mk3CLM.continuous.comp
          ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
            ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).prodMk
              continuous_const))) _
      have hvc : Continuous (fun p : ℝ × ℝ => vθ p.1 p.2) :=
        mk3CLM.continuous.comp
          ((continuous_fst.neg.mul (Real.continuous_sin.comp continuous_snd)).prodMk
            ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
              continuous_const))
      exact hcont_hinner.comp (hqc.prodMk ((hY_cont.comp hqc).prodMk hvc))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 per
  have hI01 : loopI 0 1 = 0 := by
    have h01 : (0 : ℝ) < 0 ∨ (0 : ℝ) < 1 := Or.inr zero_lt_one
    have hz : ∀ θ : ℝ, h.inner ⟨γc 0 1 θ, hγc_mem h01 θ⟩
        (Y ⟨γc 0 1 θ, hγc_mem h01 θ⟩) (vθ 0 θ) = 0 := fun θ => by
      let q0 : puncE3 := ⟨γc 0 1 θ, hγc_mem h01 θ⟩
      have hv0 : (vθ 0 θ : TangentSpace (𝓡 3) q0) = 0 :=
        tv3_ext (M := puncE3) (p := q0) fun k => by
          fin_cases k <;> simp [vθ, mk3, ev3CLM_apply]
      exact (congrArg (h.inner q0 (Y q0)) hv0).trans (h.inner q0 (Y q0)).map_zero
    simp [loopI, dif_pos h01, hz]
  have htend : Filter.Tendsto (fun n : ℕ => loopI ((1 : ℝ) / ((n : ℝ) + 1)) 1)
      Filter.atTop (𝓝 (loopI 0 1)) :=
    (hI_lim.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hconst_seq : (fun n : ℕ => loopI ((1 : ℝ) / ((n : ℝ) + 1)) 1) = fun _ => loopI 1 0 :=
    funext fun n => by
      have hp : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [hIrs_const _ hp, hIr0_const _ hp]
  rw [hconst_seq, hI01] at htend
  have heq0 : loopI 1 0 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  linarith

theorem disproof_main : ¬ (type_of% @OMA.S_mo_315094.main) := by
  rintro (h1 | h2)
  · exact not_question1 h1
  · exact not_question2 h2

end Mo315094

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315094.main) :=
  Mo315094.disproof_main
