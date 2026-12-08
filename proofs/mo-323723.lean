import OMAStatements.S_mo_323723
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Solution to MathOverflow 323723 (first question)

On the unit circle `M = ℝ / ℤ` equipped with its standard smooth flat Riemannian metric, Haar
volume measure, and the half-flux purely imaginary `1`-form `A = π i dθ` defining the Hermitian
connection `∇ = d + A` on `M × ℂ`, the self-adjoint Friedrichs extension of `L = ∇^* ∇` is
diagonalized in the Fourier basis `e_k(θ) = exp(2π i k θ)` (`k ∈ ℤ`) with eigenvalues
`(2π(k + 1/2))²`. Its smooth heat kernel
`h(t, x, y) = ∑_{k ∈ ℤ} exp(-t (2π(k + 1/2))²) exp(2π i k (y - x))` vanishes for every `t > 0` at
every antipodal pair `y - x = 1/2` (in particular at `t = 1, x = 0, y = 1/2`) via the
antisymmetric pairing `k ↦ -1 - k`.
-/

namespace MO323723Proof

open scoped Manifold ContDiff Bundle ComplexConjugate ENNReal
open MeasureTheory Filter Topology OMA.S_mo_323723

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private abbrev S1 : Type := AddCircle (1 : ℝ)

private instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

private noncomputable def toE1 : ℝ ≃L[ℝ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv

private lemma toE1_apply (r : ℝ) (i : Fin 1) : toE1 r i = r := rfl

private lemma toE1_inner (u v : E1) : inner ℝ u v = u 0 * v 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma toE1_measurePreserving : MeasurePreserving toE1 volume volume := by
  let hli : ℝ ≃ₗᵢ[ℝ] E1 :=
    { toLinearEquiv := toE1.toLinearEquiv
      norm_map' := fun r => by
        rw [EuclideanSpace.norm_eq]
        simp [toE1_apply, Real.sqrt_sq_eq_abs] }
  have hcoe : (⇑hli : ℝ → E1) = ⇑toE1 := funext fun r => by simp [hli]
  rw [← hcoe]
  exact hli.measurePreserving

/-! ### Smooth manifold and Riemannian structure on `AddCircle 1` -/

private lemma mk_injOn_Ioo (c : ℝ) :
    Set.InjOn (fun r : ℝ => (r : S1)) (Set.Ioo (c - 1 / 2) (c + 1 / 2)) := by
  intro r₁ hr₁ r₂ hr₂ h
  have h1 : r₁ ∈ Set.Ico (c - 1 / 2) (c - 1 / 2 + 1) :=
    ⟨hr₁.1.le, by linarith [hr₁.2]⟩
  have h2 : r₂ ∈ Set.Ico (c - 1 / 2) (c - 1 / 2 + 1) :=
    ⟨hr₂.1.le, by linarith [hr₂.2]⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp h

open Classical in
private noncomputable def liftAround (c : ℝ) (y : S1) : ℝ :=
  if h : ∃ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), ((c + t : ℝ) : S1) = y then
    Classical.choose h
  else 0

private lemma liftAround_spec {c t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    liftAround c ((c + t : ℝ) : S1) = t := by
  classical
  have hex : ∃ s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), ((c + s : ℝ) : S1) = ((c + t : ℝ) : S1) :=
    ⟨t, ht, rfl⟩
  have hdef : liftAround c ((c + t : ℝ) : S1) = Classical.choose hex := by
    simp only [liftAround, dif_pos hex]
  rw [hdef]
  have hs := Classical.choose_spec hex
  have hcs : c + Classical.choose hex ∈ Set.Ioo (c - 1 / 2) (c + 1 / 2) :=
    ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have hct : c + t ∈ Set.Ioo (c - 1 / 2) (c + 1 / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq := mk_injOn_Ioo c hcs hct hs.2
  linarith

private noncomputable def circleChartAt (c : ℝ) : OpenPartialHomeomorph S1 E1 where
  toFun y := toE1 (liftAround c y)
  invFun u := ((c + u 0 : ℝ) : S1)
  source := (fun r : ℝ => (r : S1)) '' Set.Ioo (c - 1 / 2) (c + 1 / 2)
  target := { u : E1 | u 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) }
  map_source' := by
    rintro _ ⟨r, hr, rfl⟩
    have ht : r - c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hrc : c + (r - c) = r := by ring
    change (toE1 (liftAround c ((r : ℝ) : S1))) 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    rw [← hrc, liftAround_spec ht, toE1_apply]
    exact ht
  map_target' := by
    intro u hu
    refine ⟨c + u 0, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  left_inv' := by
    rintro _ ⟨r, hr, rfl⟩
    have ht : r - c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hrc : c + (r - c) = r := by ring
    dsimp only
    conv_lhs => rw [← hrc]
    rw [liftAround_spec ht, toE1_apply, hrc]
  right_inv' := by
    intro u hu
    ext i
    fin_cases i
    dsimp only
    rw [liftAround_spec hu, toE1_apply]
    rfl
  open_source := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  open_target := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  continuousOn_toFun := by
    rw [continuousOn_open_iff (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)]
    intro U hU
    have hpre :
        (fun r : ℝ => (r : S1)) ''
          { r ∈ Set.Ioo (c - 1 / 2) (c + 1 / 2) | toE1 (r - c) ∈ U } =
        ((fun r : ℝ => (r : S1)) '' Set.Ioo (c - 1 / 2) (c + 1 / 2)) ∩
          (fun y => toE1 (liftAround c y)) ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨r, ⟨hr, hrU⟩, rfl⟩
        refine ⟨⟨r, hr, rfl⟩, ?_⟩
        have ht : r - c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hrc : c + (r - c) = r := by ring
        change toE1 (liftAround c ((r : ℝ) : S1)) ∈ U
        rw [← hrc, liftAround_spec ht]
        exact hrU
      · rintro ⟨⟨r, hr, rfl⟩, hyU⟩
        refine ⟨r, ⟨hr, ?_⟩, rfl⟩
        have ht : r - c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hrc : c + (r - c) = r := by ring
        change toE1 (liftAround c ((r : ℝ) : S1)) ∈ U at hyU
        rwa [← hrc, liftAround_spec ht] at hyU
    rw [← hpre]
    apply QuotientAddGroup.isOpenMap_coe
    exact isOpen_Ioo.inter (hU.preimage (toE1.continuous.comp (continuous_id.sub continuous_const)))
  continuousOn_invFun :=
    (continuous_quot_mk.comp
      (continuous_const.add (EuclideanSpace.proj (0 : Fin 1)).continuous)).continuousOn

private lemma mem_circleChartAt_self (c : ℝ) :
    ((c : ℝ) : S1) ∈ (circleChartAt c).source :=
  ⟨c, ⟨by linarith, by linarith⟩, rfl⟩

private noncomputable instance instChartedSpaceS1 : ChartedSpace E1 S1 where
  atlas := Set.range circleChartAt
  chartAt x := circleChartAt (Quotient.out x)
  mem_chart_source x := by
    have hx : ((Quotient.out x : ℝ) : S1) = x := Quotient.out_eq x
    simpa [hx] using mem_circleChartAt_self (Quotient.out x)
  chart_mem_atlas x := ⟨Quotient.out x, rfl⟩

private lemma symm_trans_circleChart_locally_add (c₁ c₂ : ℝ) (u : E1)
    (hu : u ∈ ((circleChartAt c₁).symm.trans (circleChartAt c₂)).source) :
    ∃ (δ : ℝ) (a : E1), 0 < δ ∧
      ∀ v : E1, v ∈ Metric.ball u δ →
        ((circleChartAt c₁).symm.trans (circleChartAt c₂)) v = v + a := by
  have hu1 : u 0 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := hu.1
  rcases hu.2 with ⟨r, hr, hru⟩
  have heq : ((c₁ + u 0 : ℝ) : S1) = ((r : ℝ) : S1) := hru.symm
  rw [QuotientAddGroup.eq] at heq
  rw [AddSubgroup.mem_zmultiples_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hr_eq : r = c₁ + u 0 + (k : ℝ) := by
    simp only [zsmul_eq_mul, mul_one] at hk; linarith
  have ht0 : r - c₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ :
      ∃ δ : ℝ, 0 < δ ∧
        Metric.ball (u 0) δ ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        Metric.ball (r - c₂) δ ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    rcases Metric.isOpen_iff.mp isOpen_Ioo (u 0) hu1 with ⟨δ₁, hδ₁, hsub₁⟩
    rcases Metric.isOpen_iff.mp isOpen_Ioo (r - c₂) ht0 with ⟨δ₂, hδ₂, hsub₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
    · exact (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂
  refine ⟨δ, toE1 (c₁ - c₂ + (k : ℝ)), hδpos, ?_⟩
  intro v hv
  have hv0 : |v 0 - u 0| < δ := by
    have hle : ‖v 0 - u 0‖ ≤ ‖v - u‖ := PiLp.norm_apply_le (v - u) 0
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hle)
      (by simpa [dist_eq_norm] using hv)
  have ht : v 0 + (c₁ - c₂ + (k : ℝ)) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    apply hδ2
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : v 0 + (c₁ - c₂ + (k : ℝ)) - (r - c₂) = v 0 - u 0 := by linarith
    rwa [hdiff]
  have hmk : ((c₁ + v 0 : ℝ) : S1) = ((c₂ + (v 0 + (c₁ - c₂ + (k : ℝ))) : ℝ) : S1) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    ring
  change toE1 (liftAround c₂ ((c₁ + v 0 : ℝ) : S1)) = v + toE1 (c₁ - c₂ + (k : ℝ))
  rw [hmk, liftAround_spec ht]
  ext i
  fin_cases i
  simp [toE1_apply]

private instance instIsManifoldS1 : IsManifold (𝓡 1) SmoothOrder S1 := by
  refine isManifold_of_contDiffOn (𝓡 1) SmoothOrder S1 ?_
  intro e e' he he'
  rcases he with ⟨c₁, rfl⟩
  rcases he' with ⟨c₂, rfl⟩
  intro u hu
  have hsrc : u ∈ ((circleChartAt c₁).symm.trans (circleChartAt c₂)).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  rcases symm_trans_circleChart_locally_add c₁ c₂ u hsrc with ⟨δ, a, hδ, hloc⟩
  have hcd : ContDiffAt ℝ SmoothOrder (fun v : E1 => v + a) u :=
    contDiffAt_id.add contDiffAt_const
  have hev : ((𝓡 1) ∘ ((circleChartAt c₁).symm.trans (circleChartAt c₂)) ∘ (𝓡 1).symm) =ᶠ[𝓝 u]
      (fun v : E1 => v + a) := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
    exact hloc v hv
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma fderiv_chart_transition (c₁ c₂ : ℝ) (u : E1)
    (hu : u ∈ ((circleChartAt c₁).symm.trans (circleChartAt c₂)).source) :
    fderiv ℝ ((circleChartAt c₁).symm.trans (circleChartAt c₂)) u =
      ContinuousLinearMap.id ℝ E1 := by
  rcases symm_trans_circleChart_locally_add c₁ c₂ u hu with ⟨δ, a, hδ, hloc⟩
  have hfd : HasFDerivAt (fun v : E1 => v + a) (ContinuousLinearMap.id ℝ E1) u :=
    (hasFDerivAt_id u).add_const a
  have hev : (fun v : E1 => v + a) =ᶠ[𝓝 u]
      (fun v : E1 => ((circleChartAt c₁).symm.trans (circleChartAt c₂)) v) := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
    exact (hloc v hv).symm
  exact (hfd.congr_of_eventuallyEq hev.symm).fderiv

private lemma tangentCoordChange_S1 (x y z : S1)
    (hz : z ∈ (chartAt E1 x).source ∩ (chartAt E1 y).source) :
    tangentCoordChange (𝓡 1) x y z = ContinuousLinearMap.id ℝ E1 := by
  have hu : chartAt E1 x z ∈ ((chartAt E1 x).symm.trans (chartAt E1 y)).source := by
    refine ⟨(chartAt E1 x).map_source hz.1, ?_⟩
    change (chartAt E1 x).symm (chartAt E1 x z) ∈ (chartAt E1 y).source
    rw [(chartAt E1 x).left_inv hz.1]
    exact hz.2
  change fderivWithin ℝ _ _ _ = ContinuousLinearMap.id ℝ E1
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  exact fderiv_chart_transition (Quotient.out x) (Quotient.out y) (chartAt E1 x z) hu

private noncomputable def stdInnerAt (x : S1) :
    TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x →L[ℝ] ℝ :=
  (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ)

private noncomputable def circleMetric : SmoothRiemannianMetric 1 S1 where
  inner := stdInnerAt
  symm _ v w := real_inner_comm (F := E1) w v
  pos _ v hv := (real_inner_self_pos (F := E1) (x := v)).mpr hv
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ { v : E1 | @inner ℝ E1 _ v v < 1 }
    have hball : { v : E1 | @inner ℝ E1 _ v v < 1 } = Metric.ball (0 : E1) 1 := by
      ext v
      change @inner ℝ E1 _ v v < 1 ↔ dist v 0 < 1
      rw [real_inner_self_eq_norm_sq, dist_zero_right]
      exact ⟨fun h => by nlinarith [norm_nonneg v], fun h => by nlinarith [norm_nonneg v]⟩
    rw [hball]
    exact NormedSpace.isVonNBounded_ball ℝ E1 1
  contMDiff := by
    intro x₀
    let Fib : S1 → Type := fun y => TangentSpace (𝓡 1) y →L[ℝ] TangentSpace (𝓡 1) y →L[ℝ] ℝ
    rw [Bundle.contMDiffAt_section (F := E1 →L[ℝ] E1 →L[ℝ] ℝ) (E := Fib) x₀]
    have hcongr :
        (fun x : S1 => (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ)) =ᶠ[𝓝 x₀]
          fun x : S1 => (trivializationAt (E1 →L[ℝ] E1 →L[ℝ] ℝ) Fib x₀
            ⟨x, stdInnerAt x⟩).2 := by
      filter_upwards [(chartAt E1 x₀).open_source.mem_nhds (mem_chart_source E1 x₀)] with x hx
      have htc : tangentCoordChange (𝓡 1) x₀ x x = ContinuousLinearMap.id ℝ E1 :=
        tangentCoordChange_S1 x₀ x x ⟨hx, mem_chart_source E1 x⟩
      have hsym : ∀ v : E1,
          (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symmL ℝ x v = v := by
        intro v
        have hmem : x ∈ (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).baseSet := hx
        have h1 := (tangentBundleCore (𝓡 1) S1).trivializationAt_symmL hmem
        have h2 : (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symmL ℝ x v =
            tangentCoordChange (𝓡 1) x₀ x x v := congrFun (congrArg DFunLike.coe h1) v
        rw [h2, htc]; rfl
      ext v w
      have hbx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source := hx
      dsimp only [Fib]
      have hbx2 : x ∈ (trivializationAt (E1 →L[ℝ] ℝ)
          (fun y : S1 => TangentSpace (𝓡 1) y →L[ℝ] ℝ) x₀).baseSet := by
        change x ∈ (chartAt E1 x₀).source ∩ Set.univ
        exact ⟨hx, trivial⟩
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
        Function.comp_apply]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        (trivializationAt (E1 →L[ℝ] ℝ)
          (fun y : S1 => TangentSpace (𝓡 1) y →L[ℝ] ℝ) x₀).coe_linearMapAt_of_mem hbx2]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
        Function.comp_apply, hsym]
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        (trivializationAt ℝ (fun _ : S1 => ℝ) x₀).coe_linearMapAt_of_mem (Set.mem_univ x)]
      rfl
    exact contMDiffAt_const.congr_of_eventuallyEq hcongr.symm

/-! ### Riemannian volume measure on `AddCircle 1` -/

private lemma mfderiv_chart_symm (x : S1) (u : E1)
    (hu : u ∈ (chartAt E1 x).target) :
    mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u = ContinuousLinearMap.id ℝ E1 := by
  have hy : (chartAt E1 x).symm u ∈ (chartAt E1 x).source := (chartAt E1 x).map_target hu
  let y := (chartAt E1 x).symm u
  have hmd : MDifferentiableAt (𝓡 1) (𝓡 1) (chartAt E1 x).symm u :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas E1 x) hu
  have hmfd_eq : (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u : E1 →L[ℝ] E1) =
      fderiv ℝ (writtenInExtChartAt (𝓡 1) (𝓡 1) u (chartAt E1 x).symm) u := by
    simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rfl
  change (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u : E1 →L[ℝ] E1) = _
  rw [hmfd_eq]
  have hsrc : u ∈ ((chartAt E1 x).symm.trans (chartAt E1 y)).source :=
    ⟨hu, mem_chart_source E1 y⟩
  have hfun : writtenInExtChartAt (𝓡 1) (𝓡 1) u (chartAt E1 x).symm =ᶠ[𝓝 u]
      (fun v : E1 => ((chartAt E1 x).symm.trans (chartAt E1 y)) v) := by
    filter_upwards [((chartAt E1 x).symm.trans (chartAt E1 y)).open_source.mem_nhds hsrc]
      with v _
    rfl
  exact (Filter.EventuallyEq.fderiv_eq hfun).trans
    (fderiv_chart_transition (Quotient.out x) (Quotient.out y) u hsrc)

private lemma circle_volume_eq_haar :
    (volume : Measure S1) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private lemma circle_isRiemannianVolume :
    IsRiemannianVolume 1 S1 circleMetric (AddCircle.haarAddCircle : Measure S1) := by
  intro x s hs hsub
  rw [← circle_volume_eq_haar]
  let c := Quotient.out x
  have hchart : chartAt E1 x = circleChartAt c := rfl
  have himg_sub : (chartAt E1 x) '' s ⊆ (chartAt E1 x).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact (chartAt E1 x).map_source (hsub hy)
  have hms_img : MeasurableSet ((chartAt E1 x) '' s) := by
    have heq : (chartAt E1 x) '' s =
        (chartAt E1 x).target ∩ (chartAt E1 x).symm ⁻¹' s := by
      ext u
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(chartAt E1 x).map_source (hsub hy), ?_⟩
        change (chartAt E1 x).symm (chartAt E1 x y) ∈ s
        rw [(chartAt E1 x).left_inv (hsub hy)]
        exact hy
      · rintro ⟨hu, hus⟩
        exact ⟨(chartAt E1 x).symm u, hus, (chartAt E1 x).right_inv hu⟩
    rw [heq]
    have hcont_r : Continuous (fun u : (chartAt E1 x).target => (chartAt E1 x).symm u.1) :=
      (chartAt E1 x).continuousOn_invFun.domRestrict
    have hms_sub : MeasurableSet
        ((fun u : (chartAt E1 x).target => (chartAt E1 x).symm u.1) ⁻¹' s) :=
      hcont_r.measurable hs
    have himg_eq : (Subtype.val ''
        ((fun u : (chartAt E1 x).target => (chartAt E1 x).symm u.1) ⁻¹' s)) =
        (chartAt E1 x).target ∩ (chartAt E1 x).symm ⁻¹' s := by
      ext u
      constructor
      · rintro ⟨⟨v, hv⟩, hvs, rfl⟩; exact ⟨hv, hvs⟩
      · rintro ⟨hu, hus⟩; exact ⟨⟨u, hu⟩, hus, rfl⟩
    rw [← himg_eq]
    have hme := MeasurableEmbedding.subtype_coe (chartAt E1 x).open_target.measurableSet
    exact hme.measurableSet_image.mpr
      hms_sub
  have hdet_one : ∀ u ∈ (chartAt E1 x) '' s,
      ENNReal.ofReal (Real.sqrt (metricDetAt 1 S1 circleMetric x u)) = 1 := by
    intro u hu
    have hut : u ∈ (chartAt E1 x).target := himg_sub hu
    have hmfd := mfderiv_chart_symm x u hut
    have hd : metricDetAt 1 S1 circleMetric x u = 1 := by
      refine (Matrix.det_unique _).trans ?_
      have hv : (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : E1) =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        rw [hmfd]; rfl
      change @inner ℝ E1 _
        (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u (EuclideanSpace.single 0 1) : E1)
        (mfderiv (𝓡 1) (𝓡 1) (chartAt E1 x).symm u (EuclideanSpace.single 0 1) : E1) = 1
      rw [hv, toE1_inner]
      simp
    simp [hd]
  rw [setLIntegral_congr_fun hms_img hdet_one, setLIntegral_one]
  let J : Set ℝ := toE1 ⁻¹' ((chartAt E1 x) '' s)
  have hvolJ : volume ((chartAt E1 x) '' s) = volume J :=
    (toE1_measurePreserving.measure_preimage hms_img.nullMeasurableSet).symm
  rw [hvolJ]
  have hJsub : J ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ht
    have hmem : toE1 t ∈ (chartAt E1 x).target := himg_sub ht
    simpa [hchart, circleChartAt, toE1_apply] using hmem
  have hshift_sub : (fun t : ℝ => c + t) '' J ⊆ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1) := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := hJsub ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hpre_eq : ((fun r : ℝ => (r : S1)) ⁻¹' s) ∩ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1) =
      (fun t : ℝ => c + t) '' J := by
    ext r
    constructor
    · rintro ⟨hrs, hrIoc⟩
      have hy_src : ((r : ℝ) : S1) ∈ (chartAt E1 x).source := hsub hrs
      rcases hy_src with ⟨r', hr', hrr'⟩
      have hr'Ioc : r' ∈ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1) :=
        ⟨hr'.1, by linarith [hr'.2]⟩
      have hreq : r' = r := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hr'Ioc hrIoc).mp hrr'
      rw [hreq] at hr'
      refine ⟨r - c, ?_, by ring⟩
      change toE1 (r - c) ∈ (chartAt E1 x) '' s
      refine ⟨(r : S1), hrs, ?_⟩
      have hc_eq : Quotient.out x = c := rfl
      rw [hc_eq] at hr'
      have ht : r - c ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
      have hrc : c + (r - c) = r := by ring
      change toE1 (liftAround c ((r : ℝ) : S1)) = toE1 (r - c)
      have hl : liftAround c ((r : ℝ) : S1) = r - c := by
        conv_lhs => rw [← hrc]
        exact liftAround_spec ht
      rw [hl]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, hshift_sub ⟨t, ht, rfl⟩⟩
      rcases ht with ⟨y, hy, hty⟩
      have hy_src : y ∈ (chartAt E1 x).source := hsub hy
      have h1 : (chartAt E1 x).symm (toE1 t) = ((c + t : ℝ) : S1) := rfl
      change ((c + t : ℝ) : S1) ∈ s
      rw [← h1, ← hty, (chartAt E1 x).left_inv hy_src]
      exact hy
  rw [@AddCircle.add_projection_respects_measure (1 : ℝ) instFactOnePos (c - 1 / 2) s hs]
  change volume (((fun r : ℝ => (r : S1)) ⁻¹' s) ∩ Set.Ioc (c - 1 / 2) (c - 1 / 2 + 1)) =
    volume J
  rw [hpre_eq, Set.image_add_left, measure_preimage_add]

/-! ### Smooth maps on `AddCircle 1`, imaginary `1`-form `A`, and connection Laplacian `L` -/

private lemma contMDiff_mk : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) SmoothOrder (fun r : ℝ => (r : S1)) := by
  intro r₀
  let x₀ : S1 := (r₀ : S1)
  let c : ℝ := Quotient.out x₀
  have hrc : ((c : ℝ) : S1) = ((r₀ : ℝ) : S1) := Quotient.out_eq x₀
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hrc
  rcases hrc with ⟨k, hk⟩
  have hdiff : r₀ - c = (k : ℝ) := by
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  have hmem : (fun r : ℝ => (r : S1)) r₀ ∈ (chartAt E1 x₀).source :=
    mem_chart_source E1 x₀
  rw [contMDiffAt_iff_target]
  refine ⟨continuous_quot_mk.continuousAt, ?_⟩
  have hcongr : (extChartAt (𝓡 1) x₀ ∘ fun r : ℝ => (r : S1)) =ᶠ[𝓝 r₀]
      fun r : ℝ => toE1 (r - r₀) := by
    filter_upwards [Metric.ball_mem_nhds r₀ (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have ht : r - r₀ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [abs_lt.mp hr], by linarith [abs_lt.mp hr]⟩
    have hmk : ((r : ℝ) : S1) = ((c + (r - r₀) : ℝ) : S1) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      linarith
    change toE1 (liftAround c ((r : ℝ) : S1)) = toE1 (r - r₀)
    rw [hmk, liftAround_spec ht]
  have hcd : ContDiffAt ℝ SmoothOrder (fun r : ℝ => toE1 (r - r₀)) r₀ :=
    toE1.contDiff.contDiffAt.comp r₀ (contDiffAt_id.sub contDiffAt_const)
  exact hcd.contMDiffAt.congr_of_eventuallyEq hcongr

private lemma contMDiff_of_periodic {F : ℝ → ℂ} (hper : Function.Periodic F 1)
    (hcd : ContDiff ℝ SmoothOrder F) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) SmoothOrder (hper.lift) := by
  intro x₀
  let c : ℝ := Quotient.out x₀
  rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source E1 x₀)]
  have hfun : (hper.lift ∘ (extChartAt (𝓡 1) x₀).symm) =
      fun u : E1 => F (c + u 0) := by
    ext u
    rfl
  rw [hfun]
  have harg : ContDiff ℝ SmoothOrder (fun u : E1 => c + u 0) :=
    contDiff_const.add (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff
  exact (hcd.comp harg).contDiffAt.contDiffWithinAt.contMDiffWithinAt

private lemma contDiff_comp_mk {f : S1 → ℂ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) SmoothOrder f) :
    ContDiff ℝ SmoothOrder (fun r : ℝ => f (r : S1)) :=
  contMDiff_iff_contDiff.mp (hf.comp contMDiff_mk)

private lemma mfderiv_comp_single {f : S1 → ℂ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) SmoothOrder f) (r : ℝ) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f (r : S1) (EuclideanSpace.single 0 1) =
      deriv (fun s : ℝ => f (s : S1)) r := by
  let x : S1 := (r : S1)
  let c : ℝ := Quotient.out x
  have hcx : ((c : ℝ) : S1) = ((r : ℝ) : S1) := Quotient.out_eq x
  have hper : Function.Periodic (fun s : ℝ => f (s : S1)) 1 := by
    intro s
    exact congrArg f (AddCircle.coe_add_period (1 : ℝ) s)
  have hperiod_eq : ∀ t : ℝ, f ((c + t : ℝ) : S1) = f ((r + t : ℝ) : S1) := by
    intro t
    have hct : ((c + t : ℝ) : S1) = ((c : ℝ) : S1) + (t : S1) := rfl
    have hrt : ((r + t : ℝ) : S1) = ((r : ℝ) : S1) + (t : S1) := rfl
    rw [hct, hrt, hcx]
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) f x :=
    hf.contMDiffAt.mdifferentiableAt (by simp [SmoothOrder])
  have hchart_x : chartAt E1 x x = 0 := by
    change toE1 (liftAround c x) = 0
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have hc0 : ((c + 0 : ℝ) : S1) = x := by rw [add_zero]; exact Quotient.out_eq x
    rw [← hc0, liftAround_spec h0]
    exact map_zero toE1
  have hmfd_eq : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f x : E1 →L[ℝ] ℂ) =
      fderiv ℝ (writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℂ) x f) (chartAt E1 x x) := by
    simp only [mfderiv, hmd, ↓reduceIte, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ, extChartAt, OpenPartialHomeomorph.extend_coe, Function.id_comp]
    rfl
  change (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f x : E1 →L[ℝ] ℂ) (EuclideanSpace.single 0 1) = _
  rw [hmfd_eq]
  have hwritten : writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℂ) x f =
      fun u : E1 => f ((r + u 0 : ℝ) : S1) := by
    ext u
    exact hperiod_eq (u 0)
  rw [hwritten, hchart_x]
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => f (s : S1)) r :=
    ((contDiff_comp_mk hf).differentiable (by simp [SmoothOrder])).differentiableAt
  have hhd : HasDerivAt (fun s : ℝ => f (s : S1)) (deriv (fun s : ℝ => f (s : S1)) r) r :=
    hdiff.hasDerivAt
  let pr0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hproj : HasFDerivAt (fun u : E1 => r + u 0) pr0 (0 : E1) := by
    simpa [pr0] using (pr0.hasFDerivAt (x := (0 : E1))).const_add r
  have hr0 : r + (0 : E1) 0 = r := by simp
  have hfd0 := hr0.symm ▸ hhd.hasFDerivAt
  have hcomp := hfd0.comp (0 : E1) hproj
  change fderiv ℝ ((fun s : ℝ => f (s : S1)) ∘ fun u : E1 => r + u 0) 0
    (EuclideanSpace.single 0 1) = _
  rw [hcomp.fderiv]
  simp [pr0]

private noncomputable def aharonovFormCLM : E1 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight ((Real.pi : ℂ) * Complex.I)

private noncomputable def circleForm : ∀ x : S1, TangentSpace (𝓡 1) x →L[ℝ] ℂ :=
  fun _ => aharonovFormCLM

private lemma circle_isImaginaryOneForm : IsImaginaryOneForm 1 S1 circleForm := by
  refine ⟨?_, ?_⟩
  · intro X hX x₀
    have hXx₀ := (Bundle.contMDiffAt_section (F := E1) (E := TangentSpace (𝓡 1)) x₀).mp (hX x₀)
    have htriv : (fun x : S1 => (X x : E1)) =ᶠ[𝓝 x₀] fun x : S1 =>
        (trivializationAt E1 (TangentSpace (𝓡 1)) x₀ ⟨x, X x⟩).2 := by
      filter_upwards [(chartAt E1 x₀).open_source.mem_nhds (mem_chart_source E1 x₀)] with x hx
      have htc : tangentCoordChange (𝓡 1) x x₀ x = ContinuousLinearMap.id ℝ E1 :=
        tangentCoordChange_S1 x x₀ x ⟨mem_chart_source E1 x, hx⟩
      change (X x : E1) = tangentCoordChange (𝓡 1) x x₀ x (X x)
      rw [htc]; rfl
    have hXsmooth : ContMDiffAt (𝓡 1) 𝓘(ℝ, E1) SmoothOrder (fun x : S1 => (X x : E1)) x₀ :=
      hXx₀.congr_of_eventuallyEq htriv
    exact aharonovFormCLM.contDiff.contDiffAt.contMDiffAt.comp x₀ hXsmooth
  · intro x v
    let w : E1 := v
    change ((w 0 : ℝ) • ((Real.pi : ℂ) * Complex.I)).re = 0
    simp

private lemma periodic_deriv {F : ℝ → ℂ} (hper : Function.Periodic F 1) :
    Function.Periodic (deriv F) 1 := by
  intro r
  have hfun : (fun s : ℝ => F (s + 1)) = F := funext hper
  calc deriv F (r + 1) = deriv (fun s : ℝ => F (s + 1)) r := (deriv_comp_add_const F 1 r).symm
    _ = deriv F r := by rw [hfun]

private noncomputable def circleLaplacian (f : S1 → ℂ) (x : S1) : ℂ :=
  let F : ℝ → ℂ := fun r => f (r : S1)
  let r : ℝ := Quotient.out x
  (-deriv (deriv F) r) - (2 * (Real.pi : ℂ) * Complex.I) * deriv F r +
    ((Real.pi : ℂ) ^ 2) * F r

private lemma circleLaplacian_coe (f : S1 → ℂ) (r : ℝ) :
    circleLaplacian f (r : S1) =
      -deriv (deriv (fun s : ℝ => f (s : S1))) r -
        (2 * (Real.pi : ℂ) * Complex.I) * deriv (fun s : ℝ => f (s : S1)) r +
        ((Real.pi : ℂ) ^ 2) * f (r : S1) := by
  have hper : Function.Periodic (fun s : ℝ => f (s : S1)) 1 :=
    fun s => congrArg f (AddCircle.coe_add_period (1 : ℝ) s)
  have hper1 : Function.Periodic (deriv (fun s : ℝ => f (s : S1))) 1 := periodic_deriv hper
  have hper2 : Function.Periodic (deriv (deriv (fun s : ℝ => f (s : S1)))) 1 :=
    periodic_deriv hper1
  let G : ℝ → ℂ := fun s =>
    -deriv (deriv (fun t : ℝ => f (t : S1))) s -
      (2 * (Real.pi : ℂ) * Complex.I) * deriv (fun t : ℝ => f (t : S1)) s +
      ((Real.pi : ℂ) ^ 2) * f (s : S1)
  have hperG : Function.Periodic G 1 := fun s => by
    simp only [G, hper s, hper1 s, hper2 s]
  have heq : ((Quotient.out ((r : ℝ) : S1) : ℝ) : S1) = ((r : ℝ) : S1) :=
    Quotient.out_eq ((r : ℝ) : S1)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hrel : Quotient.out ((r : ℝ) : S1) = r - (k : ℝ) * 1 := by
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  change G (Quotient.out ((r : ℝ) : S1)) = G r
  have hrel' : Quotient.out ((r : ℝ) : S1) = r - k • (1 : ℝ) := by
    simp only [zsmul_eq_mul, mul_one]; linarith
  rw [hrel']
  exact hperG.sub_zsmul_eq k

private lemma circle_isConnectionLaplacian :
    IsConnectionLaplacian 1 S1 circleMetric AddCircle.haarAddCircle
      circleForm circleLaplacian := by
  have hne_top : (SmoothOrder : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  refine ⟨?_, ?_⟩
  · intro f hf
    let F : ℝ → ℂ := fun s => f (s : S1)
    have hF : ContDiff ℝ SmoothOrder F := contDiff_comp_mk hf.1
    have hFtop : ContDiff ℝ (⊤ : ℕ∞) F := hF
    have hF' : ContDiff ℝ SmoothOrder (deriv F) :=
      contDiff_infty.mpr fun m => (contDiff_infty.mp hFtop (m + 1)).deriv'
    have hF'top : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := hF'
    have hF'' : ContDiff ℝ SmoothOrder (deriv (deriv F)) :=
      contDiff_infty.mpr fun m => (contDiff_infty.mp hF'top (m + 1)).deriv'
    let G : ℝ → ℂ := fun s =>
      -deriv (deriv F) s - (2 * (Real.pi : ℂ) * Complex.I) * deriv F s +
        ((Real.pi : ℂ) ^ 2) * F s
    have hG : ContDiff ℝ SmoothOrder G :=
      (hF''.neg.sub (contDiff_const.mul hF')).add (contDiff_const.mul hF)
    have hper : Function.Periodic F 1 :=
      fun s => congrArg f (AddCircle.coe_add_period (1 : ℝ) s)
    have hperG : Function.Periodic G 1 := fun s => by
      simp only [G, hper s, periodic_deriv hper s, periodic_deriv (periodic_deriv hper) s]
    have hlift : hperG.lift = circleLaplacian f := by
      ext x
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact (circleLaplacian_coe f r).symm
    refine ⟨hlift ▸ contMDiff_of_periodic hperG hG, HasCompactSupport.of_compactSpace _⟩
  · intro f₁ f₂ hf₁ hf₂ e he
    have hframe : ∀ (x : S1) (α β : TangentSpace (𝓡 1) x →L[ℝ] ℂ),
        star (α (e x 0)) * β (e x 0) =
          star (α (EuclideanSpace.single 0 1)) * β (EuclideanSpace.single 0 1) := by
      intro x α β
      let v : E1 := e x 0
      have hnorm : v 0 * v 0 = 1 := by
        have h00 := he x 0 0
        change @inner ℝ E1 _ v v = if (0 : Fin 1) = 0 then 1 else 0 at h00
        rw [if_pos rfl, toE1_inner] at h00
        exact h00
      let α' : E1 →L[ℝ] ℂ := α
      let β' : E1 →L[ℝ] ℂ := β
      have hex : v = (v 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp
      change star (α' v) * β' v =
        star (α' (EuclideanSpace.single 0 1)) * β' (EuclideanSpace.single 0 1)
      rw [hex, α'.map_smul, β'.map_smul, Complex.real_smul, Complex.real_smul, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      have hsq : (v 0 : ℂ) * (v 0 : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hnorm, Complex.ofReal_one]
      linear_combination
        ((starRingEnd ℂ) (α' (EuclideanSpace.single 0 1)) *
          β' (EuclideanSpace.single 0 1)) * hsq
    let F₁ : ℝ → ℂ := fun r => f₁ (r : S1)
    let F₂ : ℝ → ℂ := fun r => f₂ (r : S1)
    have hF₁ : ContDiff ℝ (⊤ : ℕ∞) F₁ := contDiff_comp_mk hf₁.1
    have hF₂ : ContDiff ℝ (⊤ : ℕ∞) F₂ := contDiff_comp_mk hf₂.1
    have hF₁' : ContDiff ℝ (⊤ : ℕ∞) (deriv F₁) :=
      contDiff_infty.mpr fun m => (contDiff_infty.mp hF₁ (m + 1)).deriv'
    have hF₁'' : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv F₁)) :=
      contDiff_infty.mpr fun m => (contDiff_infty.mp hF₁' (m + 1)).deriv'
    have hF₂' : ContDiff ℝ (⊤ : ℕ∞) (deriv F₂) :=
      contDiff_infty.mpr fun m => (contDiff_infty.mp hF₂ (m + 1)).deriv'
    have hper₁ : Function.Periodic F₁ 1 := fun r => congrArg f₁ (AddCircle.coe_add_period (1 : ℝ) r)
    have hper₂ : Function.Periodic F₂ 1 := fun r => congrArg f₂ (AddCircle.coe_add_period (1 : ℝ) r)
    have hint_eq : ∀ H : S1 → ℂ,
        ∫ x : S1, H x ∂AddCircle.haarAddCircle = ∫ r in (0 : ℝ)..1, H (r : S1) := by
      intro H
      rw [← circle_volume_eq_haar, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 H]
      simp
    rw [hint_eq, hint_eq]
    have hrhs : ∀ r : ℝ,
        (∑ i : Fin 1, star (covDeriv 1 S1 circleForm f₁ (r : S1) (e (r : S1) i)) *
          covDeriv 1 S1 circleForm f₂ (r : S1) (e (r : S1) i)) =
        star (deriv F₁ r + ((Real.pi : ℂ) * Complex.I) * F₁ r) *
          (deriv F₂ r + ((Real.pi : ℂ) * Complex.I) * F₂ r) := by
      intro r
      rw [Fin.sum_univ_one, hframe]
      have hc1 : covDeriv 1 S1 circleForm f₁ (r : S1) (EuclideanSpace.single 0 1) =
          deriv F₁ r + ((Real.pi : ℂ) * Complex.I) * F₁ r := by
        have hm1 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f₁ (r : S1) (EuclideanSpace.single 0 1) : ℂ) =
            deriv F₁ r := mfderiv_comp_single hf₁.1 r
        change (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f₁ (r : S1) (EuclideanSpace.single 0 1)) +
          f₁ (r : S1) * aharonovFormCLM (EuclideanSpace.single 0 1) = _
        rw [hm1]
        simp [aharonovFormCLM, F₁, mul_comm]
      have hc2 : covDeriv 1 S1 circleForm f₂ (r : S1) (EuclideanSpace.single 0 1) =
          deriv F₂ r + ((Real.pi : ℂ) * Complex.I) * F₂ r := by
        have hm2 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f₂ (r : S1) (EuclideanSpace.single 0 1) : ℂ) =
            deriv F₂ r := mfderiv_comp_single hf₂.1 r
        change (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) f₂ (r : S1) (EuclideanSpace.single 0 1)) +
          f₂ (r : S1) * aharonovFormCLM (EuclideanSpace.single 0 1) = _
        rw [hm2]
        simp [aharonovFormCLM, F₂, mul_comm]
      rw [hc1, hc2]
    have hlhs : ∀ r : ℝ,
        star (circleLaplacian f₁ (r : S1)) * f₂ (r : S1) =
          star (deriv F₁ r + ((Real.pi : ℂ) * Complex.I) * F₁ r) *
            (deriv F₂ r + ((Real.pi : ℂ) * Complex.I) * F₂ r) -
          deriv (fun s : ℝ => star (deriv F₁ s) * F₂ s -
            ((Real.pi : ℂ) * Complex.I) * (star (F₁ s) * F₂ s)) r := by
      intro r
      have hd₁ : HasDerivAt F₁ (deriv F₁ r) r :=
        (hF₁.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hd₁' : HasDerivAt (deriv F₁) (deriv (deriv F₁) r) r :=
        (hF₁'.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hd₂ : HasDerivAt F₂ (deriv F₂ r) r :=
        (hF₂.differentiable (by norm_num)).differentiableAt.hasDerivAt
      have hconj₁ : HasDerivAt (fun s => star (F₁ s)) (star (deriv F₁ r)) r :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd₁
      have hconj₁' : HasDerivAt (fun s => star (deriv F₁ s)) (star (deriv (deriv F₁) r)) r :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hd₁'
      have htot : HasDerivAt
          (fun s : ℝ => star (deriv F₁ s) * F₂ s -
            ((Real.pi : ℂ) * Complex.I) * (star (F₁ s) * F₂ s))
          ((star (deriv (deriv F₁) r) * F₂ r + star (deriv F₁ r) * deriv F₂ r) -
            ((Real.pi : ℂ) * Complex.I) *
              (star (deriv F₁ r) * F₂ r + star (F₁ r) * deriv F₂ r)) r :=
        (hconj₁'.mul hd₂).sub ((hconj₁.mul hd₂).const_mul _)
      have hdt : deriv (fun s : ℝ => star (deriv F₁ s) * F₂ s -
          ((Real.pi : ℂ) * Complex.I) * (star (F₁ s) * F₂ s)) r =
          (star (deriv (deriv F₁) r) * F₂ r + star (deriv F₁ r) * deriv F₂ r) -
            ((Real.pi : ℂ) * Complex.I) *
              (star (deriv F₁ r) * F₂ r + star (F₁ r) * deriv F₂ r) := htot.deriv
      rw [hdt, circleLaplacian_coe]
      change star (-deriv (deriv F₁) r - 2 * ↑Real.pi * Complex.I * deriv F₁ r +
          ↑Real.pi ^ 2 * F₁ r) * F₂ r = _
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      linear_combination ((Real.pi : ℂ) ^ 2 * (starRingEnd ℂ) (F₁ r) * F₂ r) * Complex.I_sq
    simp_rw [hlhs, hrhs]
    let B : ℝ → ℂ := fun s =>
      star (deriv F₁ s) * F₂ s - ((Real.pi : ℂ) * Complex.I) * (star (F₁ s) * F₂ s)
    have hcontA : Continuous (fun r : ℝ =>
        star (deriv F₁ r + ((Real.pi : ℂ) * Complex.I) * F₁ r) *
          (deriv F₂ r + ((Real.pi : ℂ) * Complex.I) * F₂ r)) :=
      ((continuous_star.comp (hF₁'.continuous.add (continuous_const.mul hF₁.continuous))).mul
        (hF₂'.continuous.add (continuous_const.mul hF₂.continuous)))
    have hcontB' : Continuous (deriv B) := by
      have hBcd : ContDiff ℝ (⊤ : ℕ∞) B :=
        ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF₁').mul hF₂).sub
          (contDiff_const.mul
            ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF₁).mul hF₂))
      exact (contDiff_infty.mp hBcd 1).continuous_deriv le_rfl
    have hdiffB : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt B (deriv B r) r := by
      have hBcd : ContDiff ℝ (⊤ : ℕ∞) B :=
        ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF₁').mul hF₂).sub
          (contDiff_const.mul
            ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF₁).mul hF₂))
      exact fun r _ => (hBcd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    rw [intervalIntegral.integral_sub (hcontA.intervalIntegrable 0 1)
      (hcontB'.intervalIntegrable 0 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdiffB (hcontB'.intervalIntegrable 0 1)]
    have hBper : B 1 = B 0 := by
      have hp1 := hper₁ 0
      have hp2 := hper₂ 0
      have hp1' := periodic_deriv hper₁ 0
      simp only [zero_add] at hp1 hp2 hp1'
      simp only [B, hp1, hp2, hp1']
    rw [hBper, sub_self, sub_zero]

/-! ### Spectral decomposition, Friedrichs extension, and heat semigroup on `L²(AddCircle 1)` -/

private abbrev H : Type := L2Space S1 AddCircle.haarAddCircle

private noncomputable def eBasis : HilbertBasis ℤ ℂ H :=
  @fourierBasis 1 instFactOnePos

private noncomputable def coeff (u : H) (k : ℤ) : ℂ :=
  inner ℂ (eBasis k) u

private noncomputable def eig (k : ℤ) : ℝ :=
  (2 * Real.pi * ((k : ℝ) + 1 / 2)) ^ 2

private lemma eig_nonneg (k : ℤ) : 0 ≤ eig k := sq_nonneg _

private lemma hasSum_inner (u v : H) :
    HasSum (fun k : ℤ => star (coeff u k) * coeff v k) (inner ℂ u v) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (eBasis.repr u) (eBasis.repr v)
  rw [eBasis.repr.inner_map_map] at h
  simpa [coeff, eBasis.repr_apply_apply, RCLike.inner_apply, mul_comm] using h

private lemma hasSum_norm_sq (u : H) :
    HasSum (fun k : ℤ => ‖coeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner u u)
  have hterm : (⇑Complex.reCLM ∘ fun k : ℤ => star (coeff u k) * coeff u k) =
      fun k : ℤ => ‖coeff u k‖ ^ 2 := by
    ext k
    change (star (coeff u k) * coeff u k).re = ‖coeff u k‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hrhs : Complex.reCLM (inner ℂ u u) = ‖u‖ ^ 2 := by
    change (inner ℂ u u).re = ‖u‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hrhs] at h
  exact h.congr_fun fun k => (congrFun hterm k).symm

private lemma summable_coeff_sq (u : H) : Summable (fun k : ℤ => ‖coeff u k‖ ^ 2) :=
  (hasSum_norm_sq u).summable

private lemma coeff_add (u v : H) (k : ℤ) : coeff (u + v) k = coeff u k + coeff v k :=
  inner_add_right _ _ _

private lemma coeff_sub (u v : H) (k : ℤ) : coeff (u - v) k = coeff u k - coeff v k :=
  inner_sub_right _ _ _

private lemma coeff_smul (c : ℂ) (u : H) (k : ℤ) : coeff (c • u) k = c * coeff u k :=
  inner_smul_right _ _ _

private lemma coeff_zero (k : ℤ) : coeff 0 k = 0 := inner_zero_right _

private lemma of_coeff_summable {a : ℤ → ℂ} (ha : Summable (fun k : ℤ => ‖a k‖ ^ 2)) :
    ∃ u : H, ∀ k : ℤ, coeff u k = a k := by
  have hmem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [ENNReal.toReal_ofNat] using ha
  refine ⟨eBasis.repr.symm ⟨a, hmem⟩, fun k => ?_⟩
  simp [coeff, ← eBasis.repr_apply_apply]

private lemma summable_weighted_mul {w : ℤ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {u v : H} (hu : Summable (fun k => w k * ‖coeff u k‖ ^ 2))
    (hv : Summable (fun k => w k * ‖coeff v k‖ ^ 2)) :
    Summable (fun k : ℤ => (w k : ℂ) * (star (coeff u k) * coeff v k)) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hu.add hv)
  intro k
  rw [norm_mul, norm_mul, norm_star, Complex.norm_of_nonneg (hw k)]
  have hsq : 0 ≤ (‖coeff u k‖ - ‖coeff v k‖) ^ 2 := sq_nonneg _
  have hab : ‖coeff u k‖ * ‖coeff v k‖ ≤ ‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2 := by
    nlinarith [norm_nonneg (coeff u k), norm_nonneg (coeff v k)]
  calc w k * (‖coeff u k‖ * ‖coeff v k‖)
      ≤ w k * (‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2) := mul_le_mul_of_nonneg_left hab (hw k)
    _ = w k * ‖coeff u k‖ ^ 2 + w k * ‖coeff v k‖ ^ 2 := mul_add _ _ _

private noncomputable def circleFormDom : Submodule ℂ H where
  carrier := { u : H | Summable (fun k : ℤ => eig k * ‖coeff u k‖ ^ 2) }
  zero_mem' := by simp [coeff_zero]
  add_mem' := by
    intro u v hu hv
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _))
      ?_ ((hu.add hv).mul_left 2)
    intro k
    have htri : ‖coeff (u + v) k‖ ≤ ‖coeff u k‖ + ‖coeff v k‖ := by
      rw [coeff_add]; exact norm_add_le _ _
    have hsq : ‖coeff (u + v) k‖ ^ 2 ≤ 2 * (‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2) := by
      nlinarith [norm_nonneg (coeff (u + v) k), sq_nonneg (‖coeff u k‖ - ‖coeff v k‖)]
    calc eig k * ‖coeff (u + v) k‖ ^ 2
        ≤ eig k * (2 * (‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (eig_nonneg k)
      _ = 2 * (eig k * ‖coeff u k‖ ^ 2 + eig k * ‖coeff v k‖ ^ 2) := by ring
  smul_mem' := by
    intro c u hu
    change Summable (fun k : ℤ => eig k * ‖coeff (c • u) k‖ ^ 2)
    have heq : (fun k : ℤ => eig k * ‖coeff (c • u) k‖ ^ 2) =
        fun k : ℤ => ‖c‖ ^ 2 * (eig k * ‖coeff u k‖ ^ 2) := by
      ext k; rw [coeff_smul, norm_mul]; ring
    rw [heq]
    exact hu.mul_left (‖c‖ ^ 2)

private noncomputable def circleQForm (u v : circleFormDom) : ℂ :=
  ∑' k : ℤ, (eig k : ℂ) * (star (coeff u.1 k) * coeff v.1 k)

private lemma circleQForm_self_re (u : circleFormDom) :
    (circleQForm u u).re = ∑' k : ℤ, eig k * ‖coeff u.1 k‖ ^ 2 := by
  have hsum : Summable (fun k : ℤ => (eig k : ℂ) * (star (coeff u.1 k) * coeff u.1 k)) :=
    summable_weighted_mul eig_nonneg u.2 u.2
  change Complex.reCLM (∑' k : ℤ, (eig k : ℂ) * (star (coeff u.1 k) * coeff u.1 k)) = _
  rw [Complex.reCLM.map_tsum hsum]
  congr 1
  ext k
  change ((eig k : ℂ) * (star (coeff u.1 k) * coeff u.1 k)).re = eig k * ‖coeff u.1 k‖ ^ 2
  rw [mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private noncomputable def circleOpDom : Submodule ℂ H where
  carrier := { u : H | Summable (fun k : ℤ => eig k ^ 2 * ‖coeff u k‖ ^ 2) }
  zero_mem' := by simp [coeff_zero]
  add_mem' := by
    intro u v hu hv
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ?_ ((hu.add hv).mul_left 2)
    intro k
    have htri : ‖coeff (u + v) k‖ ≤ ‖coeff u k‖ + ‖coeff v k‖ := by
      rw [coeff_add]; exact norm_add_le _ _
    have hsq : ‖coeff (u + v) k‖ ^ 2 ≤ 2 * (‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2) := by
      nlinarith [norm_nonneg (coeff (u + v) k), sq_nonneg (‖coeff u k‖ - ‖coeff v k‖)]
    calc eig k ^ 2 * ‖coeff (u + v) k‖ ^ 2
        ≤ eig k ^ 2 * (2 * (‖coeff u k‖ ^ 2 + ‖coeff v k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = 2 * (eig k ^ 2 * ‖coeff u k‖ ^ 2 + eig k ^ 2 * ‖coeff v k‖ ^ 2) := by ring
  smul_mem' := by
    intro c u hu
    change Summable (fun k : ℤ => eig k ^ 2 * ‖coeff (c • u) k‖ ^ 2)
    have heq : (fun k : ℤ => eig k ^ 2 * ‖coeff (c • u) k‖ ^ 2) =
        fun k : ℤ => ‖c‖ ^ 2 * (eig k ^ 2 * ‖coeff u k‖ ^ 2) := by
      ext k; rw [coeff_smul, norm_mul]; ring
    rw [heq]
    exact hu.mul_left (‖c‖ ^ 2)

private lemma opDom_le_formDom : circleOpDom ≤ circleFormDom := by
  intro u hu
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _))
    ?_ (hu.add (summable_coeff_sq u))
  intro k
  have hle : eig k ≤ eig k ^ 2 + 1 := by nlinarith [sq_nonneg (eig k - 1)]
  calc eig k * ‖coeff u k‖ ^ 2
      ≤ (eig k ^ 2 + 1) * ‖coeff u k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = eig k ^ 2 * ‖coeff u k‖ ^ 2 + ‖coeff u k‖ ^ 2 := by ring

private noncomputable def circleOpFun (u : circleOpDom) : H :=
  Classical.choose (of_coeff_summable (a := fun k => (eig k : ℂ) * coeff u.1 k) (by
    have h : (fun k : ℤ => ‖(eig k : ℂ) * coeff u.1 k‖ ^ 2) =
        fun k : ℤ => eig k ^ 2 * ‖coeff u.1 k‖ ^ 2 := by
      ext k; rw [norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
    exact h ▸ u.2))

private lemma coeff_circleOpFun (u : circleOpDom) (k : ℤ) :
    coeff (circleOpFun u) k = (eig k : ℂ) * coeff u.1 k :=
  Classical.choose_spec (of_coeff_summable (a := fun k => (eig k : ℂ) * coeff u.1 k) (by
    have h : (fun k : ℤ => ‖(eig k : ℂ) * coeff u.1 k‖ ^ 2) =
        fun k : ℤ => eig k ^ 2 * ‖coeff u.1 k‖ ^ 2 := by
      ext k; rw [norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
    exact h ▸ u.2)) k

private lemma ext_of_coeff {u v : H} (h : ∀ k : ℤ, coeff u k = coeff v k) : u = v := by
  apply eBasis.repr.injective
  ext k
  simpa [coeff, eBasis.repr_apply_apply] using h k

private noncomputable def circleOp : circleOpDom →ₗ[ℂ] H where
  toFun := circleOpFun
  map_add' u v := ext_of_coeff fun k => by
    simp [coeff_circleOpFun, coeff_add, mul_add]
  map_smul' c u := ext_of_coeff fun k => by
    simp [coeff_circleOpFun, coeff_smul, mul_left_comm]

private lemma fourier_isTestSection (k : ℤ) :
    IsTestSection 1 S1 (fun x : S1 => fourier k x) := by
  let F : ℝ → ℂ := fun r => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ))
  have hper : Function.Periodic F 1 := by
    intro r
    simp only [F, Complex.ofReal_add, Complex.ofReal_one]
    have hadd : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((r : ℂ) + 1) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcd : ContDiff ℝ SmoothOrder F :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hlift : hper.lift = (fun x : S1 => @fourier 1 k x) := by
    ext x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    change F r = @fourier 1 k (r : S1)
    rw [fourier_coe_apply]
    simp only [F, Complex.ofReal_one, div_one]
  exact ⟨hlift ▸ contMDiff_of_periodic hper hcd, HasCompactSupport.of_compactSpace _⟩

private lemma fourier_represents_eBasis (k : ℤ) :
    RepresentsTest 1 S1 AddCircle.haarAddCircle (fun x : S1 => @fourier 1 k x) (eBasis k) :=
  ⟨fourier_isTestSection k, by
    have hb : eBasis k = @fourierLp 1 instFactOnePos 2 _ k := by
      simp [eBasis, fourierBasis]
    rw [hb]
    exact @coeFn_fourierLp 1 instFactOnePos 2 _ k⟩

private lemma circleLaplacian_fourier (k : ℤ) (x : S1) :
    circleLaplacian (fun y : S1 => @fourier 1 k y) x =
      (eig k : ℂ) * @fourier 1 k x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let z0 : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  let F : ℝ → ℂ := fun s => @fourier 1 k (s : S1)
  have hFeq : F = fun s : ℝ => Complex.exp (z0 * (s : ℂ)) := by
    ext s
    simp only [F, fourier_coe_apply, Complex.ofReal_one, div_one, z0]
  have hd1 : deriv F = fun s : ℝ => z0 * Complex.exp (z0 * (s : ℂ)) := by
    ext s
    rw [hFeq]
    have h1 : HasDerivAt (fun t : ℝ => z0 * (t : ℂ)) z0 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z0
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (z0 * (t : ℂ)))
        (Complex.exp (z0 * (s : ℂ)) * z0) s :=
      (Complex.hasDerivAt_exp (z0 * (s : ℂ))).comp s h1
    rw [h2.deriv]; ring
  have hd2 : deriv (deriv F) = fun s : ℝ => z0 ^ 2 * Complex.exp (z0 * (s : ℂ)) := by
    ext s
    rw [hd1]
    have h1 : HasDerivAt (fun t : ℝ => z0 * (t : ℂ)) z0 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z0
    have h2 : HasDerivAt (fun t : ℝ => z0 * Complex.exp (z0 * (t : ℂ)))
        (z0 * (Complex.exp (z0 * (s : ℂ)) * z0)) s :=
      ((Complex.hasDerivAt_exp (z0 * (s : ℂ))).comp s h1).const_mul z0
    rw [h2.deriv]; ring
  rw [circleLaplacian_coe]
  change -deriv (deriv F) r - (2 * (Real.pi : ℂ) * Complex.I) * deriv F r +
      ((Real.pi : ℂ) ^ 2) * F r = (eig k : ℂ) * F r
  rw [hd2, hd1, hFeq]
  simp only [eig, z0, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_intCast]
  linear_combination
    (-(4 * (Real.pi : ℂ) ^ 2 * ((k : ℂ) ^ 2 + (k : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ))) * Complex.I_sq

private lemma coeff_laplacian_test {f : S1 → ℂ} {u w : H}
    (hfu : RepresentsTest 1 S1 AddCircle.haarAddCircle f u)
    (hfw : RepresentsTest 1 S1 AddCircle.haarAddCircle (circleLaplacian f) w) (k : ℤ) :
    coeff w k = (eig k : ℂ) * coeff u k := by
  have he : ∃ e : ∀ x : S1, Fin 1 → TangentSpace (𝓡 1) x,
      ∀ x : S1, IsOrthonormalFrame 1 S1 circleMetric x (e x) :=
    ⟨fun _ _ => EuclideanSpace.single 0 1, fun _ i j => by
      fin_cases i; fin_cases j
      rw [if_pos rfl]
      change @inner ℝ E1 _ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1
      rw [toE1_inner]; simp⟩
  rcases he with ⟨e, he⟩
  have hlap := circle_isConnectionLaplacian.2
  have h1 := hlap (fun x => @fourier 1 k x) f (fourier_isTestSection k) hfu.1 e he
  have h2 := hlap f (fun x => @fourier 1 k x) hfu.1 (fourier_isTestSection k) e he
  have hsym : ∫ x : S1, star (circleLaplacian (fun y => @fourier 1 k y) x) * f x
        ∂AddCircle.haarAddCircle =
      ∫ x : S1, star (@fourier 1 k x) * circleLaplacian f x ∂AddCircle.haarAddCircle := by
    rw [h1]
    have hconj : ∫ x : S1, (starRingEnd ℂ) (star (circleLaplacian f x) * @fourier 1 k x)
          ∂AddCircle.haarAddCircle =
        ∫ x : S1, (starRingEnd ℂ) (∑ i : Fin 1,
          star (covDeriv 1 S1 circleForm f x (e x i)) *
            covDeriv 1 S1 circleForm (fun y => @fourier 1 k y) x (e x i))
          ∂AddCircle.haarAddCircle := by
      have h2' := congrArg (starRingEnd ℂ) h2
      rwa [← integral_conj, ← integral_conj] at h2'
    have hswap : ∫ x : S1, (∑ i : Fin 1,
          star (covDeriv 1 S1 circleForm (fun y => @fourier 1 k y) x (e x i)) *
            covDeriv 1 S1 circleForm f x (e x i)) ∂AddCircle.haarAddCircle =
        ∫ x : S1, (starRingEnd ℂ) (∑ i : Fin 1,
          star (covDeriv 1 S1 circleForm f x (e x i)) *
            covDeriv 1 S1 circleForm (fun y => @fourier 1 k y) x (e x i))
          ∂AddCircle.haarAddCircle := by
      congr 1; ext x
      simp only [Fin.sum_univ_one, Complex.star_def, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    rw [hswap, ← hconj]
    congr 1; ext x
    simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm]
  have hcw : coeff w k =
      ∫ x : S1, star (@fourier 1 k x) * circleLaplacian f x ∂AddCircle.haarAddCircle := by
    rw [coeff, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(fourier_represents_eBasis k).2, hfw.2] with x hx1 hx2
    simp [RCLike.inner_apply, hx1, hx2, mul_comm]
  have hcu : coeff u k =
      ∫ x : S1, star (@fourier 1 k x) * f x ∂AddCircle.haarAddCircle := by
    rw [coeff, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(fourier_represents_eBasis k).2, hfu.2] with x hx1 hx2
    simp [RCLike.inner_apply, hx1, hx2, mul_comm]
  rw [hcw, ← hsym, hcu, ← integral_const_mul]
  congr 1; ext x
  rw [circleLaplacian_fourier, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma test_mem_opDom {f : S1 → ℂ} {u : H}
    (hfu : RepresentsTest 1 S1 AddCircle.haarAddCircle f u) :
    u ∈ circleOpDom := by
  have hLf : IsTestSection 1 S1 (circleLaplacian f) := circle_isConnectionLaplacian.1 f hfu.1
  have hcont : Continuous (circleLaplacian f) := hLf.1.continuous
  let w : H := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ⟨circleLaplacian f, hcont⟩
  have hfw : RepresentsTest 1 S1 AddCircle.haarAddCircle (circleLaplacian f) w :=
    ⟨hLf, ContinuousMap.coeFn_toLp AddCircle.haarAddCircle ⟨circleLaplacian f, hcont⟩⟩
  have hsw := summable_coeff_sq w
  have heq : (fun k : ℤ => ‖coeff w k‖ ^ 2) =
      fun k : ℤ => eig k ^ 2 * ‖coeff u k‖ ^ 2 := by
    ext k
    rw [coeff_laplacian_test hfu hfw k, norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
  rwa [heq] at hsw

private lemma trunc_representsTest (u : H) (N : ℕ) :
    ∃ f : S1 → ℂ, RepresentsTest 1 S1 AddCircle.haarAddCircle f
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k • eBasis k) := by
  refine ⟨fun x => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k * @fourier 1 k x, ?_, ?_⟩
  · have hcd : ∀ s : Finset ℤ,
        ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) SmoothOrder
          (fun x : S1 => ∑ k ∈ s, coeff u k * @fourier 1 k x) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using contMDiff_const
      | cons a s has ih =>
        simp_rw [Finset.sum_cons]
        let hmul := (ContinuousLinearMap.mul ℂ ℂ (coeff u a)).restrictScalars ℝ
        exact (hmul.contDiff.contMDiff.comp (fourier_isTestSection a).1).add ih
    exact ⟨hcd _, HasCompactSupport.of_compactSpace _⟩
  · have hae : ∀ s : Finset ℤ,
        ((∑ k ∈ s, coeff u k • eBasis k : H) : S1 → ℂ) =ᵐ[AddCircle.haarAddCircle]
          fun x : S1 => ∑ k ∈ s, coeff u k * @fourier 1 k x := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle : Measure S1)] with x hx
        exact hx
      | cons a s has ih =>
        have hcons : (∑ k ∈ Finset.cons a s has, coeff u k • eBasis k) =
            coeff u a • eBasis a + ∑ k ∈ s, coeff u k • eBasis k := Finset.sum_cons has
        rw [hcons]
        filter_upwards [Lp.coeFn_add (coeff u a • eBasis a) (∑ k ∈ s, coeff u k • eBasis k),
          Lp.coeFn_smul (coeff u a) (eBasis a), (fourier_represents_eBasis a).2, ih]
          with x hadd hsmul ha hs
        rw [Finset.sum_cons has, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, ha, hs]
    exact hae _

private lemma coeff_trunc (u : H) (N : ℕ) (k : ℤ) :
    coeff (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u j • eBasis j) k =
      if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then coeff u k else 0 := by
  simp only [coeff, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp eBasis.orthonormal]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk])
      (fun h => absurd hk h)]
    simp [hk]
  · rw [Finset.sum_eq_zero (fun j hj => by
      have hne : k ≠ j := fun h => hk (h ▸ hj)
      simp [hne])]
    simp [hk]

private lemma tendsto_tsum_compl_Icc {g : ℤ → ℝ} (hg : ∀ k, 0 ≤ g k) (hs : Summable g) :
    Tendsto (fun N : ℕ => ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else g k)
      atTop (nhds 0) := by
  have heq : ∀ N : ℕ,
      (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else g k) =
        (∑' k : ℤ, g k) - ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k := by
    intro N
    have hsplit : ∀ k : ℤ,
        g k = (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then g k else 0) +
          (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else g k) := by
      intro k; by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) <;> simp [hk]
    have hs1 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then g k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact hg k; exact le_rfl])
        (fun k => by split_ifs <;> [exact le_rfl; exact hg k]) hs
    have hs2 : Summable (fun k : ℤ => if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else g k) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact hg k])
        (fun k => by split_ifs <;> [exact hg k; exact le_rfl]) hs
    have hts : (∑' k : ℤ, g k) =
        (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g k) +
          (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else g k) := by
      conv_lhs => rw [show g = _ from funext hsplit]
      rw [hs1.tsum_add hs2, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k hk => if_neg hk)]
      congr 1
      exact Finset.sum_congr rfl fun k hk => if_pos hk
    linarith
  simp_rw [heq]
  have hfilt : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun k : ℤ => k.natAbs), fun N hN k hk => ?_⟩
    have hle : k.natAbs ≤ N := le_trans (Finset.le_sup hk) hN
    rw [Finset.mem_Icc]
    omega
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℤ, g k)).sub (hs.hasSum.comp hfilt)

private lemma circle_isClosedFormClosure :
    IsClosedFormClosure 1 S1 AddCircle.haarAddCircle circleLaplacian
      circleFormDom circleQForm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v₁ v₂
    have hs1 := summable_weighted_mul eig_nonneg u.2 v₁.2
    have hs2 := summable_weighted_mul eig_nonneg u.2 v₂.2
    rw [circleQForm, circleQForm, circleQForm, ← hs1.tsum_add hs2]
    congr 1; ext k
    change (eig k : ℂ) * (star (coeff u.1 k) * coeff (v₁.1 + v₂.1) k) = _
    rw [coeff_add]; ring
  · intro c u v
    have hs := summable_weighted_mul eig_nonneg u.2 v.2
    rw [circleQForm, circleQForm, ← hs.tsum_mul_left c]
    congr 1; ext k
    change (eig k : ℂ) * (star (coeff u.1 k) * coeff (c • v.1) k) = _
    rw [coeff_smul]; ring
  · intro u v
    rw [circleQForm, circleQForm, Complex.star_def]
    rw [Complex.conj_tsum]
    congr 1; ext k
    simp [Complex.conj_ofReal, mul_comm]
  · intro u
    rw [circleQForm_self_re]
    exact tsum_nonneg fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _)
  · intro f u hfu
    exact opDom_le_formDom (test_mem_opDom hfu)
  · intro f₁ f₂ u₁ u₂ hf₁ hf₂
    have hLf₁ : IsTestSection 1 S1 (circleLaplacian f₁) :=
      circle_isConnectionLaplacian.1 f₁ hf₁.1
    let w₁ : H := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
      ⟨circleLaplacian f₁, hLf₁.1.continuous⟩
    have hfw₁ : RepresentsTest 1 S1 AddCircle.haarAddCircle (circleLaplacian f₁) w₁ :=
      ⟨hLf₁, ContinuousMap.coeFn_toLp AddCircle.haarAddCircle
        ⟨circleLaplacian f₁, hLf₁.1.continuous⟩⟩
    have hin : inner ℂ w₁ u₂.1 =
        ∫ x : S1, star (circleLaplacian f₁ x) * f₂ x ∂AddCircle.haarAddCircle := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfw₁.2, hf₂.2] with x hx1 hx2
      simp [RCLike.inner_apply, hx1, hx2, mul_comm]
    rw [← hin, ← (hasSum_inner w₁ u₂.1).tsum_eq, circleQForm]
    congr 1; ext k
    rw [coeff_laplacian_test hf₁ hfw₁ k, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · intro seq u hL2 hCauchy
    have hcoeff_lim : ∀ k : ℤ, Tendsto (fun m => coeff (seq m).1 k) atTop (nhds (coeff u k)) :=
      fun k => (continuous_const.inner continuous_id).continuousAt.tendsto.comp hL2
    have hfin_bound : ∀ (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ (j : ℕ), N ≤ j →
        ∀ s : Finset ℤ, ∑ k ∈ s, eig k * ‖coeff (seq j).1 k - coeff u k‖ ^ 2 ≤ ε := by
      intro ε hε
      rcases hCauchy ε hε with ⟨N, hN⟩
      refine ⟨N, fun j hj s => ?_⟩
      have hterm_lim : Tendsto
          (fun m => ∑ k ∈ s, eig k * ‖coeff (seq j).1 k - coeff (seq m).1 k‖ ^ 2)
          atTop (nhds (∑ k ∈ s, eig k * ‖coeff (seq j).1 k - coeff u k‖ ^ 2)) :=
        tendsto_finsetSum s fun k _ =>
          tendsto_const_nhds.mul
            (((tendsto_const_nhds.sub (hcoeff_lim k)).norm).pow 2)
      refine le_of_tendsto hterm_lim (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
      have hlt := hN j m hj hm
      rw [circleQForm_self_re] at hlt
      have hsum : Summable (fun k : ℤ => eig k * ‖coeff (seq j - seq m).1 k‖ ^ 2) :=
        (seq j - seq m).2
      have hle : ∑ k ∈ s, eig k * ‖coeff (seq j).1 k - coeff (seq m).1 k‖ ^ 2 ≤
          ∑' k : ℤ, eig k * ‖coeff (seq j - seq m).1 k‖ ^ 2 := by
        simpa [coeff_sub] using hsum.sum_le_tsum s
          (fun k _ => mul_nonneg (eig_nonneg k) (sq_nonneg _))
      exact le_trans hle hlt.le
    rcases hfin_bound 1 one_pos with ⟨N₀, hN₀⟩
    have hdiff_sum : Summable (fun k : ℤ => eig k * ‖coeff (seq N₀).1 k - coeff u k‖ ^ 2) :=
      summable_of_sum_le (fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _)) (hN₀ N₀ le_rfl)
    have hu : u ∈ circleFormDom := by
      have hmem : (seq N₀).1 - u ∈ circleFormDom := by
        simpa [circleFormDom, coeff_sub] using hdiff_sum
      have heq : u = (seq N₀).1 - ((seq N₀).1 - u) := by abel
      rw [heq]
      exact circleFormDom.sub_mem (seq N₀).2 hmem
    refine ⟨hu, Metric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    rcases hfin_bound (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun j hj => ?_⟩
    have hnn : 0 ≤ (circleQForm (seq j - ⟨u, hu⟩) (seq j - ⟨u, hu⟩)).re := by
      rw [circleQForm_self_re]
      exact tsum_nonneg fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, circleQForm_self_re]
    have hle : (∑' k : ℤ, eig k * ‖coeff (seq j - ⟨u, hu⟩).1 k‖ ^ 2) ≤ ε / 2 := by
      let d : circleFormDom := seq j - ⟨u, hu⟩
      have hsd : Summable (fun k : ℤ => eig k * ‖coeff d.1 k‖ ^ 2) := d.2
      exact hsd.tsum_le_of_sum_le fun s => by
        have hsub : ∀ k : ℤ, coeff d.1 k = coeff (seq j).1 k - coeff u k :=
          fun k => coeff_sub (seq j).1 u k
        simpa only [hsub] using hN j hj s
    exact lt_of_le_of_lt hle (half_lt_self hε)
  · intro u
    let seqVal : ℕ → H := fun N =>
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u.1 k • eBasis k
    have hmem : ∀ N : ℕ, seqVal N ∈ circleFormDom := by
      intro N
      rcases trunc_representsTest u.1 N with ⟨f, hf⟩
      exact opDom_le_formDom (test_mem_opDom hf)
    let seq : ℕ → circleFormDom := fun N => ⟨seqVal N, hmem N⟩
    refine ⟨seq, fun N => trunc_representsTest u.1 N, ?_, ?_⟩
    · have hnorm_sq : Tendsto (fun N : ℕ => ‖seqVal N - u.1‖ ^ 2) atTop (nhds 0) := by
        have heq : ∀ N : ℕ, ‖seqVal N - u.1‖ ^ 2 =
            ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
              else ‖coeff u.1 k‖ ^ 2 := by
          intro N
          rw [← (hasSum_norm_sq (seqVal N - u.1)).tsum_eq]
          congr 1; ext k
          simp only [seqVal, coeff_sub, coeff_trunc]
          split_ifs <;> simp
        simp_rw [heq]
        exact tendsto_tsum_compl_Icc (fun _ => sq_nonneg _) (summable_coeff_sq u.1)
      have hnorm : Tendsto (fun N : ℕ => ‖seqVal N - u.1‖) atTop (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    · have heq : ∀ N : ℕ, (circleQForm (seq N - u) (seq N - u)).re =
          ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
            else eig k * ‖coeff u.1 k‖ ^ 2 := by
        intro N
        rw [circleQForm_self_re]
        congr 1; ext k
        change eig k * ‖coeff (seqVal N - u.1) k‖ ^ 2 = _
        simp only [seqVal, coeff_sub, coeff_trunc]
        split_ifs <;> simp
      simp_rw [heq]
      exact tendsto_tsum_compl_Icc
        (fun k => mul_nonneg (eig_nonneg k) (sq_nonneg _)) u.2

private lemma eBasis_mem_opDom (k : ℤ) : eBasis k ∈ circleOpDom :=
  test_mem_opDom (fourier_represents_eBasis k)

private lemma coeff_eBasis (k j : ℤ) : coeff (eBasis k) j = if j = k then 1 else 0 := by
  simp [coeff, orthonormal_iff_ite.mp eBasis.orthonormal, eq_comm]

private lemma circle_isFriedrichsExtension :
    IsFriedrichsExtension 1 S1 AddCircle.haarAddCircle circleLaplacian
      circleFormDom circleQForm circleOpDom circleOp := by
  refine ⟨circle_isClosedFormClosure, ?_, ?_, ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro u ε hε
    have hnorm_sq : Tendsto
        (fun N : ℕ => ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k • eBasis k) - u‖ ^ 2)
        atTop (nhds 0) := by
      have heq : ∀ N : ℕ,
          ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k • eBasis k) - u‖ ^ 2 =
            ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else ‖coeff u k‖ ^ 2 := by
        intro N
        rw [← (hasSum_norm_sq _).tsum_eq]
        congr 1; ext k
        simp only [coeff_sub, coeff_trunc]
        split_ifs <;> simp
      simp_rw [heq]
      exact tendsto_tsum_compl_Icc (fun _ => sq_nonneg _) (summable_coeff_sq u)
    have hnorm : Tendsto
        (fun N : ℕ => ‖(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k • eBasis k) - u‖)
        atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq)
    rcases (Metric.tendsto_atTop.mp hnorm ε hε) with ⟨N, hN⟩
    refine ⟨∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), coeff u k • eBasis k, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    · exact circleOpDom.sum_mem fun k _ => circleOpDom.smul_mem _ (eBasis_mem_opDom k)
  · intro u v
    rw [← (hasSum_inner (circleOp u) v.1).tsum_eq, ← (hasSum_inner u.1 (circleOp v)).tsum_eq]
    congr 1; ext k
    change star (coeff (circleOpFun u) k) * coeff v.1 k =
      star (coeff u.1 k) * coeff (circleOpFun v) k
    rw [coeff_circleOpFun, coeff_circleOpFun, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · intro x y hxy
    have hrel : ∀ k : ℤ, coeff y k = (eig k : ℂ) * coeff x k := by
      intro k
      have hk := hxy ⟨eBasis k, eBasis_mem_opDom k⟩
      have hlhs : inner ℂ (circleOp ⟨eBasis k, eBasis_mem_opDom k⟩) x =
          (eig k : ℂ) * coeff x k := by
        have hop : circleOp ⟨eBasis k, eBasis_mem_opDom k⟩ = (eig k : ℂ) • eBasis k := by
          apply ext_of_coeff; intro j
          change coeff (circleOpFun ⟨eBasis k, eBasis_mem_opDom k⟩) j = _
          rw [coeff_circleOpFun, coeff_smul, coeff_eBasis]
          split_ifs with hj <;> simp [hj]
        rw [hop, inner_smul_left, Complex.conj_ofReal]
        rfl
      rw [hlhs] at hk
      exact hk.symm
    have hx : x ∈ circleOpDom := by
      have hsy := summable_coeff_sq y
      have heq : (fun k : ℤ => ‖coeff y k‖ ^ 2) =
          fun k : ℤ => eig k ^ 2 * ‖coeff x k‖ ^ 2 := by
        ext k
        rw [hrel k, norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
      rwa [heq] at hsy
    refine ⟨hx, ext_of_coeff fun k => ?_⟩
    change coeff (circleOpFun ⟨x, hx⟩) k = coeff y k
    rw [coeff_circleOpFun, hrel k]
  · intro u w
    constructor
    · rintro ⟨hu, rfl⟩
      refine ⟨opDom_le_formDom hu, fun v => ?_⟩
      rw [circleQForm, ← (hasSum_inner (circleOp ⟨u, hu⟩) v.1).tsum_eq]
      congr 1; ext k
      change (eig k : ℂ) * (star (coeff u k) * coeff v.1 k) =
        star (coeff (circleOpFun ⟨u, hu⟩) k) * coeff v.1 k
      rw [coeff_circleOpFun, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    · rintro ⟨hu, hform⟩
      have hrel : ∀ k : ℤ, coeff w k = (eig k : ℂ) * coeff u k := by
        intro k
        have hk := hform ⟨eBasis k, opDom_le_formDom (eBasis_mem_opDom k)⟩
        rw [circleQForm, tsum_eq_single k (fun j hjk => by simp [coeff_eBasis, hjk])] at hk
        simp only [coeff_eBasis, if_true, mul_one] at hk
        have hrhs : inner ℂ w (eBasis k) = star (coeff w k) := by
          rw [← inner_conj_symm]; rfl
        rw [hrhs] at hk
        have hconj := congrArg star hk
        simpa [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm] using hconj.symm
      have huop : u ∈ circleOpDom := by
        have hsw := summable_coeff_sq w
        have heq : (fun k : ℤ => ‖coeff w k‖ ^ 2) =
            fun k : ℤ => eig k ^ 2 * ‖coeff u k‖ ^ 2 := by
          ext k
          rw [hrel k, norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
        rwa [heq] at hsw
      refine ⟨huop, ext_of_coeff fun k => ?_⟩
      change coeff (circleOpFun ⟨u, huop⟩) k = coeff w k
      rw [coeff_circleOpFun, hrel k]

/-! ### Heat semigroup `exp(-t L)` -/

private lemma exp_neg_mul_eig_le_one {t : ℝ} (ht : 0 ≤ t) (k : ℤ) :
    Real.exp (-t * eig k) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [eig_nonneg k])

private lemma summable_semigroup_coeff (t : ℝ) (ht : 0 ≤ t) (u : H) :
    Summable (fun k : ℤ => ‖((Real.exp (-t * eig k) : ℝ) : ℂ) * coeff u k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (summable_coeff_sq u)
  intro k
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
  have h1 : Real.exp (-t * eig k) ^ 2 ≤ 1 := by
    have hle := exp_neg_mul_eig_le_one ht k
    nlinarith [Real.exp_nonneg (-t * eig k)]
  nlinarith [sq_nonneg ‖coeff u k‖]

private noncomputable def heatOpFun (t : ℝ) (ht : 0 ≤ t) (u : H) : H :=
  Classical.choose (of_coeff_summable (summable_semigroup_coeff t ht u))

private lemma coeff_heatOpFun (t : ℝ) (ht : 0 ≤ t) (u : H) (k : ℤ) :
    coeff (heatOpFun t ht u) k = (Real.exp (-t * eig k) : ℂ) * coeff u k :=
  Classical.choose_spec (of_coeff_summable (summable_semigroup_coeff t ht u)) k

private lemma norm_heatOpFun_le (t : ℝ) (ht : 0 ≤ t) (u : H) :
    ‖heatOpFun t ht u‖ ≤ ‖u‖ := by
  have hsq : ‖heatOpFun t ht u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← (hasSum_norm_sq (heatOpFun t ht u)).tsum_eq, ← (hasSum_norm_sq u).tsum_eq]
    refine (hasSum_norm_sq (heatOpFun t ht u)).summable.tsum_le_tsum ?_ (summable_coeff_sq u)
    intro k
    rw [coeff_heatOpFun, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    have h1 : Real.exp (-t * eig k) ^ 2 ≤ 1 := by
      have hle := exp_neg_mul_eig_le_one ht k
      nlinarith [Real.exp_nonneg (-t * eig k)]
    nlinarith [sq_nonneg ‖coeff u k‖]
  nlinarith [norm_nonneg (heatOpFun t ht u), norm_nonneg u]

private noncomputable def circleSemigroup (t : ℝ) : H →L[ℂ] H :=
  if ht : 0 ≤ t then
    LinearMap.mkContinuous
      { toFun := heatOpFun t ht
        map_add' := fun u v => ext_of_coeff fun k => by
          simp [coeff_heatOpFun, coeff_add, mul_add]
        map_smul' := fun c u => ext_of_coeff fun k => by
          simp [coeff_heatOpFun, coeff_smul, mul_left_comm] }
      1 (fun u => by simpa using norm_heatOpFun_le t ht u)
  else ContinuousLinearMap.id ℂ H

private lemma coeff_circleSemigroup {t : ℝ} (ht : 0 ≤ t) (u : H) (k : ℤ) :
    coeff (circleSemigroup t u) k = (Real.exp (-t * eig k) : ℂ) * coeff u k := by
  simp only [circleSemigroup, dif_pos ht, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, coeff_heatOpFun]

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)], ?_⟩
  linarith [Real.add_one_le_exp (-x)]

private lemma circle_isHeatSemigroup :
    IsHeatSemigroup S1 AddCircle.haarAddCircle circleOpDom circleOp circleSemigroup := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext1 u
    apply ext_of_coeff; intro k
    rw [coeff_circleSemigroup le_rfl]
    simp
  · intro s t hs ht
    ext1 u
    apply ext_of_coeff; intro k
    have hst : 0 ≤ s + t := add_nonneg hs ht
    simp only [ContinuousLinearMap.comp_apply, coeff_circleSemigroup hst,
      coeff_circleSemigroup hs, coeff_circleSemigroup ht, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 3; ring
  · intro t ht
    simp only [circleSemigroup, dif_pos ht]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · intro u
    have hnorm_sq : Tendsto (fun t : ℝ => ‖circleSemigroup t u - u‖ ^ 2)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have htail := tendsto_tsum_compl_Icc (fun _ => sq_nonneg _) (summable_coeff_sq u)
      rcases (Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)) with ⟨N, hN⟩
      have hNlt : (∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
          else ‖coeff u k‖ ^ 2) < ε / 2 := by
        have h := hN N le_rfl
        have hnn : 0 ≤ ∑' k : ℤ, if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0
            else ‖coeff u k‖ ^ 2 :=
          tsum_nonneg fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hfin : Tendsto
          (fun t : ℝ => ∑ k ∈ S, (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2)
          (nhds 0) (nhds 0) := by
        have h0 : (0 : ℝ) = ∑ k ∈ S, (1 - Real.exp (-(0 : ℝ) * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 := by
          simp
        conv_rhs => rw [h0]
        exact tendsto_finsetSum S fun k _ =>
          ((((tendsto_id.neg.mul tendsto_const_nhds).rexp |> tendsto_const_nhds.sub).pow 2).mul
            tendsto_const_nhds)
      rcases (Metric.tendsto_nhds_nhds.mp hfin (ε / 2) (half_pos hε)) with ⟨δ, hδ, hδlt⟩
      refine ⟨δ, hδ, fun t ht htd => ?_⟩
      have hnn : 0 ≤ ‖circleSemigroup t u - u‖ ^ 2 := sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← (hasSum_norm_sq _).tsum_eq]
      have hterm : ∀ k : ℤ, ‖coeff (circleSemigroup t u - u) k‖ ^ 2 =
          (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 := by
        intro k
        rw [coeff_sub, coeff_circleSemigroup ht]
        have hsub : (Real.exp (-t * eig k) : ℂ) * coeff u k - coeff u k =
            -((1 - Real.exp (-t * eig k) : ℝ) : ℂ) * coeff u k := by
          push_cast; ring
        have hb : 0 ≤ 1 - Real.exp (-t * eig k) := by
          have h := (one_sub_exp_neg_bounds (mul_nonneg ht (eig_nonneg k))).1
          rwa [← neg_mul] at h
        rw [hsub, neg_mul, norm_neg, norm_mul, Complex.norm_of_nonneg hb, mul_pow]
      have hbound : ∀ k : ℤ, ‖coeff (circleSemigroup t u - u) k‖ ^ 2 ≤
          (if k ∈ S then (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 else 0) +
            (if k ∈ S then 0 else ‖coeff u k‖ ^ 2) := by
        intro k
        rw [hterm k]
        by_cases hk : k ∈ S
        · simp [hk]
        · simp only [hk, if_false, zero_add]
          have hb : 0 ≤ 1 - Real.exp (-t * eig k) := by
            have h := (one_sub_exp_neg_bounds (mul_nonneg ht (eig_nonneg k))).1
            rwa [← neg_mul] at h
          have hle1 : 1 - Real.exp (-t * eig k) ≤ 1 := by linarith [Real.exp_pos (-t * eig k)]
          have hsq1 : (1 - Real.exp (-t * eig k)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖coeff u k‖]
      have hs1 : Summable (fun k : ℤ =>
          if k ∈ S then (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := S) fun k hk => if_neg hk
      have hs2 : Summable (fun k : ℤ => if k ∈ S then 0 else ‖coeff u k‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
          (fun k => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) (summable_coeff_sq u)
      have hle_tot := (hasSum_norm_sq (circleSemigroup t u - u)).summable.tsum_le_tsum
        hbound (hs1.add hs2)
      rw [hs1.tsum_add hs2, tsum_eq_sum (s := S) (fun k hk => if_neg hk)] at hle_tot
      have hsumS : (∑ k ∈ S, if k ∈ S then (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2
          else 0) = ∑ k ∈ S, (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk => if_pos hk
      rw [hsumS] at hle_tot
      have hflt : ∑ k ∈ S, (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 < ε / 2 := by
        have h := hδlt htd
        have hfnn : 0 ≤ ∑ k ∈ S, (1 - Real.exp (-t * eig k)) ^ 2 * ‖coeff u k‖ ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hfnn] at h
      exact lt_of_le_of_lt hle_tot (by linarith [hflt, hNlt])
    have hnorm : Tendsto (fun t : ℝ => ‖circleSemigroup t u - u‖)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  · intro u w
    have hquot_lim : ∀ k : ℤ,
        Tendsto (fun t : ℝ => (1 - Real.exp (-t * eig k)) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (eig k)) := by
      intro k
      have hhd : HasDerivAt (fun t : ℝ => -Real.exp (-t * eig k)) (eig k) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -t * eig k) (-eig k) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (eig k))
        have h2 : HasDerivAt (fun t : ℝ => -Real.exp (-t * eig k))
            (-(Real.exp (-(0 : ℝ) * eig k) * (-eig k))) 0 := h1.exp.neg
        simpa using h2
      have hslope := hhd.tendsto_slope_zero_right
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul, sub_neg_eq_add]
      field_simp [ht.ne']
      ring
    constructor
    · rintro ⟨hu, rfl⟩
      have hnorm_sq : Tendsto
          (fun t : ℝ => ‖((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u) - circleOp ⟨u, hu⟩‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have htail := tendsto_tsum_compl_Icc
          (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hu
        rcases (Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)) with ⟨N, hN⟩
        let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
        have hNlt : (∑' k : ℤ, if k ∈ S then 0 else eig k ^ 2 * ‖coeff u k‖ ^ 2) < ε / 2 := by
          have h := hN N le_rfl
          have hnn : 0 ≤ ∑' k : ℤ, if k ∈ S then 0 else eig k ^ 2 * ‖coeff u k‖ ^ 2 :=
            tsum_nonneg fun k => by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)]
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
        have hfin : Tendsto
            (fun t : ℝ => ∑ k ∈ S,
              ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h0 : (0 : ℝ) = ∑ _k ∈ S, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finsetSum S fun k _ => ?_
          have h := (((hquot_lim k).sub (tendsto_const_nhds (x := eig k))).pow 2).mul
            (tendsto_const_nhds (x := ‖coeff u k‖ ^ 2))
          simpa using h
        rcases (Metric.tendsto_nhdsWithin_nhds.mp hfin (ε / 2) (half_pos hε)) with
          ⟨δ, hδ, hδlt⟩
        refine ⟨δ, hδ, fun t (ht : 0 < t) htd => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), ← (hasSum_norm_sq _).tsum_eq]
        have hterm : ∀ k : ℤ,
            ‖coeff (((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u) - circleOp ⟨u, hu⟩) k‖ ^ 2 =
              ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2 := by
          intro k
          change ‖coeff (((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u) -
            circleOpFun ⟨u, hu⟩) k‖ ^ 2 = _
          rw [coeff_sub, coeff_smul, coeff_sub, coeff_circleSemigroup ht.le, coeff_circleOpFun]
          have halg : ((t⁻¹ : ℝ) : ℂ) * (coeff u k - (Real.exp (-t * eig k) : ℂ) * coeff u k) -
              (eig k : ℂ) * coeff u k =
              (((1 - Real.exp (-t * eig k)) / t - eig k : ℝ) : ℂ) * coeff u k := by
            push_cast; rw [div_eq_mul_inv]; ring
          rw [halg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hq_sq : ∀ k : ℤ, ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 ≤ eig k ^ 2 := by
          intro k
          have hb := one_sub_exp_neg_bounds (mul_nonneg ht.le (eig_nonneg k))
          rw [← neg_mul] at hb
          have hq0 : 0 ≤ (1 - Real.exp (-t * eig k)) / t := div_nonneg hb.1 ht.le
          have hq1 : (1 - Real.exp (-t * eig k)) / t ≤ eig k := by
            rw [div_le_iff₀ ht]; linarith [hb.2]
          nlinarith
        have hbound : ∀ k : ℤ,
            ‖coeff (((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u) - circleOp ⟨u, hu⟩) k‖ ^ 2 ≤
              (if k ∈ S then ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2
                else 0) +
              (if k ∈ S then 0 else eig k ^ 2 * ‖coeff u k‖ ^ 2) := by
          intro k
          rw [hterm k]
          by_cases hk : k ∈ S
          · simp [hk]
          · simp only [hk, if_false, zero_add]
            exact mul_le_mul_of_nonneg_right (hq_sq k) (sq_nonneg _)
        have hs1 : Summable (fun k : ℤ =>
            if k ∈ S then ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2
              else 0) :=
          summable_of_ne_finset_zero (s := S) fun k hk => if_neg hk
        have hs2 : Summable (fun k : ℤ => if k ∈ S then 0 else eig k ^ 2 * ‖coeff u k‖ ^ 2) :=
          Summable.of_nonneg_of_le
            (fun k => by
              split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)])
            (fun k => by
              split_ifs <;> [exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl]) hu
        have hle_tot := (hasSum_norm_sq _).summable.tsum_le_tsum hbound (hs1.add hs2)
        rw [hs1.tsum_add hs2, tsum_eq_sum (s := S) (fun k hk => if_neg hk)] at hle_tot
        have hsumS : (∑ k ∈ S, if k ∈ S then
              ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2 else 0) =
            ∑ k ∈ S, ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2 :=
          Finset.sum_congr rfl fun k hk => if_pos hk
        rw [hsumS] at hle_tot
        have hflt : ∑ k ∈ S,
            ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2 < ε / 2 := by
          have h := hδlt ht htd
          have hfnn : 0 ≤ ∑ k ∈ S,
              ((1 - Real.exp (-t * eig k)) / t - eig k) ^ 2 * ‖coeff u k‖ ^ 2 :=
            Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hfnn] at h
        linarith
      have hnorm : Tendsto
          (fun t : ℝ => ‖((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u) - circleOp ⟨u, hu⟩‖)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
          (Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_sq)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
    · intro htend
      have hrel : ∀ k : ℤ, coeff w k = (eig k : ℂ) * coeff u k := by
        intro k
        have h1 : Tendsto
            (fun t : ℝ => coeff (((t⁻¹ : ℝ) : ℂ) • (u - circleSemigroup t u)) k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (coeff w k)) :=
          (continuous_const.inner continuous_id).continuousAt.tendsto.comp htend
        have h2 : Tendsto
            (fun t : ℝ => (((1 - Real.exp (-t * eig k)) / t : ℝ) : ℂ) * coeff u k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((eig k : ℂ) * coeff u k)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp (hquot_lim k)).mul
            tendsto_const_nhds
        have h1' : Tendsto
            (fun t : ℝ => (((1 - Real.exp (-t * eig k)) / t : ℝ) : ℂ) * coeff u k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (coeff w k)) := by
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [coeff_smul, coeff_sub, coeff_circleSemigroup ht.le]
          push_cast; rw [div_eq_mul_inv]; ring
        exact tendsto_nhds_unique h1' h2
      have hu : u ∈ circleOpDom := by
        have hsw := summable_coeff_sq w
        have heq : (fun k : ℤ => ‖coeff w k‖ ^ 2) =
            fun k : ℤ => eig k ^ 2 * ‖coeff u k‖ ^ 2 := by
          ext k
          rw [hrel k, norm_mul, Complex.norm_of_nonneg (eig_nonneg k), mul_pow]
        rwa [heq] at hsw
      refine ⟨hu, ext_of_coeff fun k => ?_⟩
      change coeff (circleOpFun ⟨u, hu⟩) k = coeff w k
      rw [coeff_circleOpFun, hrel k]

/-! ### Smooth heat kernel `h(t, x, y)` and antipodal vanishing -/

private lemma summable_poly_exp_eig {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun k : ℤ => (|k| : ℝ) ^ d * Real.exp (-c * eig k)) := by
  have hfact : ∀ m : ℕ, m ≠ 0 → (m : ℝ) ^ d * Real.exp (-c * (m : ℝ)) ≤
      ((d + 2).factorial : ℝ) * (c⁻¹) ^ (d + 2) * ((m : ℝ) ^ 2)⁻¹ := by
    intro m hm
    exact by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hcm : 0 ≤ c * (m : ℝ) := mul_nonneg hc.le hmpos.le
      have hexp : (c * (m : ℝ)) ^ (d + 2) / ((d + 2).factorial : ℝ) ≤
          Real.exp (c * (m : ℝ)) :=
        Real.pow_div_factorial_le_exp (c * (m : ℝ)) hcm (d + 2)
      have hfac_pos : (0 : ℝ) < ((d + 2).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmul : (m : ℝ) ^ (d + 2) * Real.exp (-c * (m : ℝ)) ≤
          ((d + 2).factorial : ℝ) * (c⁻¹) ^ (d + 2) := by
        have h1 : (c * (m : ℝ)) ^ (d + 2) * Real.exp (-c * (m : ℝ)) ≤
            ((d + 2).factorial : ℝ) := by
          have hprod : Real.exp (c * (m : ℝ)) * Real.exp (-c * (m : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          have h2 := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-c * (m : ℝ)))
          rw [hprod, div_mul_eq_mul_div, div_le_iff₀ hfac_pos, one_mul] at h2
          exact h2
        have hcpos : (0 : ℝ) < c ^ (d + 2) := pow_pos hc _
        rw [mul_pow] at h1
        calc (m : ℝ) ^ (d + 2) * Real.exp (-c * (m : ℝ))
            = (c ^ (d + 2))⁻¹ * (c ^ (d + 2) * (m : ℝ) ^ (d + 2) * Real.exp (-c * (m : ℝ))) := by
              field_simp
          _ ≤ (c ^ (d + 2))⁻¹ * ((d + 2).factorial : ℝ) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcpos.le)
          _ = ((d + 2).factorial : ℝ) * (c⁻¹) ^ (d + 2) := by rw [inv_pow, mul_comm]
      have hsplit : (m : ℝ) ^ d * Real.exp (-c * (m : ℝ)) =
          ((m : ℝ) ^ (d + 2) * Real.exp (-c * (m : ℝ))) * ((m : ℝ) ^ 2)⁻¹ := by
        have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
        rw [pow_add]
        field_simp
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (sq_nonneg _))
  have hnat : Summable (fun m : ℕ => (m : ℝ) ^ d * Real.exp (-c * (m : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    have hp2 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) 1).mpr
        (by simp [Real.summable_nat_pow_inv])
    exact Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (Nat.cast_nonneg (m + 1)) d) (Real.exp_nonneg _))
      (fun m => hfact (m + 1) (Nat.succ_ne_zero m)) (hp2.mul_left _)
  have heig_ge : ∀ k : ℤ, (k.natAbs : ℝ) ≤ eig k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [eig]; positivity
    · have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have habs : (|(k : ℝ) + 1 / 2|) ≥ (k.natAbs : ℝ) / 2 := by
        have hcast : (k.natAbs : ℝ) = |(k : ℝ)| := by
          rcases Int.natAbs_eq k with h | h
          · have hc : (k : ℝ) = (k.natAbs : ℝ) := by rw [h]; exact Int.cast_natCast _
            rw [hc, abs_of_nonneg (Nat.cast_nonneg _)]
          · have hc : (k : ℝ) = -(k.natAbs : ℝ) := by
              conv_lhs => rw [h]
              rw [Int.cast_neg, Int.cast_natCast]
            rw [hc, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hcast]
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
          linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
          linarith
      have h2pi : (2 : ℝ) * (k.natAbs : ℝ) ≤ |2 * Real.pi * ((k : ℝ) + 1 / 2)| := by
        rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
      have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
      have hsq : (2 * Real.pi * ((k : ℝ) + 1 / 2)) ^ 2 =
          |2 * Real.pi * ((k : ℝ) + 1 / 2)| ^ 2 := (sq_abs _).symm
      rw [eig, hsq]
      nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (by positivity) d) (Real.exp_nonneg _)) ?_ hnat
    intro m
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg m) d)
    apply Real.exp_le_exp.mpr
    have hg := heig_ge (m : ℤ)
    simp only [Int.natAbs_natCast] at hg
    nlinarith
  · refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (pow_nonneg (by positivity) d) (Real.exp_nonneg _)) ?_ hnat
    intro m
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg m) d)
    apply Real.exp_le_exp.mpr
    have hg := heig_ge (-(m : ℤ))
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hg
    nlinarith

private noncomputable def kernelTerm (k : ℤ) (t : ℝ) (x y : S1) : ℂ :=
  (Real.exp (-t * eig k) : ℂ) * @fourier 1 k (y - x)

private noncomputable def circleHeatKernel (t : ℝ) (x y : S1) : ℂ :=
  if 0 < t then ∑' k : ℤ, kernelTerm k t x y else 0

private lemma summable_exp_eig {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ => Real.exp (-t * eig k)) := by
  simpa using summable_poly_exp_eig ht 0

private lemma norm_kernelTerm (k : ℤ) (t : ℝ) (x y : S1) :
    ‖kernelTerm k t x y‖ = Real.exp (-t * eig k) := by
  rw [kernelTerm, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
    fourier_apply, Circle.norm_coe, mul_one]

private lemma summable_kernelTerm {t : ℝ} (ht : 0 < t) (x y : S1) :
    Summable (fun k : ℤ => kernelTerm k t x y) :=
  Summable.of_norm (by simpa [norm_kernelTerm] using summable_exp_eig ht)

private noncomputable def flatTerm (k : ℤ) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  Complex.exp (-(p.1 : ℂ) * (eig k : ℂ) +
    (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((p.2.2 : ℂ) - (p.2.1 : ℂ)))

private noncomputable def flatLinear (k : ℤ) : (ℝ × (ℝ × ℝ)) →L[ℝ] ℂ :=
  (-(eig k : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) +
    (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) •
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private lemma flatTerm_eq (k : ℤ) (p : ℝ × (ℝ × ℝ)) :
    flatTerm k p = Complex.exp (flatLinear k p) := by
  simp [flatTerm, flatLinear, mul_comm]

private lemma norm_flatTerm (k : ℤ) (p : ℝ × (ℝ × ℝ)) :
    ‖flatTerm k p‖ = Real.exp (-p.1 * eig k) := by
  rw [flatTerm, Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re]

private lemma norm_flatLinear_le (k : ℤ) :
    ‖flatLinear k‖ ≤ 2 * eig k + 12 * Real.pi * (|k| : ℝ) := by
  have hnn_rhs : 0 ≤ 2 * eig k + 12 * Real.pi * (|k| : ℝ) :=
    add_nonneg (mul_nonneg zero_le_two (eig_nonneg k))
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg (k : ℝ)))
  refine ContinuousLinearMap.opNorm_le_bound _ hnn_rhs fun p => ?_
  have hp1 : |p.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le p)
  have hp21 : |p.2.1| ≤ ‖p‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_fst_le p.2) (norm_snd_le p)
  have hp22 : |p.2.2| ≤ ‖p‖ :=
    le_trans (by simpa [Real.norm_eq_abs] using norm_snd_le p.2) (norm_snd_le p)
  have hval : flatLinear k p =
      -(eig k : ℂ) * (p.1 : ℂ) +
        (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((p.2.2 - p.2.1 : ℝ) : ℂ) := by
    simp [flatLinear, mul_comm]
  rw [hval]
  have hn1 : ‖-(eig k : ℂ) * (p.1 : ℂ)‖ ≤ eig k * ‖p‖ := by
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg (eig_nonneg k), Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp1 (eig_nonneg k)
  have hn2 : ‖(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((p.2.2 - p.2.1 : ℝ) : ℂ)‖ ≤
      4 * Real.pi * (|k| : ℝ) * ‖p‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hsub : |p.2.2 - p.2.1| ≤ 2 * ‖p‖ :=
      le_trans (abs_sub _ _) (by linarith)

    calc 2 * Real.pi * (|k| : ℝ) * |p.2.2 - p.2.1|
        ≤ 2 * Real.pi * (|k| : ℝ) * (2 * ‖p‖) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 4 * Real.pi * (|k| : ℝ) * ‖p‖ := by ring
  refine le_trans (norm_add_le _ _) ?_
  have hpi : 0 ≤ Real.pi * (|k| : ℝ) * ‖p‖ :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg (k : ℝ))) (norm_nonneg p)
  have he : 0 ≤ eig k * ‖p‖ := mul_nonneg (eig_nonneg k) (norm_nonneg p)
  linarith

private lemma summable_flatLinear_pow_exp {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable (fun k : ℤ => ‖flatLinear k‖ ^ m * Real.exp (-c * eig k)) := by
  have hbound' : ∀ k : ℤ, ‖flatLinear k‖ ≤ 300 * (1 + (|k| : ℝ) ^ 2) := by
    intro k
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hksq : (k : ℝ) ^ 2 = (|k| : ℝ) ^ 2 := (sq_abs (k : ℝ)).symm.trans (by norm_cast)
    have h1 : ((k : ℝ) + 1 / 2) ^ 2 ≤ 2 * (|k| : ℝ) ^ 2 + 1 := by
      rw [← hksq]; nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
    have h2 : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith [Real.pi_pos]
    have heig : eig k ≤ 64 * (2 * (|k| : ℝ) ^ 2 + 1) := by
      rw [eig, mul_pow]
      exact mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)
    have hk2 : (|k| : ℝ) ≤ 1 + (|k| : ℝ) ^ 2 := by nlinarith [sq_nonneg ((|k| : ℝ) - 1)]
    have hlin := norm_flatLinear_le k
    have h0 : 0 ≤ (|k| : ℝ) := abs_nonneg (k : ℝ)
    have hp : 12 * Real.pi * (|k| : ℝ) ≤ 48 * (1 + (|k| : ℝ) ^ 2) := by
      calc 12 * Real.pi * (|k| : ℝ) ≤ 48 * (|k| : ℝ) := by nlinarith
        _ ≤ 48 * (1 + (|k| : ℝ) ^ 2) := by nlinarith
    nlinarith [sq_nonneg (|k| : ℝ)]
  have hpow : ∀ k : ℤ, ‖flatLinear k‖ ^ m ≤ (600 : ℝ) ^ m * (1 + (|k| : ℝ) ^ (2 * m)) := by
    intro k
    have h1 : 1 + (|k| : ℝ) ^ 2 ≤ 2 * max 1 ((|k| : ℝ) ^ 2) := by
      rcases le_total 1 ((|k| : ℝ) ^ 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h2 : ‖flatLinear k‖ ≤ 600 * max 1 ((|k| : ℝ) ^ 2) :=
      le_trans (hbound' k) (by linarith)
    calc ‖flatLinear k‖ ^ m
        ≤ (600 * max 1 ((|k| : ℝ) ^ 2)) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) h2 m
      _ = (600 : ℝ) ^ m * (max 1 ((|k| : ℝ) ^ 2)) ^ m := mul_pow _ _ _
      _ ≤ (600 : ℝ) ^ m * (1 + (|k| : ℝ) ^ (2 * m)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total 1 ((|k| : ℝ) ^ 2) with h | h
          · rw [max_eq_right h, ← pow_mul]; linarith
          · rw [max_eq_left h, one_pow]
            linarith [pow_nonneg (abs_nonneg (k : ℝ) : (0 : ℝ) ≤ (|k| : ℝ)) (2 * m)]
  have hs0 := summable_poly_exp_eig hc 0
  have hs1 := summable_poly_exp_eig hc (2 * m)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((hs0.add hs1).mul_left ((600 : ℝ) ^ m))
  intro k
  calc ‖flatLinear k‖ ^ m * Real.exp (-c * eig k)
      ≤ (600 : ℝ) ^ m * (1 + (|k| : ℝ) ^ (2 * m)) * Real.exp (-c * eig k) :=
        mul_le_mul_of_nonneg_right (hpow k) (Real.exp_nonneg _)
    _ = (600 : ℝ) ^ m *
          ((|k| : ℝ) ^ 0 * Real.exp (-c * eig k) +
            (|k| : ℝ) ^ (2 * m) * Real.exp (-c * eig k)) := by
        simp [pow_zero]; ring

private lemma iteratedFDeriv_flatTerm (m : ℕ) (k : ℤ) (p : ℝ × (ℝ × ℝ)) :
    ‖iteratedFDeriv ℝ m (flatTerm k) p‖ ≤ ‖flatLinear k‖ ^ m * Real.exp (-p.1 * eig k) := by
  let E := ℝ × (ℝ × ℝ)
  have hgen : ∀ j : ℕ, ∃ M : E[×j]→L[ℝ] ℂ,
      ‖M‖ ≤ ‖flatLinear k‖ ^ j ∧
      ∀ q : E, iteratedFDeriv ℝ j (flatTerm k) q = flatTerm k q • M := by
    intro j
    induction j with
    | zero =>
      refine ⟨ContinuousMultilinearMap.uncurry0 ℝ E (1 : ℂ), by simp, fun q => ?_⟩
      ext v
      simp [iteratedFDeriv_zero_apply]
    | succ j ih =>
      rcases ih with ⟨M, hMnorm, hMeq⟩
      let M' : E →L[ℝ] (E[×j]→L[ℝ] ℂ) := (flatLinear k).smulRight M
      let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) ℂ).symm
      let N : E[×(j + 1)]→L[ℝ] ℂ := iso M'
      refine ⟨N, ?_, fun q => ?_⟩
      · rw [iso.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        change ‖flatLinear k v • M‖ ≤ ‖flatLinear k‖ ^ (j + 1) * ‖v‖
        rw [norm_smul, pow_succ]
        calc ‖flatLinear k v‖ * ‖M‖
            ≤ (‖flatLinear k‖ * ‖v‖) * ‖flatLinear k‖ ^ j :=
              mul_le_mul ((flatLinear k).le_opNorm v) hMnorm (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖flatLinear k‖ ^ j * ‖flatLinear k‖ * ‖v‖ := by ring
      · have hexp : HasFDerivAt (flatTerm k)
            (flatTerm k q • flatLinear k) q := by
          have h1 := (Complex.hasDerivAt_exp (flatLinear k q)).comp_hasFDerivAt q
            (flatLinear k).hasFDerivAt
          have hfn : (Complex.exp ∘ ⇑(flatLinear k)) = flatTerm k :=
            funext fun r => (flatTerm_eq k r).symm
          rw [← flatTerm_eq k q] at *
          exact hfn ▸ h1
        have hfd : HasFDerivAt (fun r : E => flatTerm k r • M) (flatTerm k q • M') q := by
          refine (hexp.smul_const M).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun mvec => ?_
          simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, M']
          ring
        rw [iteratedFDeriv_succ_eq_comp_left]
        simp only [Function.comp_apply, funext hMeq, hfd.fderiv]
        rfl
  rcases hgen m with ⟨M, hMnorm, hMeq⟩
  rw [hMeq p, norm_smul, norm_flatTerm, mul_comm]
  exact mul_le_mul_of_nonneg_right hMnorm (Real.exp_nonneg _)

private lemma contDiff_flatKernel {c : ℝ} (hc : 0 < c) :
    ContDiffOn ℝ SmoothOrder (fun p : ℝ × (ℝ × ℝ) => ∑' k : ℤ, flatTerm k p)
      { p : ℝ × (ℝ × ℝ) | c < p.1 } := by
  let E := ℝ × (ℝ × ℝ)
  let U : Set E := { p : E | c < p.1 }
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hpre : IsPreconnected U :=
    (convex_halfSpace_gt (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).isLinear c).isPreconnected
  have hterm_cd : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (flatTerm k) := fun k => by
    have heq : flatTerm k = fun p => Complex.exp (flatLinear k p) := funext (flatTerm_eq k)
    rw [heq]
    exact Complex.contDiff_exp.comp (flatLinear k).contDiff
  have hbd : ∀ (m : ℕ) (k : ℤ), ∀ q ∈ U,
      ‖iteratedFDeriv ℝ m (flatTerm k) q‖ ≤ ‖flatLinear k‖ ^ m * Real.exp (-c * eig k) := by
    intro m k q (hq : c < q.1)
    refine le_trans (iteratedFDeriv_flatTerm m k q) ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [eig_nonneg k])) (by positivity)
  have hstep : ∀ (m : ℕ),
      (∀ p ∈ U, HasFDerivAt (fun q => ∑' k : ℤ, iteratedFDeriv ℝ m (flatTerm k) q)
        (∑' k : ℤ, fderiv ℝ (iteratedFDeriv ℝ m (flatTerm k)) p) p) ∧
      ContinuousOn (fun q => ∑' k : ℤ, iteratedFDeriv ℝ m (flatTerm k) q) U := by
    intro m
    refine ⟨fun p hp => ?_, ?_⟩
    · refine hasFDerivAt_tsum_of_isPreconnected (summable_flatLinear_pow_exp hc (m + 1))
        hopen hpre (fun k q _ => ?_) (fun k q hq => ?_) hp
        (Summable.of_norm_bounded (summable_flatLinear_pow_exp hc m) fun k => hbd m k p hp) hp
      · exact ((hterm_cd k).differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))).differentiableAt.hasFDerivAt
      · have hnorm_eq : ‖fderiv ℝ (iteratedFDeriv ℝ m (flatTerm k)) q‖ =
            ‖iteratedFDeriv ℝ (m + 1) (flatTerm k) q‖ := by
          rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
            LinearIsometryEquiv.norm_map]
        rw [hnorm_eq]
        exact hbd (m + 1) k q hq
    · exact continuousOn_tsum
        (fun k => ((hterm_cd k).continuous_iteratedFDeriv
          (WithTop.coe_le_coe.mpr le_top)).continuousOn)
        (summable_flatLinear_pow_exp hc m) (fun k q hq => hbd m k q hq)
  have hcd_m : ∀ (k_ord m : ℕ),
      ContDiffOn ℝ (k_ord : ℕ∞)
        (fun q : E => ∑' k : ℤ, iteratedFDeriv ℝ m (flatTerm k) q) U := by
    intro k_ord
    induction k_ord with
    | zero =>
      intro m
      exact contDiffOn_zero.mpr (hstep m).2
    | succ k_ord ih =>
      intro m
      have hcast : (((k_ord + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((k_ord : ℕ∞) : WithTop ℕ∞) + 1 :=
        rfl
      rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun p hp => ((hstep m).1 p hp).differentiableAt.differentiableWithinAt,
        ?_, ?_⟩
      · simp
      let isoLI := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℂ
      let isoCLM : (E[×(m + 1)]→L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] (E[×m]→L[ℝ] ℂ)) :=
        isoLI.toContinuousLinearEquiv.toContinuousLinearMap
      have hfeq : ∀ p ∈ U,
          fderiv ℝ (fun q => ∑' k : ℤ, iteratedFDeriv ℝ m (flatTerm k) q) p =
            isoCLM (∑' k : ℤ, iteratedFDeriv ℝ (m + 1) (flatTerm k) p) := by
        intro p hp
        rw [((hstep m).1 p hp).fderiv]
        have hs : Summable (fun k : ℤ => iteratedFDeriv ℝ (m + 1) (flatTerm k) p) :=
          Summable.of_norm_bounded (summable_flatLinear_pow_exp hc (m + 1))
            fun k => hbd (m + 1) k p hp
        rw [isoCLM.map_tsum hs]
        refine tsum_congr fun k => ?_
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
        exact (isoLI.apply_symm_apply _).symm
      have hiso_cd : ContDiff ℝ (k_ord : ℕ∞) (fun A : E [×m + 1]→L[ℝ] ℂ => isoCLM A) :=
        IsBoundedLinearMap.contDiff
          { map_add := isoCLM.map_add
            map_smul := isoCLM.map_smul
            bound := ⟨1, one_pos, fun A => by rw [one_mul]; exact (isoLI.norm_map A).le⟩ }
      exact (hiso_cd.comp_contDiffOn (ih (m + 1))).congr hfeq
  have hzero : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : E => ∑' k : ℤ, iteratedFDeriv ℝ 0 (flatTerm k) q) U :=
    contDiffOn_infty.mpr fun k_ord => hcd_m k_ord 0
  let unz := (continuousMultilinearCurryFin0 ℝ E ℂ).toContinuousLinearEquiv
  refine (unz.contDiff.comp_contDiffOn hzero).congr fun p hp => ?_
  have hs : Summable (fun k : ℤ => iteratedFDeriv ℝ 0 (flatTerm k) p) :=
    Summable.of_norm_bounded (summable_flatLinear_pow_exp hc 0) fun k => hbd 0 k p hp
  change ∑' k : ℤ, flatTerm k p =
    unz.toContinuousLinearMap (∑' k : ℤ, iteratedFDeriv ℝ 0 (flatTerm k) p)
  rw [unz.toContinuousLinearMap.map_tsum hs]
  rfl

private lemma kernelTerm_coe (k : ℤ) (t r₁ r₂ : ℝ) :
    kernelTerm k t (r₁ : S1) (r₂ : S1) = flatTerm k (t, (r₁, r₂)) := by
  have hsub : ((r₂ : S1) - (r₁ : S1)) = ((r₂ - r₁ : ℝ) : S1) := rfl
  rw [kernelTerm, hsub, fourier_coe_apply, flatTerm, Complex.exp_add, Complex.ofReal_exp]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, div_one,
    Complex.ofReal_sub]

private lemma circle_isSmoothHeatKernel :
    IsSmoothHeatKernel 1 S1 AddCircle.haarAddCircle circleSemigroup circleHeatKernel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have ht0 : 0 < p.1 := hp.1
    let c : ℝ := p.1 / 2
    have hc : 0 < c := half_pos ht0
    let x₀ : S1 := p.2.1
    let y₀ : S1 := p.2.2
    let c₁ : ℝ := Quotient.out x₀
    let c₂ : ℝ := Quotient.out y₀
    have hflat := contDiff_flatKernel hc
    let U : Set (ℝ × S1 × S1) :=
      Set.Ioi c ×ˢ ((chartAt E1 x₀).source ×ˢ (chartAt E1 y₀).source)
    have hUopen : IsOpen U :=
      isOpen_Ioi.prod ((chartAt E1 x₀).open_source.prod (chartAt E1 y₀).open_source)
    have hcp : c < p.1 := half_lt_self ht0
    have hpU : p ∈ U := ⟨hcp, mem_chart_source E1 x₀, mem_chart_source E1 y₀⟩
    have hsmooth_pt : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℂ) SmoothOrder
        (fun q : ℝ × S1 × S1 => circleHeatKernel q.1 q.2.1 q.2.2) p := by
      have hch1 : ContMDiffAt (𝓡 1) (𝓡 1) SmoothOrder (chartAt E1 x₀) x₀ :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_source E1 x₀)
      have hch2 : ContMDiffAt (𝓡 1) (𝓡 1) SmoothOrder (chartAt E1 y₀) y₀ :=
        contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source E1 y₀)
      let liftMap : ℝ × S1 × S1 → ℝ × (ℝ × ℝ) := fun q =>
        (q.1, (c₁ + (chartAt E1 x₀ q.2.1) 0, c₂ + (chartAt E1 y₀ q.2.2) 0))
      have hproj_md : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) SmoothOrder (fun u : E1 => u 0) :=
        (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff.contMDiff
      have hlift1 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) SmoothOrder
          (fun q : ℝ × S1 × S1 => c₁ + (chartAt E1 x₀ q.2.1) 0) p :=
        contMDiffAt_const.add
          (hproj_md.contMDiffAt.comp p (hch1.comp p (contMDiff_fst.comp contMDiff_snd).contMDiffAt))
      have hlift2 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) SmoothOrder
          (fun q : ℝ × S1 × S1 => c₂ + (chartAt E1 y₀ q.2.2) 0) p :=
        contMDiffAt_const.add
          (hproj_md.contMDiffAt.comp p (hch2.comp p (contMDiff_snd.comp contMDiff_snd).contMDiffAt))
      have hlift_md : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1)))
          𝓘(ℝ, ℝ × (ℝ × ℝ)) SmoothOrder liftMap p :=
        contMDiff_fst.contMDiffAt.prodMk_space (hlift1.prodMk_space hlift2)
      have hflat_at : ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℂ) SmoothOrder
          (fun r : ℝ × (ℝ × ℝ) => ∑' k : ℤ, flatTerm k r) (liftMap p) :=
        (hflat.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
          hcp)).contMDiffAt
      refine (hflat_at.comp p hlift_md).congr_of_eventuallyEq ?_
      filter_upwards [hUopen.mem_nhds hpU] with q hq
      have hqt : 0 < q.1 := lt_trans hc hq.1
      have hqx : ((c₁ + (chartAt E1 x₀ q.2.1) 0 : ℝ) : S1) = q.2.1 :=
        (chartAt E1 x₀).left_inv hq.2.1
      have hqy : ((c₂ + (chartAt E1 y₀ q.2.2) 0 : ℝ) : S1) = q.2.2 :=
        (chartAt E1 y₀).left_inv hq.2.2
      simp only [circleHeatKernel, if_pos hqt, liftMap]
      congr 1; ext k
      conv_lhs => rw [← hqx, ← hqy]
      exact kernelTerm_coe k q.1 _ _
    exact hsmooth_pt.contMDiffWithinAt
  · intro t ht u y
    have hu_int : Integrable (fun x : S1 => (u : S1 → ℂ) x) AddCircle.haarAddCircle :=
      (Lp.memLp u).integrable one_le_two
    have hcont : Continuous (fun x : S1 => circleHeatKernel t x y) := by
      simp only [circleHeatKernel, if_pos ht]
      refine continuous_tsum (fun k => ?_) (summable_exp_eig ht)
        (fun k x => le_of_eq (norm_kernelTerm k t x y))
      exact continuous_const.mul
        ((@fourier 1 k).continuous.comp (continuous_const.sub continuous_id))
    have hbdd : ∃ C : ℝ, ∀ x : S1, ‖circleHeatKernel t x y‖ ≤ C := by
      rcases isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn with ⟨C, hC⟩
      exact ⟨C, fun x => hC x (Set.mem_univ x)⟩
    rcases hbdd with ⟨C, hC⟩
    exact hu_int.bdd_mul hcont.aestronglyMeasurable (Eventually.of_forall hC)
  · intro t ht u
    have hu_int : Integrable (fun x : S1 => (u : S1 → ℂ) x) AddCircle.haarAddCircle :=
      (Lp.memLp u).integrable one_le_two
    let gFun : S1 → ℂ := fun y =>
      ∑' k : ℤ, ((Real.exp (-t * eig k) : ℂ) * coeff u k) * @fourier 1 k y
    have hsum_cg : Summable (fun k : ℤ => Real.exp (-t * eig k) * ‖u‖) :=
      (summable_exp_eig ht).mul_right ‖u‖
    have hcoeff_le : ∀ k : ℤ, ‖coeff u k‖ ≤ ‖u‖ := by
      intro k
      calc ‖coeff u k‖ ≤ ‖eBasis k‖ * ‖u‖ := norm_inner_le_norm _ _
        _ = ‖u‖ := by rw [eBasis.orthonormal.1 k, one_mul]
    have hg_cont : Continuous gFun := by
      refine continuous_tsum
        (fun k => continuous_const.mul (@fourier 1 k).continuous) hsum_cg ?_
      intro k y
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
        fourier_apply, Circle.norm_coe, mul_one]
      exact mul_le_mul_of_nonneg_left (hcoeff_le k) (Real.exp_nonneg _)
    have hint_eq : ∀ y : S1,
        (∫ x : S1, circleHeatKernel t x y * (u : S1 → ℂ) x ∂AddCircle.haarAddCircle) =
          gFun y := by
      intro y
      simp only [circleHeatKernel, if_pos ht]
      have hmul : ∀ x : S1, (∑' k : ℤ, kernelTerm k t x y) * (u : S1 → ℂ) x =
          ∑' k : ℤ, kernelTerm k t x y * (u : S1 → ℂ) x :=
        fun x => ((summable_kernelTerm ht x y).tsum_mul_right _).symm
      simp_rw [hmul]
      have hf_meas : ∀ k : ℤ, AEStronglyMeasurable
          (fun x : S1 => kernelTerm k t x y * (u : S1 → ℂ) x) AddCircle.haarAddCircle :=
        fun k => (continuous_const.mul
          ((@fourier 1 k).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          hu_int.aestronglyMeasurable
      have hnorm_sum : ∑' k : ℤ,
          ∫⁻ x : S1, ‖kernelTerm k t x y * (u : S1 → ℂ) x‖ₑ
            ∂AddCircle.haarAddCircle ≠ (⊤ : ℝ≥0∞) := by
        have hle : ∀ k : ℤ,
            ∫⁻ x : S1, ‖kernelTerm k t x y * (u : S1 → ℂ) x‖ₑ ∂AddCircle.haarAddCircle =
              ENNReal.ofReal (Real.exp (-t * eig k)) *
                ∫⁻ x : S1, ‖(u : S1 → ℂ) x‖ₑ ∂AddCircle.haarAddCircle := by
          intro k
          have hp : ∀ x : S1, ‖kernelTerm k t x y * (u : S1 → ℂ) x‖ₑ =
              ENNReal.ofReal (Real.exp (-t * eig k)) * ‖(u : S1 → ℂ) x‖ₑ := by
            intro x
            rw [enorm_mul, ← ofReal_norm (kernelTerm k t x y), norm_kernelTerm]
          simp_rw [hp]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [hle, ENNReal.tsum_mul_right]
        refine ENNReal.mul_ne_top ?_ hu_int.2.ne
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) (summable_exp_eig ht)]
        exact ENNReal.ofReal_ne_top
      rw [integral_tsum hf_meas hnorm_sum]
      congr 1; ext k
      have hsplit : ∀ x : S1, kernelTerm k t x y * (u : S1 → ℂ) x =
          ((Real.exp (-t * eig k) : ℂ) * @fourier 1 k y) *
            (star (@fourier 1 k x) * (u : S1 → ℂ) x) := by
        intro x
        simp only [kernelTerm]
        have hfsub : @fourier 1 k (y - x) = @fourier 1 k y * star (@fourier 1 k x) := by
          have h1 : @fourier 1 k (y + -x) = @fourier 1 k y * @fourier 1 k (-x) := by
            simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
          have h2 : @fourier 1 k (-x) = star (@fourier 1 k x) := by
            simp only [fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
              Complex.star_def]
          rw [sub_eq_add_neg, h1, h2]
        rw [hfsub]; ring
      simp_rw [hsplit]
      rw [integral_const_mul]
      have hcu : ∫ x : S1, star (@fourier 1 k x) * (u : S1 → ℂ) x ∂AddCircle.haarAddCircle =
          coeff u k := by
        rw [coeff, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(fourier_represents_eBasis k).2] with x hx
        simp [RCLike.inner_apply, hx, mul_comm]
      rw [hcu]; ring
    simp_rw [hint_eq]
    let gLp : H := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ⟨gFun, hg_cont⟩
    have hgae : (gLp : S1 → ℂ) =ᵐ[AddCircle.haarAddCircle] gFun :=
      ContinuousMap.coeFn_toLp AddCircle.haarAddCircle ⟨gFun, hg_cont⟩
    have heq_Lp : circleSemigroup t u = gLp := by
      apply ext_of_coeff; intro m
      rw [coeff_circleSemigroup ht.le]
      have hcg : coeff gLp m =
          ∫ y : S1, star (@fourier 1 m y) * gFun y ∂AddCircle.haarAddCircle := by
        rw [coeff, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(fourier_represents_eBasis m).2, hgae] with y hy1 hy2
        simp [RCLike.inner_apply, hy1, hy2, mul_comm]
      rw [hcg]
      have hsum_y : ∀ y : S1, star (@fourier 1 m y) * gFun y =
          ∑' k : ℤ, ((Real.exp (-t * eig k) : ℂ) * coeff u k) *
            (star (@fourier 1 m y) * @fourier 1 k y) := by
        intro y
        have hs : Summable (fun k : ℤ =>
            ((Real.exp (-t * eig k) : ℂ) * coeff u k) * @fourier 1 k y) :=
          Summable.of_norm_bounded hsum_cg fun k => by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
              fourier_apply, Circle.norm_coe, mul_one]
            exact mul_le_mul_of_nonneg_left (hcoeff_le k) (Real.exp_nonneg _)
        dsimp only [gFun]
        rw [← hs.tsum_mul_left]
        congr 1; ext k; ring
      simp_rw [hsum_y]
      have hmeas : ∀ k : ℤ, AEStronglyMeasurable
          (fun y : S1 => ((Real.exp (-t * eig k) : ℂ) * coeff u k) *
            (star (@fourier 1 m y) * @fourier 1 k y)) AddCircle.haarAddCircle :=
        fun k => (continuous_const.mul
          ((continuous_star.comp (@fourier 1 m).continuous).mul
            (@fourier 1 k).continuous)).aestronglyMeasurable
      have hfin : ∑' k : ℤ, ∫⁻ y : S1,
          ‖((Real.exp (-t * eig k) : ℂ) * coeff u k) *
            (star (@fourier 1 m y) * @fourier 1 k y)‖ₑ ∂AddCircle.haarAddCircle ≠ (⊤ : ℝ≥0∞) := by
        have hle : ∑' k : ℤ, ∫⁻ y : S1,
            ‖((Real.exp (-t * eig k) : ℂ) * coeff u k) *
              (star (@fourier 1 m y) * @fourier 1 k y)‖ₑ ∂AddCircle.haarAddCircle ≤
            ∑' k : ℤ, ENNReal.ofReal (Real.exp (-t * eig k) * ‖u‖) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hpt : ∀ y : S1,
              ‖((Real.exp (-t * eig k) : ℂ) * coeff u k) *
                (star (@fourier 1 m y) * @fourier 1 k y)‖ₑ ≤
                ENNReal.ofReal (Real.exp (-t * eig k) * ‖u‖) := by
            intro y
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            rw [norm_mul, norm_mul, norm_mul, norm_star,
              Complex.norm_of_nonneg (Real.exp_nonneg _),
              fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe]
            simpa using mul_le_mul_of_nonneg_left (hcoeff_le k) (Real.exp_nonneg _)
          calc ∫⁻ y : S1, _ ∂AddCircle.haarAddCircle
              ≤ ∫⁻ _y : S1, ENNReal.ofReal (Real.exp (-t * eig k) * ‖u‖)
                  ∂AddCircle.haarAddCircle := lintegral_mono hpt
            _ = ENNReal.ofReal (Real.exp (-t * eig k) * ‖u‖) := by simp
        refine ne_top_of_le_ne_top ?_ hle
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hsum_cg]
        exact ENNReal.ofReal_ne_top
      rw [integral_tsum hmeas hfin, tsum_eq_single m]
      · rw [integral_const_mul]
        have horth : ∫ y : S1, star (@fourier 1 m y) * @fourier 1 m y ∂AddCircle.haarAddCircle =
            inner ℂ (eBasis m) (eBasis m) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(fourier_represents_eBasis m).2] with y hy
          rw [RCLike.inner_apply, hy, Complex.star_def, mul_comm]
        rw [horth, orthonormal_iff_ite.mp eBasis.orthonormal m m, if_pos rfl, mul_one]
      · intro k hkm
        rw [integral_const_mul]
        have horth : ∫ y : S1, star (@fourier 1 m y) * @fourier 1 k y ∂AddCircle.haarAddCircle =
            inner ℂ (eBasis m) (eBasis k) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(fourier_represents_eBasis m).2, (fourier_represents_eBasis k).2]
            with y hy1 hy2
          simp [RCLike.inner_apply, hy1, hy2, mul_comm]
        rw [horth, orthonormal_iff_ite.mp eBasis.orthonormal m k, if_neg hkm.symm, mul_zero]
    rw [heq_Lp]
    exact hgae

private lemma circleHeatKernel_antipodal_zero (t : ℝ) (ht : 0 < t) :
    circleHeatKernel t ((0 : ℝ) : S1) ((1 / 2 : ℝ) : S1) = 0 := by
  rw [circleHeatKernel, if_pos ht]
  let f : ℤ → ℂ := fun k => kernelTerm k t ((0 : ℝ) : S1) ((1 / 2 : ℝ) : S1)
  change (∑' k : ℤ, f k) = 0
  have heig_sym : ∀ k : ℤ, eig (-1 - k) = eig k := by
    intro k
    simp only [eig, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  have hfourier_half : ∀ k : ℤ,
      @fourier 1 k (((1 / 2 : ℝ) : S1) - ((0 : ℝ) : S1)) = (-1 : ℂ) ^ k := by
    intro k
    have hsub : (((1 / 2 : ℝ) : S1) - ((0 : ℝ) : S1)) = ((1 / 2 : ℝ) : S1) := by
      change (((1 / 2 - 0 : ℝ) : S1)) = ((1 / 2 : ℝ) : S1); norm_num
    rw [hsub, fourier_coe_apply]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, div_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (1 / 2) =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hanti : ∀ k : ℤ, f (-1 - k) = -f k := by
    intro k
    simp only [f, kernelTerm, heig_sym k, hfourier_half]
    have hpow : (-1 : ℂ) ^ (-1 - k) = -((-1 : ℂ) ^ k) := by
      have hne : (-1 : ℂ) ≠ 0 := by norm_num
      rw [sub_eq_add_neg, zpow_add₀ hne, show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
      have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
        rw [← zpow_neg]
        have h2 : (-1 : ℂ) ^ (-k - k) = 1 := by
          have hev : -k - k = 2 * (-k) := by ring
          rw [hev, zpow_mul]
          norm_num
        have hmul : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ (-k - k) * (-1 : ℂ) ^ k := by
          rw [← zpow_add₀ hne]; congr 1; ring
        rw [hmul, h2, one_mul]
      rw [zpow_neg, hinv]; ring
    rw [hpow, mul_neg]
  let σ : ℤ ≃ ℤ := Equiv.subLeft (-1 : ℤ)
  have hsum_eq : (∑' k : ℤ, f k) = -(∑' k : ℤ, f k) := by
    conv_lhs => rw [← σ.tsum_eq f]
    simp only [σ, Equiv.subLeft_apply, hanti, tsum_neg]
  have h2 : (2 : ℂ) * (∑' k : ℤ, f k) = 0 := by
    calc (2 : ℂ) * (∑' k : ℤ, f k) = (∑' k : ℤ, f k) + (∑' k : ℤ, f k) := two_mul _
      _ = -(∑' k : ℤ, f k) + (∑' k : ℤ, f k) := by conv_lhs => enter [1]; rw [hsum_eq]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable instance instRiemannianBundleS1 :
    Bundle.RiemannianBundle (TangentSpace (𝓡 1) : S1 → Type) :=
  { g := circleMetric.toRiemannianMetric }

private instance instIsManifoldOneS1 : IsManifold (𝓡 1) 1 S1 :=
  IsManifold.of_le (n := SmoothOrder) (by simp [SmoothOrder])

private instance instIsContinuousRiemannianBundleS1 :
    IsContinuousRiemannianBundle E1 (TangentSpace (𝓡 1) : S1 → Type) :=
  ⟨⟨circleMetric.inner, circleMetric.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

private theorem solution : type_of% @OMA.S_mo_323723.main := by
  let em : EMetricSpace S1 := EMetricSpace.ofRiemannianMetric (𝓡 1) S1
  have hriem : @IsRiemannianWith 1 S1 em instChartedSpaceS1 instIsManifoldS1 circleMetric :=
    ⟨fun _ _ => rfl⟩
  refine ⟨1, Nat.one_pos, S1, em, inferInstance, inferInstance, inferInstance,
    instChartedSpaceS1, instIsManifoldS1, inferInstance, inferInstance,
    circleMetric, hriem, AddCircle.haarAddCircle, inferInstance,
    circleForm, circleLaplacian, circleFormDom, circleQForm, circleOpDom, circleOp,
    circleSemigroup, circleHeatKernel, 1, ((0 : ℝ) : S1), ((1 / 2 : ℝ) : S1),
    circle_isRiemannianVolume, circle_isImaginaryOneForm, circle_isConnectionLaplacian,
    circle_isFriedrichsExtension, circle_isHeatSemigroup, circle_isSmoothHeatKernel,
    one_pos, circleHeatKernel_antipodal_zero 1 one_pos⟩

end MO323723Proof

theorem OMA.solution : type_of% @OMA.S_mo_323723.main :=
  MO323723Proof.solution
