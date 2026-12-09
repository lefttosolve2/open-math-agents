import OMAStatements.S_mo_428600
import Mathlib

/-!
# Disproof of MathOverflow 428600

We disprove the uniform existence of `δ > 0` for `ε`-almost Riemannian proper submersions
between compact connected flat smooth Riemannian manifolds for every `ε ∈ (0, 1/100)`.

Fix the flat unit circle `N = AddCircle 1`. Using a smooth compactly supported radial polar twist
diffeomorphism `Φ(r, θ) = (r, θ + h(log r))` on `ℝ²` with `|h'| ≤ ε / 2` and `h(T) = π / 2`,
rescaling by `λ → 0` embeds `Φ_λ` inside a fundamental domain of the flat 2-torus
`M_λ = AddCircle 1 × AddCircle (4 λ R₁)`. The map `f_λ = pr₁ ∘ Ψ_λ : M_λ → N` is a smooth proper
`ε`-almost Riemannian submersion with connected `S¹` fibers. The horizontal segment
`γ_λ(t) = (t, 0)` on `[0, λ e^T]` is a unit-speed global shortest path in `M_λ` with distinct
endpoints in `f_λ⁻¹(0)`, exact initial orthogonality `α = π / 2` to the fiber, and image
`f_λ(γ_λ([0, λ e^T]))` contained in the `(λ e^T)`-neighborhood of `0 ∈ N`, which shrinks below
any prescribed `δ > 0` as `λ → 0`.
-/

open Bundle Manifold Set MeasureTheory Filter Bornology
open scoped ContDiff ENNReal Topology

namespace MO428600

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E1 := EuclideanSpace ℝ (Fin 1)

def eProd : (ℝ × ℝ) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }

@[simp] lemma eProd_zero (a b : ℝ) : eProd (a, b) 0 = a := rfl
@[simp] lemma eProd_one (a b : ℝ) : eProd (a, b) 1 = b := rfl
@[simp] lemma eProd_symm_apply (v : E2) : eProd.symm v = (v 0, v 1) := rfl

def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
def proj1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

@[simp] lemma proj0_apply (v : E2) : proj0 v = v 0 := rfl
@[simp] lemma proj1_apply (v : E2) : proj1 v = v 1 := rfl

lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma abs_coord0_le_norm (v : E2) : |v 0| ≤ ‖v‖ := by
  have h := norm_sq_E2 v
  nlinarith [sq_nonneg (v 1), abs_nonneg (v 0), norm_nonneg v, sq_abs (v 0)]

lemma abs_coord1_le_norm (v : E2) : |v 1| ≤ ‖v‖ := by
  have h := norm_sq_E2 v
  nlinarith [sq_nonneg (v 0), abs_nonneg (v 1), norm_nonneg v, sq_abs (v 1)]

def eOne : ℝ ≃L[ℝ] E1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 ![x]
      invFun := fun v ↦ v 0
      map_add' := fun x y ↦ by ext i; fin_cases i; simp
      map_smul' := fun c x ↦ by ext i; fin_cases i; simp
      left_inv := fun x ↦ by simp
      right_inv := fun v ↦ by ext i; fin_cases i; simp }

lemma inner_eOne (x y : ℝ) : inner ℝ (eOne x) (eOne y) = inner ℝ x y := by
  simp [eOne, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma hasFDerivAt_add_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x c : E) :
    HasFDerivAt (fun v : E ↦ v + c) (ContinuousLinearMap.id ℝ E) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).add_const c

def realInnerSL (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

def tsToModel {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
  { toFun := fun v ↦ v
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_id }

def modelToTS {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (x : M) : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  { toFun := fun v ↦ v
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_id }

def flatInnerCLM (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (x : M) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
  realInnerSL E

@[simp] lemma flatInnerCLM_apply (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    flatInnerCLM E x v w = inner ℝ (tsToModel x v) (tsToModel x w) := rfl

/-! ### Section 1: FlatCircle -/

def FlatCircle (p : ℝ) : Type := AddCircle p

namespace FlatCircle

variable (p : ℝ) [hp : Fact (0 < p)]

instance : TopologicalSpace (FlatCircle p) := inferInstanceAs (TopologicalSpace (AddCircle p))
instance : CompactSpace (FlatCircle p) := inferInstanceAs (CompactSpace (AddCircle p))
instance : ConnectedSpace (FlatCircle p) := inferInstanceAs (ConnectedSpace (AddCircle p))
instance : T2Space (FlatCircle p) := inferInstanceAs (T2Space (AddCircle p))
instance : T3Space (FlatCircle p) := inferInstanceAs (T3Space (AddCircle p))

def mk (x : ℝ) : FlatCircle p := (x : AddCircle p)

def chart0 : OpenPartialHomeomorph (FlatCircle p) ℝ :=
  (AddCircle.openPartialHomeomorphCoe p (-p / 2)).symm

def chart1 : OpenPartialHomeomorph (FlatCircle p) ℝ :=
  (AddCircle.openPartialHomeomorphCoe p 0).symm

def cChart (b : Bool) : OpenPartialHomeomorph (FlatCircle p) ℝ :=
  if b then chart1 p else chart0 p

lemma mem_chart0_target_iff (t : ℝ) :
    t ∈ (chart0 p).target ↔ -p / 2 < t ∧ t < -p / 2 + p := Iff.rfl

lemma half_ne_zero : mk p (-p / 2) ≠ mk p 0 := by
  intro h
  have h1 : mk p (-p / 2) = mk p (p / 2) := by
    change ((-p / 2 : ℝ) : AddCircle p) = ((p / 2 : ℝ) : AddCircle p)
    have : (p / 2 : ℝ) = -p / 2 + p := by ring
    rw [this, AddCircle.coe_add_period]
  rw [h1] at h
  have hmem : p / 2 ∈ Ico (0 : ℝ) p := ⟨by linarith [hp.out], by linarith [hp.out]⟩
  have h0 : p / 2 = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h
  linarith [hp.out]

instance : ChartedSpace ℝ (FlatCircle p) where
  atlas := {chart0 p, chart1 p}
  chartAt x := by classical exact if x = mk p (-p / 2) then chart1 p else chart0 p
  mem_chart_source x := by
    classical
    by_cases hx : x = mk p (-p / 2)
    · simp only [hx, ↓reduceIte, chart1, OpenPartialHomeomorph.symm_source,
        AddCircle.openPartialHomeomorphCoe_target]
      exact half_ne_zero p
    · simp only [hx, ↓reduceIte, chart0, OpenPartialHomeomorph.symm_source,
        AddCircle.openPartialHomeomorphCoe_target]
      exact hx
  chart_mem_atlas x := by
    classical
    by_cases hx : x = mk p (-p / 2) <;> simp [hx]

lemma chart0_apply_mk {t : ℝ} (ht : t ∈ Ico (-p / 2) (-p / 2 + p)) :
    chart0 p (mk p t) = t := by
  change (AddCircle.equivIco p (-p / 2) (t : AddCircle p) : ℝ) = t
  exact AddCircle.equivIco_coe_of_mem ht

lemma chart1_apply_mk {t : ℝ} (ht : t ∈ Ico 0 (0 + p)) :
    chart1 p (mk p t) = t := by
  change (AddCircle.equivIco p 0 (t : AddCircle p) : ℝ) = t
  exact AddCircle.equivIco_coe_of_mem ht

lemma chart_symm_eq_mk {e : OpenPartialHomeomorph (FlatCircle p) ℝ}
    (he : e ∈ atlas ℝ (FlatCircle p)) (t : ℝ) : e.symm t = mk p t := by
  rcases he with rfl | rfl <;> rfl

lemma cChart_mem_atlas (b : Bool) : cChart p b ∈ atlas ℝ (FlatCircle p) := by
  change cChart p b ∈ ({chart0 p, chart1 p} : Set _)
  cases b <;> simp [cChart]

lemma chartAt_eq_cChart (x : FlatCircle p) :
    chartAt ℝ x = cChart p (by classical exact decide (x = mk p (-p / 2))) := by
  classical
  change (if x = mk p (-p / 2) then chart1 p else chart0 p) = _
  by_cases hx : x = mk p (-p / 2) <;> simp [cChart, hx]

lemma trans_eventuallyEq_add {e₁ e₂ : OpenPartialHomeomorph (FlatCircle p) ℝ}
    (he₁ : e₁ ∈ atlas ℝ (FlatCircle p)) (he₂ : e₂ ∈ atlas ℝ (FlatCircle p))
    {t₀ : ℝ} (ht₀ : t₀ ∈ (e₁.symm.trans e₂).source) :
    ∃ c : ℝ, (e₁.symm.trans e₂) =ᶠ[𝓝 t₀] fun t ↦ t + c := by
  have hp0 : 0 < p := hp.out
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · refine ⟨0, ?_⟩
    filter_upwards [((chart0 p).open_target).mem_nhds ht₀.1] with t ht
    simp only [OpenPartialHomeomorph.trans_apply, (chart0 p).right_inv ht, add_zero]
  · have h1 : t₀ ∈ Ioo (-p / 2) (-p / 2 + p) := ht₀.1
    have h2 : mk p t₀ ≠ mk p 0 := ht₀.2
    have hne : t₀ ≠ 0 := fun hz ↦ h2 (by subst hz; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨p, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h1.1, hlt⟩] with t ht
      change chart1 p (mk p t) = t + p
      have hmk : mk p t = mk p (t + p) := (AddCircle.coe_add_period p t).symm
      rw [hmk, chart1_apply_mk p ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, h1.2⟩] with t ht
      change chart1 p (mk p t) = t + 0
      rw [add_zero, chart1_apply_mk p ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · have h1 : t₀ ∈ Ioo 0 (0 + p) := ht₀.1
    have h2 : mk p t₀ ≠ mk p (-p / 2) := ht₀.2
    have hne : t₀ ≠ p / 2 := by
      intro hz; subst hz; apply h2
      change ((p / 2 : ℝ) : AddCircle p) = ((-p / 2 : ℝ) : AddCircle p)
      have : (p / 2 : ℝ) = -p / 2 + p := by ring
      rw [this, AddCircle.coe_add_period]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h1.1, hlt⟩] with t ht
      change chart0 p (mk p t) = t + 0
      rw [add_zero, chart0_apply_mk p ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    · refine ⟨-p, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt, h1.2⟩] with t ht
      change chart0 p (mk p t) = t + -p
      have hmk : mk p t = mk p (t + -p) := by
        change (t : AddCircle p) = ((t + -p : ℝ) : AddCircle p)
        have : t = t + -p + p := by ring
        conv_lhs => rw [this]
        exact AddCircle.coe_add_period p (t + -p)
      rw [hmk, chart0_apply_mk p ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · refine ⟨0, ?_⟩
    filter_upwards [((chart1 p).open_target).mem_nhds ht₀.1] with t ht
    simp only [OpenPartialHomeomorph.trans_apply, (chart1 p).right_inv ht, add_zero]

instance : HasGroupoid (FlatCircle p) (contDiffGroupoid ∞ 𝓘(ℝ, ℝ)) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ⟨?_, ?_⟩⟩
  · intro t ht
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p he₁ he₂ ht.1
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt
  · intro t ht
    have ht' : t ∈ (e₂.symm.trans e₁).source := ht.1
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p he₂ he₁ ht'
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

instance : IsManifold 𝓘(ℝ, ℝ) ∞ (FlatCircle p) := {}

lemma fderiv_trans_eq_id {e₁ e₂ : OpenPartialHomeomorph (FlatCircle p) ℝ}
    (he₁ : e₁ ∈ atlas ℝ (FlatCircle p)) (he₂ : e₂ ∈ atlas ℝ (FlatCircle p))
    {t₀ : ℝ} (ht₀ : t₀ ∈ (e₁.symm.trans e₂).source) :
    fderiv ℝ (e₁.symm.trans e₂) t₀ = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨c, hc⟩ := trans_eventuallyEq_add p he₁ he₂ ht₀
  rw [hc.fderiv_eq]
  exact (hasFDerivAt_add_const t₀ c).fderiv

lemma symmL_trivializationAt_apply {x y : FlatCircle p} (hy : y ∈ (chartAt ℝ x).source) (v : ℝ) :
    tsToModel y ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).symmL ℝ y v) = v := by
  have hy2 : y ∈ (chartAt ℝ y).source := mem_chart_source ℝ y
  have htr : chartAt ℝ y y ∈ ((chartAt ℝ y).symm.trans (chartAt ℝ x)).source :=
    ⟨(chartAt ℝ y).map_source hy2, by simpa [(chartAt ℝ y).left_inv hy2] using hy⟩
  have hfd := fderiv_trans_eq_id p (chart_mem_atlas ℝ y) (chart_mem_atlas ℝ x) htr
  set w := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).symmL ℝ y v
  have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x ⟨y, w⟩).2 = tsToModel y w := by
    change fderivWithin ℝ (chartAt ℝ x ∘ (chartAt ℝ y).symm) (range (𝓘(ℝ, ℝ)))
      (chartAt ℝ y y) (tsToModel y w) = tsToModel y w
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (tsToModel y w)) hfd
  have h2 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x ⟨y, w⟩).2 = v := by
    have hyb : y ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).baseSet := hy
    have hw : w = (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).symm y v :=
      Trivialization.symmL_apply _ hyb v
    rw [hw, (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).apply_mk_symm hyb]
  exact h1.symm.trans h2

def flatMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun (x : FlatCircle p) ↦ TangentSpace 𝓘(ℝ, ℝ) x) where
  inner x := flatInnerCLM ℝ x
  symm _ v w := by
    rw [flatInnerCLM_apply, flatInnerCLM_apply]
    exact (real_inner_comm (tsToModel _ v) (tsToModel _ w)).symm
  pos _ v hv := by
    rw [flatInnerCLM_apply]
    exact real_inner_self_pos.2 hv
  isVonNBounded _ := by
    have : Metric.ball (0 : ℝ) 1 = {v : ℝ | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner, mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = √1 by simp]
      rw [Real.sqrt_lt_sqrt_iff real_inner_self_nonneg]
    change IsVonNBounded ℝ {v : ℝ | inner ℝ v v < 1}
    rw [← this]
    exact NormedSpace.isVonNBounded_ball ℝ ℝ 1
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := realInnerSL ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds ℝ x] with y hy
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, realInnerSL]
    have hyb' : y ∈ (trivializationAt (ℝ →L[ℝ] ℝ)
        (fun z : FlatCircle p ↦ TangentSpace 𝓘(ℝ, ℝ) z →L[ℝ] ℝ) x).baseSet := ⟨hy, mem_univ _⟩
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_def_of_mem _ hyb']
    change ((trivializationAt (ℝ →L[ℝ] ℝ)
        (fun z : FlatCircle p ↦ TangentSpace 𝓘(ℝ, ℝ) z →L[ℝ] ℝ) x)
        ⟨y, flatInnerCLM ℝ y
          ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x).symmL ℝ y v)⟩).2 w = innerSL ℝ v w
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      flatInnerCLM_apply]
    rw [symmL_trivializationAt_apply p hy v, symmL_trivializationAt_apply p hy w]
    rw [Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_mem _ (mem_univ y)]
    rfl

instance : RiemannianBundle (fun (x : FlatCircle p) ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  ⟨(flatMetric p).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
    (fun (x : FlatCircle p) ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  inferInstance

instance : IsContinuousRiemannianBundle ℝ
    (fun (x : FlatCircle p) ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
  ⟨(flatMetric p).inner, (flatMetric p).contMDiff.continuous, fun _ _ _ ↦ rfl⟩

instance : EMetricSpace (FlatCircle p) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ) (FlatCircle p)

instance : IsRiemannianManifold 𝓘(ℝ, ℝ) (FlatCircle p) :=
  ⟨fun _ _ ↦ rfl⟩

lemma inner_tangent (x : FlatCircle p) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
    inner ℝ v w = inner ℝ (tsToModel x v) (tsToModel x w) := rfl

lemma norm_tangent (x : FlatCircle p) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    ‖v‖ = ‖tsToModel x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangent]

lemma mk_chart_eventuallyEq (x : ℝ) :
    ∃ c : ℝ, (chartAt ℝ (mk p x) ∘ mk p) =ᶠ[𝓝 x] fun t ↦ t + c := by
  have hmem := mem_chart_source ℝ (mk p x)
  set e := chartAt ℝ (mk p x)
  have he : e ∈ atlas ℝ (FlatCircle p) := chart_mem_atlas ℝ (mk p x)
  set t₀ := e (mk p x)
  have ht₀ : t₀ ∈ e.target := e.map_source hmem
  have hmk : mk p t₀ = mk p x := by
    rw [← chart_symm_eq_mk p he t₀]
    exact e.left_inv hmem
  have hdiff : ∃ k : ℤ, k • p = x - t₀ := by
    have : ((x - t₀ : ℝ) : AddCircle p) = 0 := by
      rw [QuotientAddGroup.mk_sub, sub_eq_zero]
      exact hmk.symm
    exact (AddCircle.coe_eq_zero_iff p).mp this
  obtain ⟨k, hk⟩ := hdiff
  refine ⟨-(k • p), ?_⟩
  have hU : (fun t ↦ t + -(k • p)) ⁻¹' e.target ∈ 𝓝 x := by
    have hcont : Continuous (fun t : ℝ ↦ t + -(k • p)) := continuous_id.add continuous_const
    refine hcont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    have : x + -(k • p) = t₀ := by linarith
    rwa [this]
  filter_upwards [hU] with t ht
  have hmk_t : mk p t = mk p (t + -(k • p)) := by
    change (t : AddCircle p) = ((t + -(k • p) : ℝ) : AddCircle p)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_zsmul,
      AddCircle.coe_period, smul_zero, neg_zero, add_zero]
  change e (mk p t) = t + -(k • p)
  rw [hmk_t, ← chart_symm_eq_mk p he, e.right_inv ht]

lemma contMDiff_mk : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (mk p) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(AddCircle.continuous_mk' p).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := mk_chart_eventuallyEq p x
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t + c) x := contDiffAt_id.add contDiffAt_const
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  simpa [Function.comp_def, chartAt_self_eq] using hc

lemma hasMFDerivAt_mk (x : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (mk p) x ((modelToTS (mk p x)).comp (tsToModel x)) := by
  refine ⟨(AddCircle.continuous_mk' p).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := mk_chart_eventuallyEq p x
  have hfd := hasFDerivAt_add_const x c
  exact (hfd.congr_of_eventuallyEq
    (by simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq] using hc)).hasFDerivWithinAt

lemma mfderiv_mk_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    tsToModel (mk p x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (mk p) x v) = tsToModel x v := by
  rw [(hasMFDerivAt_mk p x).mfderiv]
  rfl

lemma edist_mk_zero_le (s : ℝ) :
    edist (mk p s) (mk p 0) ≤ ENNReal.ofReal |s| := by
  change riemannianEDist 𝓘(ℝ, ℝ) (mk p s) (mk p 0) ≤ ENNReal.ofReal |s|
  rw [riemannianEDist_comm]
  let γ : ℝ → FlatCircle p := fun t ↦ mk p (t * s)
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ γ :=
    (contMDiff_mk p).comp (contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_const))
  have hle : riemannianEDist 𝓘(ℝ, ℝ) (mk p 0) (mk p s) ≤ pathELength 𝓘(ℝ, ℝ) γ 0 1 := by
    apply riemannianEDist_le_pathELength (hγ_smooth.of_le (by simp)).contMDiffOn
    · simp [γ]
    · simp [γ]
    · exact zero_le_one
  refine hle.trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hderiv : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1‖ₑ = ENNReal.ofReal |s| := by
    intro t
    have hmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ ↦ u * s) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_const)
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (mk p) (t * s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u * s) t) :=
      mfderiv_comp t ((contMDiff_mk p _).mdifferentiableAt (by simp))
        (hmul.mdifferentiable (by simp) t)
    have hfd : fderiv ℝ (fun u : ℝ ↦ u * s) t 1 = s := by
      have h1 := ((hasDerivAt_id' t).mul_const s).hasFDerivAt.fderiv
      rw [h1]
      simp
    have hval : tsToModel (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1) = s := by
      change tsToModel (mk p (t * s)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ t 1) = s
      rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_mk_apply, mfderiv_eq_fderiv]
      exact hfd
    rw [← ofReal_norm, norm_tangent, hval, Real.norm_eq_abs]
  simp [hderiv, Real.volume_Icc]

lemma isFlat : OMA.S_mo_428600.IsFlatRiemannian ℝ (FlatCircle p) 1 := by
  intro x
  set e := chartAt ℝ x
  have he : e ∈ atlas ℝ (FlatCircle p) := chart_mem_atlas ℝ x
  refine ⟨e.source, fun y ↦ eOne (e y), fun z ↦ e.symm (eOne.symm z),
    e.open_source, mem_chart_source ℝ x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (fun y ↦ eOne (e y)) '' e.source = eOne '' e.target := by
      change (eOne ∘ e) '' e.source = eOne '' e.target
      rw [Set.image_comp, e.image_source_eq_target]
    rw [this]
    exact eOne.toHomeomorph.isOpenMap _ e.open_target
  · intro y hy
    simp [e.left_inv hy]
  · rintro z ⟨y, hy, rfl⟩
    simp [e.left_inv hy]
  · intro y hy
    have hcont : ContinuousAt (fun u ↦ eOne (e u)) y :=
      eOne.continuous.continuousAt.comp (e.continuousAt hy)
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    have hy2 : y ∈ (chartAt ℝ y).source := mem_chart_source ℝ y
    have htr : chartAt ℝ y y ∈ ((chartAt ℝ y).symm.trans e).source :=
      ⟨(chartAt ℝ y).map_source hy2, by simpa [(chartAt ℝ y).left_inv hy2] using hy⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p (chart_mem_atlas ℝ y) he htr
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ eOne (t + c)) (chartAt ℝ y y) :=
      eOne.contDiff.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const)
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hc] with t ht
    simpa [Function.comp_def, chartAt_self_eq] using congrArg eOne ht
  · rintro z ⟨y, hy, rfl⟩
    have hz : e y ∈ e.target := e.map_source hy
    have hcont : ContinuousAt (fun w ↦ e.symm (eOne.symm w)) (eOne (e y)) := by
      have h1 : ContinuousAt e.symm (eOne.symm (eOne (e y))) := by
        simpa using e.symm.continuousAt hz
      exact h1.comp eOne.symm.continuous.continuousAt
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    have hleft : e.symm (eOne.symm (eOne (e y))) = y := by simp [e.left_inv hy]
    have htr : e y ∈ (e.symm.trans (chartAt ℝ y)).source :=
      ⟨hz, by simp [e.left_inv hy, mem_chart_source ℝ y]⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p he (chart_mem_atlas ℝ y) htr
    have h1 : ContDiffAt ℝ ∞ (fun w : E1 ↦ eOne.symm w + c) (eOne (e y)) :=
      eOne.symm.contDiff.contDiffAt.add contDiffAt_const
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hpre : eOne.symm ⁻¹' {t | (e.symm.trans (chartAt ℝ y)) t = t + c} ∈ 𝓝 (eOne (e y)) := by
      have hhc : {t | (e.symm.trans (chartAt ℝ y)) t = t + c} ∈ 𝓝 (e y) := hc
      exact eOne.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hhc)
    filter_upwards [hpre] with w hw
    change chartAt ℝ (e.symm (eOne.symm (eOne (e y)))) (e.symm (eOne.symm w)) = eOne.symm w + c
    rw [hleft]
    exact hw
  · intro y hy v w
    have hcont : ContinuousAt (fun u ↦ eOne (e u)) y :=
      eOne.continuous.continuousAt.comp (e.continuousAt hy)
    have hy2 : y ∈ (chartAt ℝ y).source := mem_chart_source ℝ y
    have htr : chartAt ℝ y y ∈ ((chartAt ℝ y).symm.trans e).source :=
      ⟨(chartAt ℝ y).map_source hy2, by simpa [(chartAt ℝ y).left_inv hy2] using hy⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p (chart_mem_atlas ℝ y) he htr
    have hhas : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E1) (fun u ↦ eOne (e u)) y
        ((modelToTS (eOne (e y))).comp (eOne.toContinuousLinearMap.comp (tsToModel y))) := by
      refine ⟨hcont, ?_⟩
      have hfd : HasFDerivAt (fun t : ℝ ↦ eOne (t + c)) eOne.toContinuousLinearMap
          (chartAt ℝ y y) :=
        ((eOne.hasFDerivAt (x := chartAt ℝ y y + c)).comp (chartAt ℝ y y)
          (hasFDerivAt_add_const _ c)).congr_fderiv (by ext u; simp)
      refine (hfd.congr_of_eventuallyEq ?_).hasFDerivWithinAt
      filter_upwards [hc] with t ht
      simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq] using congrArg eOne ht
    rw [hhas.mfderiv]
    exact inner_eOne (tsToModel y v) (tsToModel y w)

end FlatCircle

/-! ### Section 2: FlatTorus -/

def FlatTorus (p q : ℝ) : Type := FlatCircle p × FlatCircle q

namespace FlatTorus

variable (p q : ℝ) [hp : Fact (0 < p)] [hq : Fact (0 < q)]

instance : TopologicalSpace (FlatTorus p q) :=
  inferInstanceAs (TopologicalSpace (FlatCircle p × FlatCircle q))
instance : CompactSpace (FlatTorus p q) :=
  inferInstanceAs (CompactSpace (FlatCircle p × FlatCircle q))
instance : ConnectedSpace (FlatTorus p q) :=
  inferInstanceAs (ConnectedSpace (FlatCircle p × FlatCircle q))
instance : T2Space (FlatTorus p q) :=
  inferInstanceAs (T2Space (FlatCircle p × FlatCircle q))
instance : T3Space (FlatTorus p q) :=
  inferInstanceAs (T3Space (FlatCircle p × FlatCircle q))

def fst (x : FlatTorus p q) : FlatCircle p := x.1
def snd (x : FlatTorus p q) : FlatCircle q := x.2
def pair (a : FlatCircle p) (b : FlatCircle q) : FlatTorus p q := (a, b)
def mk (v : E2) : FlatTorus p q := (FlatCircle.mk p (v 0), FlatCircle.mk q (v 1))

omit hp hq in
@[simp] lemma fst_mk (v : E2) : fst p q (mk p q v) = FlatCircle.mk p (v 0) := rfl
omit hp hq in
@[simp] lemma snd_mk (v : E2) : snd p q (mk p q v) = FlatCircle.mk q (v 1) := rfl
omit hp hq in
@[simp] lemma fst_pair (a : FlatCircle p) (b : FlatCircle q) : fst p q (pair p q a b) = a := rfl
omit hp hq in
@[simp] lemma snd_pair (a : FlatCircle p) (b : FlatCircle q) : snd p q (pair p q a b) = b := rfl

omit hp hq in
lemma pair_fst_snd (x : FlatTorus p q) : pair p q (fst p q x) (snd p q x) = x := rfl

def tChart (i j : Bool) : OpenPartialHomeomorph (FlatTorus p q) E2 :=
  ((FlatCircle.cChart p i).prod (FlatCircle.cChart q j)).trans
    eProd.toHomeomorph.toOpenPartialHomeomorph

lemma mem_tChart_target_iff (i j : Bool) (v : E2) :
    v ∈ (tChart p q i j).target ↔
      v 0 ∈ (FlatCircle.cChart p i).target ∧ v 1 ∈ (FlatCircle.cChart q j).target := by
  simp [tChart, eProd]

lemma mem_tChart_source_iff (i j : Bool) (x : FlatTorus p q) :
    x ∈ (tChart p q i j).source ↔
      fst p q x ∈ (FlatCircle.cChart p i).source ∧
        snd p q x ∈ (FlatCircle.cChart q j).source := by
  simp [tChart, fst, snd]
  rfl

instance : ChartedSpace E2 (FlatTorus p q) where
  atlas := {tChart p q false false, tChart p q false true,
    tChart p q true false, tChart p q true true}
  chartAt x := by
    classical
    exact tChart p q (decide (fst p q x = FlatCircle.mk p (-p / 2)))
      (decide (snd p q x = FlatCircle.mk q (-q / 2)))
  mem_chart_source x := by
    classical
    rw [mem_tChart_source_iff]
    constructor
    · rw [← FlatCircle.chartAt_eq_cChart p (fst p q x)]
      exact mem_chart_source ℝ (fst p q x)
    · rw [← FlatCircle.chartAt_eq_cChart q (snd p q x)]
      exact mem_chart_source ℝ (snd p q x)
  chart_mem_atlas x := by
    classical
    cases decide (fst p q x = FlatCircle.mk p (-p / 2)) <;>
      cases decide (snd p q x = FlatCircle.mk q (-q / 2)) <;> simp

lemma mem_atlas_iff (e : OpenPartialHomeomorph (FlatTorus p q) E2) :
    e ∈ atlas E2 (FlatTorus p q) ↔ ∃ i j : Bool, e = tChart p q i j := by
  change e ∈ ({tChart p q false false, tChart p q false true,
    tChart p q true false, tChart p q true true} : Set _) ↔ _
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨true, false, rfl⟩
    · exact ⟨true, true, rfl⟩
  · rintro ⟨i, j, rfl⟩
    cases i <;> cases j <;> simp

lemma tChart_symm_eq_mk (i j : Bool) (v : E2) : (tChart p q i j).symm v = mk p q v := by
  cases i <;> cases j <;> rfl

lemma trans_eventuallyEq_add {e₁ e₂ : OpenPartialHomeomorph (FlatTorus p q) E2}
    (he₁ : e₁ ∈ atlas E2 (FlatTorus p q)) (he₂ : e₂ ∈ atlas E2 (FlatTorus p q))
    {v₀ : E2} (hv₀ : v₀ ∈ (e₁.symm.trans e₂).source) :
    ∃ c : E2, (e₁.symm.trans e₂) =ᶠ[𝓝 v₀] fun v ↦ v + c := by
  obtain ⟨i₁, j₁, rfl⟩ := (mem_atlas_iff p q e₁).mp he₁
  obtain ⟨i₂, j₂, rfl⟩ := (mem_atlas_iff p q e₂).mp he₂
  have h1t := (mem_tChart_target_iff p q i₁ j₁ v₀).mp hv₀.1
  have h2s := (mem_tChart_source_iff p q i₂ j₂ ((tChart p q i₁ j₁).symm v₀)).mp hv₀.2
  have h1 : v₀ 0 ∈ ((FlatCircle.cChart p i₁).symm.trans (FlatCircle.cChart p i₂)).source :=
    ⟨h1t.1, h2s.1⟩
  have h2 : v₀ 1 ∈ ((FlatCircle.cChart q j₁).symm.trans (FlatCircle.cChart q j₂)).source :=
    ⟨h1t.2, h2s.2⟩
  obtain ⟨c₁, hc₁⟩ := FlatCircle.trans_eventuallyEq_add p
    (FlatCircle.cChart_mem_atlas p i₁) (FlatCircle.cChart_mem_atlas p i₂) h1
  obtain ⟨c₂, hc₂⟩ := FlatCircle.trans_eventuallyEq_add q
    (FlatCircle.cChart_mem_atlas q j₁) (FlatCircle.cChart_mem_atlas q j₂) h2
  refine ⟨eProd (c₁, c₂), ?_⟩
  have hpre1 : proj0 ⁻¹'
      {t | ((FlatCircle.cChart p i₁).symm.trans (FlatCircle.cChart p i₂)) t = t + c₁} ∈ 𝓝 v₀ :=
    proj0.continuous.continuousAt.preimage_mem_nhds hc₁
  have hpre2 : proj1 ⁻¹'
      {t | ((FlatCircle.cChart q j₁).symm.trans (FlatCircle.cChart q j₂)) t = t + c₂} ∈ 𝓝 v₀ :=
    proj1.continuous.continuousAt.preimage_mem_nhds hc₂
  filter_upwards [hpre1, hpre2] with v hv1 hv2
  ext k
  fin_cases k
  · change FlatCircle.cChart p i₂ ((FlatCircle.cChart p i₁).symm (v 0)) = v 0 + c₁
    exact hv1
  · change FlatCircle.cChart q j₂ ((FlatCircle.cChart q j₁).symm (v 1)) = v 1 + c₂
    exact hv2

instance : HasGroupoid (FlatTorus p q) (contDiffGroupoid ∞ 𝓘(ℝ, E2)) := by
  refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ⟨?_, ?_⟩⟩
  · intro v hv
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q he₁ he₂ hv.1
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt
  · intro v hv
    have hv' : v ∈ (e₂.symm.trans e₁).source := hv.1
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q he₂ he₁ hv'
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

instance : IsManifold 𝓘(ℝ, E2) ∞ (FlatTorus p q) := {}

lemma fderiv_trans_eq_id {e₁ e₂ : OpenPartialHomeomorph (FlatTorus p q) E2}
    (he₁ : e₁ ∈ atlas E2 (FlatTorus p q)) (he₂ : e₂ ∈ atlas E2 (FlatTorus p q))
    {v₀ : E2} (hv₀ : v₀ ∈ (e₁.symm.trans e₂).source) :
    fderiv ℝ (e₁.symm.trans e₂) v₀ = ContinuousLinearMap.id ℝ E2 := by
  obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q he₁ he₂ hv₀
  rw [hc.fderiv_eq]
  exact (hasFDerivAt_add_const v₀ c).fderiv

lemma symmL_trivializationAt_apply {x y : FlatTorus p q} (hy : y ∈ (chartAt E2 x).source)
    (v : E2) :
    tsToModel y ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).symmL ℝ y v) = v := by
  have hy2 : y ∈ (chartAt E2 y).source := mem_chart_source E2 y
  have htr : chartAt E2 y y ∈ ((chartAt E2 y).symm.trans (chartAt E2 x)).source :=
    ⟨(chartAt E2 y).map_source hy2, by simpa [(chartAt E2 y).left_inv hy2] using hy⟩
  have hfd := fderiv_trans_eq_id p q (chart_mem_atlas E2 y) (chart_mem_atlas E2 x) htr
  set w := (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).symmL ℝ y v
  have h1 : (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x ⟨y, w⟩).2 = tsToModel y w := by
    change fderivWithin ℝ (chartAt E2 x ∘ (chartAt E2 y).symm) (range (𝓘(ℝ, E2)))
      (chartAt E2 y y) (tsToModel y w) = tsToModel y w
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact congrArg (fun L : E2 →L[ℝ] E2 ↦ L (tsToModel y w)) hfd
  have h2 : (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x ⟨y, w⟩).2 = v := by
    have hyb : y ∈ (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).baseSet := hy
    have hw : w = (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).symm y v :=
      Trivialization.symmL_apply _ hyb v
    rw [hw, (trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).apply_mk_symm hyb]
  exact h1.symm.trans h2

def flatMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E2) ∞ E2
      (fun (x : FlatTorus p q) ↦ TangentSpace 𝓘(ℝ, E2) x) where
  inner x := flatInnerCLM E2 x
  symm _ v w := by
    rw [flatInnerCLM_apply, flatInnerCLM_apply]
    exact (real_inner_comm (tsToModel _ v) (tsToModel _ w)).symm
  pos _ v hv := by
    rw [flatInnerCLM_apply]
    exact real_inner_self_pos.2 hv
  isVonNBounded _ := by
    have : Metric.ball (0 : E2) 1 = {v : E2 | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner, mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = √1 by simp]
      rw [Real.sqrt_lt_sqrt_iff real_inner_self_nonneg]
    change IsVonNBounded ℝ {v : E2 | inner ℝ v v < 1}
    rw [← this]
    exact NormedSpace.isVonNBounded_ball ℝ E2 1
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    refine (contMDiffAt_const (c := realInnerSL E2)).congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds E2 x] with y hy
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, realInnerSL]
    have hyb' : y ∈ (trivializationAt (E2 →L[ℝ] ℝ)
        (fun z : FlatTorus p q ↦ TangentSpace 𝓘(ℝ, E2) z →L[ℝ] ℝ) x).baseSet := ⟨hy, mem_univ _⟩
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_def_of_mem _ hyb']
    change ((trivializationAt (E2 →L[ℝ] ℝ)
        (fun z : FlatTorus p q ↦ TangentSpace 𝓘(ℝ, E2) z →L[ℝ] ℝ) x)
        ⟨y, flatInnerCLM E2 y
          ((trivializationAt E2 (TangentSpace 𝓘(ℝ, E2)) x).symmL ℝ y v)⟩).2 w = innerSL ℝ v w
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      flatInnerCLM_apply]
    rw [symmL_trivializationAt_apply p q hy v, symmL_trivializationAt_apply p q hy w]
    rw [Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_mem _ (mem_univ y)]
    rfl

instance : RiemannianBundle (fun (x : FlatTorus p q) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  ⟨(flatMetric p q).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2
    (fun (x : FlatTorus p q) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  inferInstance

instance : IsContinuousRiemannianBundle E2
    (fun (x : FlatTorus p q) ↦ TangentSpace 𝓘(ℝ, E2) x) :=
  ⟨(flatMetric p q).inner, (flatMetric p q).contMDiff.continuous, fun _ _ _ ↦ rfl⟩

instance : EMetricSpace (FlatTorus p q) :=
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E2) (FlatTorus p q)

instance : IsRiemannianManifold 𝓘(ℝ, E2) (FlatTorus p q) :=
  ⟨fun _ _ ↦ rfl⟩

lemma inner_tangent (x : FlatTorus p q) (v w : TangentSpace 𝓘(ℝ, E2) x) :
    inner ℝ v w = inner ℝ (tsToModel x v) (tsToModel x w) := rfl

lemma norm_tangent (x : FlatTorus p q) (v : TangentSpace 𝓘(ℝ, E2) x) :
    ‖v‖ = ‖tsToModel x v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_tangent]

omit hp hq in
lemma continuous_mk : Continuous (mk p q) :=
  Continuous.prodMk
    ((AddCircle.continuous_mk' p).comp proj0.continuous)
    ((AddCircle.continuous_mk' q).comp proj1.continuous)

lemma mk_chart_eventuallyEq (v₀ : E2) :
    ∃ c : E2, (chartAt E2 (mk p q v₀) ∘ mk p q) =ᶠ[𝓝 v₀] fun v ↦ v + c := by
  obtain ⟨c₁, hc₁⟩ := FlatCircle.mk_chart_eventuallyEq p (v₀ 0)
  obtain ⟨c₂, hc₂⟩ := FlatCircle.mk_chart_eventuallyEq q (v₀ 1)
  refine ⟨eProd (c₁, c₂), ?_⟩
  have hpre1 : proj0 ⁻¹'
      {t | chartAt ℝ (FlatCircle.mk p (v₀ 0)) (FlatCircle.mk p t) = t + c₁} ∈ 𝓝 v₀ :=
    proj0.continuous.continuousAt.preimage_mem_nhds hc₁
  have hpre2 : proj1 ⁻¹'
      {t | chartAt ℝ (FlatCircle.mk q (v₀ 1)) (FlatCircle.mk q t) = t + c₂} ∈ 𝓝 v₀ :=
    proj1.continuous.continuousAt.preimage_mem_nhds hc₂
  filter_upwards [hpre1, hpre2] with v hv1 hv2
  ext k
  fin_cases k
  · change FlatCircle.cChart p (by classical exact decide (fst p q (mk p q v₀) =
        FlatCircle.mk p (-p / 2))) (FlatCircle.mk p (v 0)) = v 0 + c₁
    rw [fst_mk, ← FlatCircle.chartAt_eq_cChart p (FlatCircle.mk p (v₀ 0))]
    exact hv1
  · change FlatCircle.cChart q (by classical exact decide (snd p q (mk p q v₀) =
        FlatCircle.mk q (-q / 2))) (FlatCircle.mk q (v 1)) = v 1 + c₂
    rw [snd_mk, ← FlatCircle.chartAt_eq_cChart q (FlatCircle.mk q (v₀ 1))]
    exact hv2

lemma contMDiff_mk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (mk p q) := by
  intro v₀
  rw [contMDiffAt_iff]
  refine ⟨(continuous_mk p q).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := mk_chart_eventuallyEq p q v₀
  have h1 : ContDiffAt ℝ ∞ (fun v : E2 ↦ v + c) v₀ := contDiffAt_id.add contDiffAt_const
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  simpa [Function.comp_def, chartAt_self_eq] using hc

lemma hasMFDerivAt_mk (v₀ : E2) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mk p q) v₀
      ((modelToTS (mk p q v₀)).comp (tsToModel v₀)) := by
  refine ⟨(continuous_mk p q).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := mk_chart_eventuallyEq p q v₀
  have hfd := hasFDerivAt_add_const v₀ c
  exact (hfd.congr_of_eventuallyEq
    (by simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq] using hc)).hasFDerivWithinAt

lemma mfderiv_mk_apply (v₀ : E2) (w : TangentSpace 𝓘(ℝ, E2) v₀) :
    tsToModel (mk p q v₀) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (mk p q) v₀ w) = tsToModel v₀ w := by
  rw [(hasMFDerivAt_mk p q v₀).mfderiv]
  rfl

lemma isFlat : OMA.S_mo_428600.IsFlatRiemannian E2 (FlatTorus p q) 2 := by
  intro x
  set e := chartAt E2 x
  have he : e ∈ atlas E2 (FlatTorus p q) := chart_mem_atlas E2 x
  refine ⟨e.source, e, e.symm, e.open_source, mem_chart_source E2 x, ?_,
    fun y hy ↦ e.left_inv hy, ?_, ?_, ?_, ?_⟩
  · rw [e.image_source_eq_target]
    exact e.open_target
  · rintro z ⟨y, hy, rfl⟩
    simp [e.left_inv hy]
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨e.continuousAt hy, ?_⟩
    have hy2 : y ∈ (chartAt E2 y).source := mem_chart_source E2 y
    have htr : chartAt E2 y y ∈ ((chartAt E2 y).symm.trans e).source :=
      ⟨(chartAt E2 y).map_source hy2, by simpa [(chartAt E2 y).left_inv hy2] using hy⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q (chart_mem_atlas E2 y) he htr
    have h1 : ContDiffAt ℝ ∞ (fun v : E2 ↦ v + c) (chartAt E2 y y) :=
      contDiffAt_id.add contDiffAt_const
    exact (h1.congr_of_eventuallyEq
      (by simpa [Function.comp_def, chartAt_self_eq] using hc)).contDiffWithinAt
  · rintro z ⟨y, hy, rfl⟩
    have hz : e y ∈ e.target := e.map_source hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuousAt hz, ?_⟩
    have hleft : e.symm (e y) = y := e.left_inv hy
    have htr : e y ∈ (e.symm.trans (chartAt E2 y)).source :=
      ⟨hz, by simp [hleft, mem_chart_source E2 y]⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q he (chart_mem_atlas E2 y) htr
    have h1 : ContDiffAt ℝ ∞ (fun v : E2 ↦ v + c) (e y) := contDiffAt_id.add contDiffAt_const
    exact (h1.congr_of_eventuallyEq
      (by simpa [Function.comp_def, chartAt_self_eq, hleft] using hc)).contDiffWithinAt
  · intro y hy v w
    have hy2 : y ∈ (chartAt E2 y).source := mem_chart_source E2 y
    have htr : chartAt E2 y y ∈ ((chartAt E2 y).symm.trans e).source :=
      ⟨(chartAt E2 y).map_source hy2, by simpa [(chartAt E2 y).left_inv hy2] using hy⟩
    obtain ⟨c, hc⟩ := trans_eventuallyEq_add p q (chart_mem_atlas E2 y) he htr
    have hhas : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) e y ((modelToTS (e y)).comp (tsToModel y)) := by
      refine ⟨e.continuousAt hy, ?_⟩
      have hfd := hasFDerivAt_add_const (chartAt E2 y y) c
      exact (hfd.congr_of_eventuallyEq
        (by simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq]
          using hc)).hasFDerivWithinAt
    rw [hhas.mfderiv]
    rfl

lemma fst_in_charts (x : FlatTorus p q) :
    (fun v : E2 ↦ chartAt ℝ (fst p q x) (fst p q ((chartAt E2 x).symm v)))
      =ᶠ[𝓝 (chartAt E2 x x)] proj0 := by
  have hmem := mem_chart_source E2 x
  filter_upwards [(chartAt E2 x).open_target.mem_nhds ((chartAt E2 x).map_source hmem)] with v hv
  classical
  have h1 : v 0 ∈ (FlatCircle.cChart p (decide (fst p q x = FlatCircle.mk p (-p / 2)))).target :=
    ((mem_tChart_target_iff p q _ _ v).mp hv).1
  rw [FlatCircle.chartAt_eq_cChart p (fst p q x)]
  exact (FlatCircle.cChart p _).right_inv h1

lemma hasMFDerivAt_fst (x : FlatTorus p q) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fst p q) x
      ((modelToTS (fst p q x)).comp (proj0.comp (tsToModel x))) := by
  refine ⟨continuous_fst.continuousAt, ?_⟩
  exact (proj0.hasFDerivAt.congr_of_eventuallyEq
    (by simpa [Function.comp_def, writtenInExtChartAt] using fst_in_charts p q x)).hasFDerivWithinAt

lemma contMDiff_fst : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fst p q) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  exact (proj0.contDiff.contDiffAt.congr_of_eventuallyEq
    (by simpa [Function.comp_def] using fst_in_charts p q x)).contDiffWithinAt

lemma mfderiv_fst_apply (x : FlatTorus p q) (v : TangentSpace 𝓘(ℝ, E2) x) :
    tsToModel (fst p q x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fst p q) x v) = (tsToModel x v) 0 := by
  rw [(hasMFDerivAt_fst p q x).mfderiv]
  rfl

end FlatTorus

/-! ### Section 3: Smooth 1-periodic 1-Lipschitz function and Shortest Path Lemma -/

def pBump (t : ℝ) : ℝ :=
  Real.smoothTransition (16 * (t - 1 / 8)) * Real.smoothTransition (16 * (15 / 16 - t))

lemma contDiff_pBump : ContDiff ℝ ∞ pBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma pBump_nonneg (t : ℝ) : 0 ≤ pBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma pBump_le_one (t : ℝ) : pBump t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (16 * (t - 1 / 8))
  have h2 := Real.smoothTransition.le_one (16 * (15 / 16 - t))
  have h3 := Real.smoothTransition.nonneg (16 * (t - 1 / 8))
  dsimp only [pBump]
  nlinarith

lemma pBump_zero_of_le {t : ℝ} (ht : t ≤ 1 / 8) : pBump t = 0 := by
  rw [pBump, Real.smoothTransition.zero_of_nonpos (x := 16 * (t - 1 / 8)) (by linarith), zero_mul]

lemma pBump_zero_of_ge {t : ℝ} (ht : 15 / 16 ≤ t) : pBump t = 0 := by
  rw [pBump, Real.smoothTransition.zero_of_nonpos (x := 16 * (15 / 16 - t)) (by linarith), mul_zero]

lemma pBump_one_of_mem {t : ℝ} (h1 : 3 / 16 ≤ t) (h2 : t ≤ 7 / 8) : pBump t = 1 := by
  rw [pBump, Real.smoothTransition.one_of_one_le (x := 16 * (t - 1 / 8)) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 16 * (15 / 16 - t)) (by linarith), mul_one]

def pBumpInt : ℝ := ∫ t in (0 : ℝ)..1, pBump t

lemma pBumpInt_ge : (11 : ℝ) / 16 ≤ pBumpInt := by
  have hcont : Continuous pBump := contDiff_pBump.continuous
  have hi1 : IntervalIntegrable pBump volume 0 (3 / 16) := hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable pBump volume (3 / 16) (7 / 8) := hcont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable pBump volume (7 / 8) 1 := hcont.intervalIntegrable _ _
  have hsplit : pBumpInt = (∫ t in (0 : ℝ)..(3 / 16), pBump t) +
      (∫ t in (3 / 16 : ℝ)..(7 / 8), pBump t) + (∫ t in (7 / 8 : ℝ)..1, pBump t) := by
    rw [pBumpInt, ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(3 / 16), pBump t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ ↦ pBump_nonneg t)
  have hnn3 : 0 ≤ ∫ t in (7 / 8 : ℝ)..1, pBump t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ ↦ pBump_nonneg t)
  have hmid : ∫ t in (3 / 16 : ℝ)..(7 / 8), pBump t = 11 / 16 := by
    have hcongr : ∫ t in (3 / 16 : ℝ)..(7 / 8), pBump t =
        ∫ _ in (3 / 16 : ℝ)..(7 / 8), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (3 / 16 : ℝ) ≤ 7 / 8)] at ht
      exact pBump_one_of_mem ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const]
    norm_num
  linarith

def wPer (t : ℝ) : ℝ := 1 - pBumpInt⁻¹ * pBump (Int.fract t)

lemma wPer_periodic : Function.Periodic wPer 1 := fun t ↦ by simp [wPer, Int.fract_add_one]

lemma abs_wPer_le_one (t : ℝ) : |wPer t| ≤ 1 := by
  have hI : (11 : ℝ) / 16 ≤ pBumpInt := pBumpInt_ge
  have hIpos : 0 < pBumpInt := by linarith
  have hinv_pos : 0 < pBumpInt⁻¹ := inv_pos.mpr hIpos
  have hinv_le : pBumpInt⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hIpos (by norm_num)]; linarith
  have hp0 : 0 ≤ pBump (Int.fract t) := pBump_nonneg _
  have hp1 : pBump (Int.fract t) ≤ 1 := pBump_le_one _
  rw [abs_le, wPer]
  constructor <;> nlinarith

lemma wPer_eq_one_near_int (k : ℤ) {t : ℝ}
    (ht : t ∈ Ioo ((k : ℝ) - 1 / 16) ((k : ℝ) + 1 / 16)) : wPer t = 1 := by
  rw [wPer]
  suffices h : pBump (Int.fract t) = 0 by simp [h]
  rcases le_or_gt (k : ℝ) t with hge | hlt
  · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by linarith [ht.2]⟩
    have hfr : Int.fract t = t - k := by simp [Int.fract, hfl]
    exact pBump_zero_of_le (by linarith [ht.2, hfr])
  · have hfl : ⌊t⌋ = k - 1 := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · push_cast; linarith [ht.1]
      · push_cast; linarith
    have hfr : Int.fract t = t - ((k : ℝ) - 1) := by simp [Int.fract, hfl]
    exact pBump_zero_of_ge (by linarith [ht.1, hfr])

lemma continuous_wPer : Continuous wPer := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hint : ∃ k : ℤ, (k : ℝ) = t₀
  · obtain ⟨k, rfl⟩ := hint
    have hev : wPer =ᶠ[𝓝 (k : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (k : ℝ) ∈ Ioo ((k : ℝ) - 1 / 16) ((k : ℝ) + 1 / 16) by constructor <;> linarith)]
        with t ht
      exact wPer_eq_one_near_int k ht
    exact continuousAt_const.congr hev.symm
  · have hlt1 : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (fun h ↦ hint ⟨⌊t₀⌋, h⟩)
    have hlt2 : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hev : wPer =ᶠ[𝓝 t₀] fun t ↦ 1 - pBumpInt⁻¹ * pBump (t - (⌊t₀⌋ : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩] with t ht
      have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
      simp [wPer, Int.fract, hfl]
    have hc : ContinuousAt (fun t ↦ 1 - pBumpInt⁻¹ * pBump (t - (⌊t₀⌋ : ℝ))) t₀ :=
      (continuous_const.sub (continuous_const.mul
        (contDiff_pBump.continuous.comp (continuous_id.sub continuous_const)))).continuousAt
    exact hc.congr hev.symm

lemma integral_wPer_zero_one : ∫ t in (0 : ℝ)..1, wPer t = 0 := by
  have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  have hcongr : ∫ t in (0 : ℝ)..1, wPer t = ∫ t in (0 : ℝ)..1, (1 - pBumpInt⁻¹ * pBump t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
    simp [wPer, hfr]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    ((contDiff_pBump.continuous.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hIpos : pBumpInt ≠ 0 := by linarith [pBumpInt_ge]
  change (1 - 0) • (1 : ℝ) - pBumpInt⁻¹ * pBumpInt = 0
  rw [inv_mul_cancel₀ hIpos]
  norm_num

def uReal (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, wPer t

lemma hasDerivAt_uReal (x : ℝ) : HasDerivAt uReal (wPer x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_wPer.intervalIntegrable 0 x)
    (continuous_wPer.stronglyMeasurableAtFilter volume (𝓝 x)) continuous_wPer.continuousAt

lemma contDiff_uReal : ContDiff ℝ 1 uReal := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_uReal x).differentiableAt,
    by simpa only [funext fun x ↦ (hasDerivAt_uReal x).deriv] using continuous_wPer⟩

lemma uReal_periodic : Function.Periodic uReal 1 := by
  intro x
  have h1 : uReal (x + 1) - uReal x = ∫ t in x..(x + 1), wPer t := by
    rw [uReal, uReal, ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_wPer.intervalIntegrable 0 x) (continuous_wPer.intervalIntegrable x (x + 1))]
    ring
  rw [sub_eq_iff_eq_add.mp h1, wPer_periodic.intervalIntegral_add_eq x 0, zero_add,
    integral_wPer_zero_one, zero_add]

lemma uReal_of_mem_Icc {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 8) : uReal r = r := by
  have hcongr : ∫ t in (0 : ℝ)..r, wPer t = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr0] at ht
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, by linarith [ht.2]⟩
    rw [wPer, hfr, pBump_zero_of_le (by linarith [ht.2]), mul_zero, sub_zero]
  rw [uReal, hcongr, intervalIntegral.integral_const]
  simp

def uCirc : FlatCircle 1 → ℝ := AddCircle.liftIco 1 0 uReal

lemma uCirc_mk (x : ℝ) : uCirc (FlatCircle.mk 1 x) = uReal x := by
  have hfr : (Int.fract x : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]; exact ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hmk : FlatCircle.mk 1 x = FlatCircle.mk 1 (Int.fract x) := by
    change ((x : ℝ) : AddCircle (1 : ℝ)) = ((Int.fract x : ℝ) : AddCircle (1 : ℝ))
    exact QuotientAddGroup.eq.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr
        ⟨-⌊x⌋, by rw [Int.fract, zsmul_eq_mul, mul_one, Int.cast_neg]; ring⟩)
  rw [hmk, uCirc]
  change AddCircle.liftIco (1 : ℝ) 0 uReal ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = uReal x
  rw [AddCircle.liftIco_coe_apply hfr]
  have hper : uReal (Int.fract x + (⌊x⌋ : ℤ) • (1 : ℝ)) = uReal (Int.fract x) :=
    uReal_periodic.zsmul ⌊x⌋ (Int.fract x)
  rw [← hper]
  congr 1
  rw [Int.fract, zsmul_eq_mul, mul_one]; ring

def uTorus (q : ℝ) [Fact (0 < q)] (z : FlatTorus 1 q) : ℝ := uCirc (FlatTorus.fst 1 q z)

lemma hasMFDerivAt_uTorus (q : ℝ) [Fact (0 < q)] (x : FlatTorus 1 q) :
    HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (uTorus q) x
      ((wPer (chartAt ℝ (FlatTorus.fst 1 q x) (FlatTorus.fst 1 q x)) • proj0).comp
        (tsToModel x)) := by
  have hmem := mem_chart_source E2 x
  have hev : (fun v : E2 ↦ uTorus q ((chartAt E2 x).symm v)) =ᶠ[𝓝 (chartAt E2 x x)]
      fun v : E2 ↦ uReal (v 0) := by
    filter_upwards [(chartAt E2 x).open_target.mem_nhds ((chartAt E2 x).map_source hmem)] with v _
    have hsymm : FlatTorus.fst 1 q ((chartAt E2 x).symm v) = FlatCircle.mk 1 (v 0) := by
      obtain ⟨i, j, hij⟩ := (FlatTorus.mem_atlas_iff 1 q _).mp (chart_mem_atlas E2 x)
      rw [hij, FlatTorus.tChart_symm_eq_mk, FlatTorus.fst_mk]
    rw [uTorus, hsymm, uCirc_mk]
  have hfd : HasFDerivAt (fun v : E2 ↦ uReal (v 0))
      (wPer ((chartAt E2 x x) 0) • proj0) (chartAt E2 x x) := by
    have h1 := (hasDerivAt_uReal ((chartAt E2 x x) 0)).hasFDerivAt.comp (chartAt E2 x x)
      proj0.hasFDerivAt
    exact h1.congr_fderiv (by ext v; simp [mul_comm])
  have hch0 : (chartAt E2 x x) 0 = chartAt ℝ (FlatTorus.fst 1 q x) (FlatTorus.fst 1 q x) := by
    change FlatCircle.cChart 1 _ (FlatTorus.fst 1 q x) = _
    rw [← FlatCircle.chartAt_eq_cChart 1 (FlatTorus.fst 1 q x)]
  rw [hch0] at hfd
  have hcont : ContinuousAt (uTorus q) x := by
    have h1 : ContinuousAt (fun v : E2 ↦ uTorus q ((chartAt E2 x).symm v)) (chartAt E2 x x) :=
      (hfd.congr_of_eventuallyEq hev).continuousAt
    have h2 : ContinuousAt (fun z : FlatTorus 1 q ↦
        uTorus q ((chartAt E2 x).symm (chartAt E2 x z))) x :=
      h1.comp ((chartAt E2 x).continuousAt hmem)
    refine h2.congr ?_
    filter_upwards [chart_source_mem_nhds E2 x] with z hz
    simp [(chartAt E2 x).left_inv hz]
  refine ⟨hcont, ?_⟩
  exact (hfd.congr_of_eventuallyEq
    (by simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq]
      using hev)).hasFDerivWithinAt

lemma contMDiff_uTorus (q : ℝ) [Fact (0 < q)] :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 (uTorus q) := by
  intro x
  have hmem := mem_chart_source E2 x
  have hev : (fun v : E2 ↦ uTorus q ((chartAt E2 x).symm v)) =ᶠ[𝓝 (chartAt E2 x x)]
      fun v : E2 ↦ uReal (v 0) := by
    filter_upwards [(chartAt E2 x).open_target.mem_nhds ((chartAt E2 x).map_source hmem)] with v _
    have hsymm : FlatTorus.fst 1 q ((chartAt E2 x).symm v) = FlatCircle.mk 1 (v 0) := by
      obtain ⟨i, j, hij⟩ := (FlatTorus.mem_atlas_iff 1 q _).mp (chart_mem_atlas E2 x)
      rw [hij, FlatTorus.tChart_symm_eq_mk, FlatTorus.fst_mk]
    rw [uTorus, hsymm, uCirc_mk]
  rw [contMDiffAt_iff]
  refine ⟨(hasMFDerivAt_uTorus q x).continuousAt, ?_⟩
  have h1 : ContDiffAt ℝ 1 (fun v : E2 ↦ uReal (v 0)) (chartAt E2 x x) :=
    contDiff_uReal.contDiffAt.comp _ proj0.contDiff.contDiffAt
  exact (h1.congr_of_eventuallyEq
    (by simpa [Function.comp_def, chartAt_self_eq] using hev)).contDiffWithinAt

lemma norm_mfderiv_uTorus_le (q : ℝ) [Fact (0 < q)] (x : FlatTorus 1 q)
    (v : TangentSpace 𝓘(ℝ, E2) x) :
    ‖mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (uTorus q) x v‖ ≤ ‖v‖ := by
  rw [norm_tangentSpace_vectorSpace, (hasMFDerivAt_uTorus q x).mfderiv]
  change ‖wPer (chartAt ℝ (FlatTorus.fst 1 q x) (FlatTorus.fst 1 q x)) * (tsToModel x v) 0‖ ≤ ‖v‖
  rw [Real.norm_eq_abs, abs_mul, FlatTorus.norm_tangent]
  have h1 : |wPer (chartAt ℝ (FlatTorus.fst 1 q x) (FlatTorus.fst 1 q x))| ≤ 1 := abs_wPer_le_one _
  have h2 : |(tsToModel x v) 0| ≤ ‖tsToModel x v‖ := abs_coord0_le_norm _
  nlinarith [abs_nonneg ((tsToModel x v) 0)]

lemma horizontal_shortest_path (q : ℝ) [Fact (0 < q)] {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 8) :
    let γ : ℝ → FlatTorus 1 q := fun t ↦ FlatTorus.mk 1 q (eProd (t, 0))
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ γ ∧
    (∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1‖ = 1) ∧
    pathELength 𝓘(ℝ, E2) γ 0 r = edist (γ 0) (γ r) := by
  intro γ
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ (fun t : ℝ ↦ eProd (t, 0)) :=
    contMDiff_iff_contDiff.mpr (eProd.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ γ := (FlatTorus.contMDiff_mk 1 q).comp hline
  have hγ_deriv : ∀ t : ℝ, tsToModel (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1) = eProd (1, 0) := by
    intro t
    have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t =
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (FlatTorus.mk 1 q) (eProd (t, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun u : ℝ ↦ eProd (u, 0)) t) :=
      mfderiv_comp t ((FlatTorus.contMDiff_mk 1 q _).mdifferentiableAt (by simp))
        (hline.mdifferentiable (by simp) t)
    change tsToModel (FlatTorus.mk 1 q (eProd (t, 0))) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, FlatTorus.mfderiv_mk_apply, mfderiv_eq_fderiv]
    have hfd : HasFDerivAt (fun u : ℝ ↦ eProd (u, 0))
        (eProd.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t :=
      eProd.hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (0 : ℝ) t))
    rw [hfd.fderiv]
    rfl
  have hγ_norm : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1‖ = 1 := by
    intro t
    rw [FlatTorus.norm_tangent, hγ_deriv t]
    simp [EuclideanSpace.norm_eq]
  have hlen : pathELength 𝓘(ℝ, E2) γ 0 r = ENNReal.ofReal r := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1‖ₑ = 1 := fun t ↦ by
      rw [← ofReal_norm, hγ_norm t, ENNReal.ofReal_one]
    simp [this, Real.volume_Icc]
  refine ⟨hγ_smooth, hγ_norm, le_antisymm ?_ ?_⟩
  · rw [hlen]
    by_contra hlt
    push Not at hlt
    obtain ⟨η, hη0, hη1, hη_cd, hη_len⟩ := exists_lt_of_riemannianEDist_lt hlt
    let e : ℝ → ℝ := fun t ↦ uTorus q (η t)
    have he_cd : ContDiffOn ℝ 1 e (Icc 0 1) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiff_uTorus q).comp_contMDiffOn hη_cd
    have he0 : e 0 = 0 := by
      simp [e, uTorus, hη0, γ, uCirc_mk, uReal_of_mem_Icc le_rfl (by norm_num)]
    have he1 : e 1 = r := by
      simp [e, uTorus, hη1, γ, uCirc_mk, uReal_of_mem_Icc hr0.le hr1]
    have hbound : ENNReal.ofReal r ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin e (Icc 0 1) t‖ₑ := by
      have hsub := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc he_cd zero_le_one
      rw [he1, he0, sub_zero, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hr0] at hsub
      exact hsub
    have hle_len : (∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin e (Icc 0 1) t‖ₑ) ≤
        pathELength 𝓘(ℝ, E2) η 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hη_at : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) η t :=
        ((hη_cd t ⟨ht.1.le, ht.2.le⟩).contMDiffAt hnhds).mdifferentiableAt (by simp)
      have he_at : DifferentiableAt ℝ e t :=
        ((he_cd t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt (by simp)).differentiableAt hnhds
      rw [derivWithin_of_mem_nhds hnhds, he_at.hasFDerivAt.hasDerivAt.deriv]
      have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e t =
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (uTorus q) (η t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) η t) :=
        mfderiv_comp t (hasMFDerivAt_uTorus q (η t)).mdifferentiableAt hη_at
      have hval : fderiv ℝ e t 1 =
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (uTorus q) (η t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) η t 1) := by
        rw [← mfderiv_eq_fderiv, hcomp]; rfl
      have hle_norm := norm_mfderiv_uTorus_le q (η t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) η t 1)
      rw [norm_tangentSpace_vectorSpace] at hle_norm
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hval]
      exact hle_norm
    exact not_lt_of_ge (hbound.trans hle_len) hη_len
  · exact riemannianEDist_le_pathELength (hγ_smooth.of_le (by simp)).contMDiffOn rfl rfl hr0.le

/-! ### Section 4: Radial Polar Twist Diffeomorphism and Disproof -/

def bump (t : ℝ) : ℝ :=
  Real.smoothTransition t * Real.smoothTransition (2 - t)

lemma contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma bump_zero_of_le {t : ℝ} (ht : t ≤ 0) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := t) ht, zero_mul]

lemma bump_zero_of_ge {t : ℝ} (ht : 2 ≤ t) : bump t = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (x := 2 - t) (by linarith), mul_zero]

lemma bump_one : bump 1 = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (x := 1) (le_refl 1),
    Real.smoothTransition.one_of_one_le (x := 2 - 1) (by norm_num), mul_one]

lemma exists_bound_deriv_bump : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv bump t| ≤ M := by
  have hcont : Continuous (deriv bump) := contDiff_bump.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 2))
  refine ⟨max C 1, by positivity, fun t ↦ ?_⟩
  by_cases h0 : t < 0
  · have hev : bump =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h0] with u hu using bump_zero_of_le hu.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    positivity
  · by_cases h2 : 2 < t
    · have hev : bump =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds h2] with u hu using bump_zero_of_ge hu.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      positivity
    · have ht : t ∈ Icc (0 : ℝ) 2 := ⟨not_lt.mp h0, not_lt.mp h2⟩
      exact (by simpa [Real.norm_eq_abs] using hC t ht : |deriv bump t| ≤ C).trans (le_max_left _ _)

def hTwist (T u : ℝ) : ℝ := (Real.pi / 2) * bump (u / T)

def phiTwist (T : ℝ) (v : E2) : ℝ := hTwist T ((1 / 2) * Real.log ((v 0) ^ 2 + (v 1) ^ 2))

def rotTwist (T : ℝ) (v : E2) : E2 :=
  eProd (v 0 * Real.cos (phiTwist T v) - v 1 * Real.sin (phiTwist T v),
         v 0 * Real.sin (phiTwist T v) + v 1 * Real.cos (phiTwist T v))

def rotTwistInv (T : ℝ) (v : E2) : E2 :=
  eProd (v 0 * Real.cos (phiTwist T v) + v 1 * Real.sin (phiTwist T v),
        -v 0 * Real.sin (phiTwist T v) + v 1 * Real.cos (phiTwist T v))

def gTwist (T : ℝ) (v : E2) : ℝ :=
  v 0 * Real.cos (phiTwist T v) - v 1 * Real.sin (phiTwist T v)

lemma normSq_rotTwist (T : ℝ) (v : E2) :
    (rotTwist T v 0) ^ 2 + (rotTwist T v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp only [rotTwist, eProd_zero, eProd_one]
  linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.sin_sq_add_cos_sq (phiTwist T v)

lemma normSq_rotTwistInv (T : ℝ) (v : E2) :
    (rotTwistInv T v 0) ^ 2 + (rotTwistInv T v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp only [rotTwistInv, eProd_zero, eProd_one]
  linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.sin_sq_add_cos_sq (phiTwist T v)

lemma rotTwistInv_rotTwist (T : ℝ) (v : E2) : rotTwistInv T (rotTwist T v) = v := by
  have hphi : phiTwist T (rotTwist T v) = phiTwist T v := by
    simp [phiTwist, normSq_rotTwist]
  ext i
  fin_cases i
  · change rotTwistInv T (rotTwist T v) 0 = v 0
    rw [rotTwistInv, eProd_zero, hphi, rotTwist, eProd_zero, eProd_one]
    linear_combination (v 0) * Real.sin_sq_add_cos_sq (phiTwist T v)
  · change rotTwistInv T (rotTwist T v) 1 = v 1
    rw [rotTwistInv, eProd_one, hphi, rotTwist, eProd_zero, eProd_one]
    linear_combination (v 1) * Real.sin_sq_add_cos_sq (phiTwist T v)

lemma rotTwist_rotTwistInv (T : ℝ) (v : E2) : rotTwist T (rotTwistInv T v) = v := by
  have hphi : phiTwist T (rotTwistInv T v) = phiTwist T v := by
    simp [phiTwist, normSq_rotTwistInv]
  ext i
  fin_cases i
  · change rotTwist T (rotTwistInv T v) 0 = v 0
    rw [rotTwist, eProd_zero, hphi, rotTwistInv, eProd_zero, eProd_one]
    linear_combination (v 0) * Real.sin_sq_add_cos_sq (phiTwist T v)
  · change rotTwist T (rotTwistInv T v) 1 = v 1
    rw [rotTwist, eProd_one, hphi, rotTwistInv, eProd_zero, eProd_one]
    linear_combination (v 1) * Real.sin_sq_add_cos_sq (phiTwist T v)

lemma phiTwist_zero_of_le_one {T : ℝ} (hT : 0 < T) {v : E2}
    (hv : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1) : phiTwist T v = 0 := by
  rw [phiTwist, hTwist]
  suffices h : (1 / 2) * Real.log ((v 0) ^ 2 + (v 1) ^ 2) / T ≤ 0 by
    rw [bump_zero_of_le h, mul_zero]
  have hlog : Real.log ((v 0) ^ 2 + (v 1) ^ 2) ≤ 0 := by
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))) with hz | hp
    · rw [← hz, Real.log_zero]
    · exact Real.log_nonpos hp.le hv
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le

lemma phiTwist_zero_of_ge_exp {T : ℝ} (hT : 0 < T) {v : E2}
    (hv : (Real.exp (2 * T)) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2) : phiTwist T v = 0 := by
  rw [phiTwist, hTwist]
  suffices h : 2 ≤ (1 / 2) * Real.log ((v 0) ^ 2 + (v 1) ^ 2) / T by
    rw [bump_zero_of_ge h, mul_zero]
  have hpos : 0 < (Real.exp (2 * T)) ^ 2 := by positivity
  have hlog : 4 * T ≤ Real.log ((v 0) ^ 2 + (v 1) ^ 2) := by
    have h1 := Real.log_le_log hpos hv
    rw [Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith
  rw [le_div_iff₀ hT]
  linarith

lemma contDiff_phiTwist {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (phiTwist T) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : (v 0) ^ 2 + (v 1) ^ 2 < 1
  · have hU : {w : E2 | (w 0) ^ 2 + (w 1) ^ 2 < 1} ∈ 𝓝 v :=
      (isOpen_lt ((proj0.continuous.pow 2).add (proj1.continuous.pow 2))
        continuous_const).mem_nhds hv
    have hev : phiTwist T =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU] with w hw using phiTwist_zero_of_le_one hT hw.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by linarith
    have hsq : ContDiffAt ℝ ∞ (fun w : E2 ↦ (w 0) ^ 2 + (w 1) ^ 2) v :=
      ((proj0.contDiff.pow 2).add (proj1.contDiff.pow 2)).contDiffAt
    have hlog0 : ContDiffAt ℝ ∞ Real.log ((v 0) ^ 2 + (v 1) ^ 2) :=
      (Real.contDiffAt_log (n := ∞)).mpr hpos.ne'
    have hlog1 : ContDiffAt ℝ ∞ (Real.log ∘ fun w : E2 ↦ (w 0) ^ 2 + (w 1) ^ 2) v :=
      hlog0.comp v hsq
    have hlog : ContDiffAt ℝ ∞ (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log ((w 0) ^ 2 + (w 1) ^ 2)) v :=
      contDiffAt_const.mul hlog1
    have hh : ContDiff ℝ ∞ (hTwist T) :=
      contDiff_const.mul (contDiff_bump.comp (contDiff_id.div_const T))
    exact hh.contDiffAt.comp v hlog

lemma contDiff_rotTwist {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (rotTwist T) := by
  have hphi := contDiff_phiTwist hT
  exact eProd.contDiff.comp (((proj0.contDiff.mul (Real.contDiff_cos.comp hphi)).sub
    (proj1.contDiff.mul (Real.contDiff_sin.comp hphi))).prodMk
    ((proj0.contDiff.mul (Real.contDiff_sin.comp hphi)).add
      (proj1.contDiff.mul (Real.contDiff_cos.comp hphi))))

lemma contDiff_rotTwistInv {T : ℝ} (hT : 0 < T) : ContDiff ℝ ∞ (rotTwistInv T) := by
  have hphi := contDiff_phiTwist hT
  exact eProd.contDiff.comp (((proj0.contDiff.mul (Real.contDiff_cos.comp hphi)).add
    (proj1.contDiff.mul (Real.contDiff_sin.comp hphi))).prodMk
    (((proj0.contDiff.neg).mul (Real.contDiff_sin.comp hphi)).add
      (proj1.contDiff.mul (Real.contDiff_cos.comp hphi))))

lemma gTwist_grad_bounds {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hM0 : 0 < M)
    (hM : ∀ t : ℝ, |deriv bump t| ≤ M) (v : E2) :
    let T := Real.pi * M / ε + 1
    ∃ G : E2, (∀ w : E2, fderiv ℝ (gTwist T) v w = inner ℝ G w) ∧
      (1 + ε)⁻¹ ^ 2 ≤ (G 0) ^ 2 + (G 1) ^ 2 ∧
      (G 0) ^ 2 + (G 1) ^ 2 ≤ (1 - ε)⁻¹ ^ 2 := by
  intro T
  have hT : 0 < T := by positivity
  by_cases hv : (v 0) ^ 2 + (v 1) ^ 2 < 1
  · have hU : {w : E2 | (w 0) ^ 2 + (w 1) ^ 2 < 1} ∈ 𝓝 v :=
      (isOpen_lt ((proj0.continuous.pow 2).add (proj1.continuous.pow 2))
        continuous_const).mem_nhds hv
    have hev : gTwist T =ᶠ[𝓝 v] proj0 := by
      filter_upwards [hU] with w hw
      simp [gTwist, phiTwist_zero_of_le_one hT hw.le]
    refine ⟨eProd (1, 0), ?_, ?_, ?_⟩
    · intro w
      rw [hev.fderiv_eq, proj0.hasFDerivAt.fderiv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    · simp only [eProd_zero, eProd_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have h1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + ε)⁻¹ := by positivity
      nlinarith
    · simp only [eProd_zero, eProd_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have h1 : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
      nlinarith
  · have hr2 : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by linarith
    set r2 := (v 0) ^ 2 + (v 1) ^ 2
    set u := (1 / 2 : ℝ) * Real.log r2
    set s := deriv (hTwist T) u
    set ph := phiTwist T v
    set c := Real.cos ph
    set sn := Real.sin ph
    set Q := -(v 0) * sn - v 1 * c
    set G : E2 := eProd (c + s * Q * (v 0) / r2, -sn + s * Q * (v 1) / r2)
    have hphi_fd : HasFDerivAt (phiTwist T)
        ((s * (v 0) / r2) • proj0 + (s * (v 1) / r2) • proj1) v := by
      have hsq : HasFDerivAt (fun w : E2 ↦ (w 0) ^ 2 + (w 1) ^ 2)
          ((2 * v 0) • proj0 + (2 * v 1) • proj1) v := by
        have h0 := (hasDerivAt_pow 2 (v 0)).hasFDerivAt.comp v proj0.hasFDerivAt
        have h1 := (hasDerivAt_pow 2 (v 1)).hasFDerivAt.comp v proj1.hasFDerivAt
        exact (h0.add h1).congr_fderiv (by ext w; simp [mul_comm])
      have hlog : HasFDerivAt (fun w : E2 ↦ (1 / 2 : ℝ) * Real.log ((w 0) ^ 2 + (w 1) ^ 2))
          (((v 0) / r2) • proj0 + ((v 1) / r2) • proj1) v := by
        have h1 := ((Real.hasDerivAt_log hr2.ne').const_mul (1 / 2 : ℝ)).hasFDerivAt.comp v hsq
        refine h1.congr_fderiv (by ext w; simp; ring)
      have hh : HasDerivAt (hTwist T) s u :=
        ((contDiff_const.mul (contDiff_bump.comp (contDiff_id.div_const T))).differentiable
          (by simp) u).hasDerivAt
      exact (hh.hasFDerivAt.comp v hlog).congr_fderiv (by ext w; simp; ring)
    have hg_fd : HasFDerivAt (gTwist T) (innerSL ℝ (E := E2) G) v := by
      have hcos0 := (Real.hasDerivAt_cos ph).hasFDerivAt.comp v hphi_fd
      have hcos : HasFDerivAt (fun w : E2 ↦ Real.cos (phiTwist T w))
          ((-sn) • ((s * (v 0) / r2) • proj0 + (s * (v 1) / r2) • proj1)) v :=
        hcos0.congr_fderiv (by ext w; simp; ring)
      have hsin0 := (Real.hasDerivAt_sin ph).hasFDerivAt.comp v hphi_fd
      have hsin : HasFDerivAt (fun w : E2 ↦ Real.sin (phiTwist T w))
          (c • ((s * (v 0) / r2) • proj0 + (s * (v 1) / r2) • proj1)) v :=
        hsin0.congr_fderiv (by ext w; simp; ring)
      have hterm1 := proj0.hasFDerivAt.mul hcos
      have hterm2 := proj1.hasFDerivAt.mul hsin
      refine (hterm1.sub hterm2).congr_fderiv ?_
      ext w
      simp only [sub_apply, add_apply, smul_apply, proj0_apply, proj1_apply, smul_eq_mul,
        innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, G, Q, c, sn, eProd_zero, eProd_one]
      ring
    have hs_bound : |s| ≤ ε / 2 := by
      have h1 : HasDerivAt (hTwist T) ((Real.pi / 2) * (deriv bump (u / T) * (1 / T))) u := by
        have hb : HasDerivAt bump (deriv bump (u / T)) (u / T) :=
          (contDiff_bump.differentiable (by simp) _).hasDerivAt
        have hdiv : HasDerivAt (fun x : ℝ ↦ x / T) (1 / T) u :=
          (hasDerivAt_id' u).div_const T
        exact (hb.comp u hdiv).const_mul (Real.pi / 2)
      rw [show s = (Real.pi / 2) * (deriv bump (u / T) * T⁻¹) by
        simpa [one_div] using h1.deriv]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
        abs_of_pos (inv_pos.mpr hT)]
      have hbm : |deriv bump (u / T)| ≤ M := hM (u / T)
      have hT_gt : Real.pi * M / ε < T := by linarith
      have hmul : Real.pi * M < T * ε := by rwa [div_lt_iff₀ hε0] at hT_gt
      have hstep : Real.pi / 2 * (|deriv bump (u / T)| * T⁻¹) ≤ Real.pi / 2 * (M * T⁻¹) := by
        gcongr
      refine hstep.trans ?_
      rw [show Real.pi / 2 * (M * T⁻¹) = (Real.pi * M) / (2 * T) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hnormSq : (G 0) ^ 2 + (G 1) ^ 2 =
        1 + 2 * s * (v 0 * c - v 1 * sn) * Q / r2 + s ^ 2 * Q ^ 2 / r2 := by
      simp only [G, eProd_zero, eProd_one]
      have hsc : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq ph
      have hsplit : (c + s * Q * v 0 / r2) ^ 2 + (-sn + s * Q * v 1 / r2) ^ 2 =
          (sn ^ 2 + c ^ 2) + 2 * s * (v 0 * c - v 1 * sn) * Q / r2 +
          s ^ 2 * Q ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) / r2 ^ 2 := by ring
      rw [hsplit, hsc]
      have hr2_eq : (v 0) ^ 2 + (v 1) ^ 2 = r2 := rfl
      rw [hr2_eq]
      field_simp [hr2.ne']
    set P := v 0 * c - v 1 * sn
    have hPQ : P ^ 2 + Q ^ 2 = r2 := by
      dsimp only [P, Q, r2]
      linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.sin_sq_add_cos_sq ph
    have h2PQ : |2 * P * Q| ≤ r2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (P + Q), sq_nonneg (P - Q), hPQ]
    have hQ2 : Q ^ 2 ≤ r2 := by nlinarith [sq_nonneg P, hPQ]
    have hlow : 1 - ε / 2 ≤ (G 0) ^ 2 + (G 1) ^ 2 := by
      rw [hnormSq]
      have hterm : -(ε / 2) ≤ 2 * s * P * Q / r2 := by
        rw [le_div_iff₀ hr2]
        have h1 : |s * (2 * P * Q)| ≤ (ε / 2) * r2 := by
          rw [abs_mul]
          exact mul_le_mul hs_bound h2PQ (abs_nonneg _) (by linarith)
        linarith [(abs_le.mp h1).1]
      have hsqnn : 0 ≤ s ^ 2 * Q ^ 2 / r2 := by positivity
      linarith
    have hhigh : (G 0) ^ 2 + (G 1) ^ 2 ≤ 1 + ε / 2 + ε ^ 2 / 4 := by
      rw [hnormSq]
      have hterm : 2 * s * P * Q / r2 ≤ ε / 2 := by
        rw [div_le_iff₀ hr2]
        have h1 : |s * (2 * P * Q)| ≤ (ε / 2) * r2 := by
          rw [abs_mul]
          exact mul_le_mul hs_bound h2PQ (abs_nonneg _) (by linarith)
        linarith [(abs_le.mp h1).2]
      have hsqle : s ^ 2 * Q ^ 2 / r2 ≤ ε ^ 2 / 4 := by
        rw [div_le_iff₀ hr2]
        have hs2 : s ^ 2 ≤ ε ^ 2 / 4 := by have := abs_le.mp hs_bound; nlinarith
        nlinarith [sq_nonneg s, sq_nonneg Q]
      linarith
    refine ⟨G, fun w ↦ by rw [hg_fd.fderiv]; rfl, ?_, ?_⟩
    · rw [inv_pow, ← one_div, div_le_iff₀ (sq_pos_of_pos (by linarith))]
      have hmul : (1 - ε / 2) * (1 + ε) ^ 2 ≤ ((G 0) ^ 2 + (G 1) ^ 2) * (1 + ε) ^ 2 :=
        mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
      have hexp : (1 - ε / 2) * (1 + ε) ^ 2 = 1 + 3 * ε / 2 - ε ^ 3 / 2 := by ring
      have he3 : ε ^ 3 ≤ ε := by
        have h2 : ε ^ 2 ≤ 1 := by
          simpa [sq] using mul_le_mul (by linarith : ε ≤ 1) (by linarith : ε ≤ 1)
            hε0.le zero_le_one
        have h3 : ε ^ 3 = ε ^ 2 * ε := by ring
        rw [h3]; simpa using mul_le_mul_of_nonneg_right h2 hε0.le
      linarith
    · rw [inv_pow, ← one_div, le_div_iff₀ (sq_pos_of_pos (by linarith))]
      have hmul : ((G 0) ^ 2 + (G 1) ^ 2) * (1 - ε) ^ 2 ≤
          (1 + ε / 2 + ε ^ 2 / 4) * (1 - ε) ^ 2 :=
        mul_le_mul_of_nonneg_right hhigh (sq_nonneg _)
      have hexp : (1 + ε / 2 + ε ^ 2 / 4) * (1 - ε) ^ 2 =
          1 - 3 * ε / 2 + ε ^ 2 / 4 + ε ^ 4 / 4 := by ring
      have he2 : ε ^ 2 ≤ ε := by
        simpa [sq] using mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) hε0.le
      have he4 : ε ^ 4 ≤ ε ^ 2 := by
        have h4 : ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        rw [h4]
        have h1 : ε ^ 2 ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
      linarith

lemma horizontal_norm_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 100) {G ξ : E2}
    (hG_lo : (1 + ε)⁻¹ ^ 2 ≤ (G 0) ^ 2 + (G 1) ^ 2)
    (hG_hi : (G 0) ^ 2 + (G 1) ^ 2 ≤ (1 - ε)⁻¹ ^ 2)
    (hhor : ∀ v : E2, inner ℝ G v = 0 → inner ℝ ξ v = 0) :
    (1 - ε) * |inner ℝ G ξ| ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (1 + ε) * |inner ℝ G ξ| := by
  let v₀ : E2 := eProd (-(G 1), G 0)
  have hv₀ : inner ℝ G v₀ = 0 := by
    simp [v₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
  have hcross : -(ξ 0) * G 1 + ξ 1 * G 0 = 0 := by
    have := hhor v₀ hv₀
    simpa [v₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
  have hlag : (inner ℝ G ξ) ^ 2 = ((G 0) ^ 2 + (G 1) ^ 2) * ‖ξ‖ ^ 2 := by
    have hnorm := norm_sq_E2 ξ
    have hin : inner ℝ G ξ = G 0 * ξ 0 + G 1 * ξ 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hnorm, hin]
    nlinarith [sq_nonneg (-(ξ 0) * G 1 + ξ 1 * G 0)]
  have h1 : (1 - ε) ^ 2 * (inner ℝ G ξ) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [hlag, ← mul_assoc]
    have hmul : (1 - ε) ^ 2 * ((G 0) ^ 2 + (G 1) ^ 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hG_hi (sq_nonneg (1 - ε))
      have hinv : (1 - ε) ^ 2 * (1 - ε)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
      linarith
    nlinarith [sq_nonneg ‖ξ‖]
  have h2 : ‖ξ‖ ^ 2 ≤ (1 + ε) ^ 2 * (inner ℝ G ξ) ^ 2 := by
    rw [hlag, ← mul_assoc]
    have hmul : 1 ≤ (1 + ε) ^ 2 * ((G 0) ^ 2 + (G 1) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hG_lo (sq_nonneg (1 + ε))
      have hinv : (1 + ε) ^ 2 * (1 + ε)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
      linarith
    nlinarith [sq_nonneg ‖ξ‖]
  have hpos1 : 0 ≤ (1 - ε) * |inner ℝ G ξ| := mul_nonneg (by linarith) (abs_nonneg _)
  have hpos2 : 0 ≤ (1 + ε) * |inner ℝ G ξ| := mul_nonneg (by linarith) (abs_nonneg _)
  constructor
  · nlinarith [norm_nonneg ξ, sq_abs (inner ℝ G ξ)]
  · nlinarith [norm_nonneg ξ, sq_abs (inner ℝ G ξ)]

/-! ### Top-level scaled twist map on FlatTorus -/

def PhiL (T lam : ℝ) (v : E2) : E2 := lam • rotTwist T (lam⁻¹ • v)
def PhiLInv (T lam : ℝ) (v : E2) : E2 := lam • rotTwistInv T (lam⁻¹ • v)

def PsiMap (T lam L : ℝ) [Fact (0 < L)] (p : FlatTorus 1 L) : FlatTorus 1 L :=
  open scoped Classical in
  if p ∈ (FlatTorus.tChart 1 L false false).source then
    (FlatTorus.tChart 1 L false false).symm (PhiL T lam (FlatTorus.tChart 1 L false false p))
  else p

def PsiInvMap (T lam L : ℝ) [Fact (0 < L)] (p : FlatTorus 1 L) : FlatTorus 1 L :=
  open scoped Classical in
  if p ∈ (FlatTorus.tChart 1 L false false).source then
    (FlatTorus.tChart 1 L false false).symm (PhiLInv T lam (FlatTorus.tChart 1 L false false p))
  else p

lemma PsiMap_of_mem {T lam L : ℝ} [Fact (0 < L)] {p : FlatTorus 1 L}
    (hp : p ∈ (FlatTorus.tChart 1 L false false).source) :
    PsiMap T lam L p = (FlatTorus.tChart 1 L false false).symm
      (PhiL T lam (FlatTorus.tChart 1 L false false p)) := by
  unfold PsiMap; exact if_pos hp

lemma PsiMap_of_not_mem {T lam L : ℝ} [Fact (0 < L)] {p : FlatTorus 1 L}
    (hp : p ∉ (FlatTorus.tChart 1 L false false).source) :
    PsiMap T lam L p = p := by
  unfold PsiMap; exact if_neg hp

lemma PsiInvMap_of_mem {T lam L : ℝ} [Fact (0 < L)] {p : FlatTorus 1 L}
    (hp : p ∈ (FlatTorus.tChart 1 L false false).source) :
    PsiInvMap T lam L p = (FlatTorus.tChart 1 L false false).symm
      (PhiLInv T lam (FlatTorus.tChart 1 L false false p)) := by
  unfold PsiInvMap; exact if_pos hp

lemma PsiInvMap_of_not_mem {T lam L : ℝ} [Fact (0 < L)] {p : FlatTorus 1 L}
    (hp : p ∉ (FlatTorus.tChart 1 L false false).source) :
    PsiInvMap T lam L p = p := by
  unfold PsiInvMap; exact if_neg hp

def fTwist (T lam L : ℝ) [Fact (0 < L)] (p : FlatTorus 1 L) : FlatCircle 1 :=
  FlatTorus.fst 1 L (PsiMap T lam L p)

lemma PhiL_eq_self {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {v : E2}
    (hv : (lam * Real.exp (2 * T)) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2) : PhiL T lam v = v := by
  have hsq : (Real.exp (2 * T)) ^ 2 ≤ ((lam⁻¹ • v) 0) ^ 2 + ((lam⁻¹ • v) 1) ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_add, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hlam)]
    nlinarith
  have hphi := phiTwist_zero_of_ge_exp hT hsq
  ext i; fin_cases i <;> simp [PhiL, rotTwist, hphi, hlam.ne']

lemma PhiLInv_eq_self {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {v : E2}
    (hv : (lam * Real.exp (2 * T)) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2) : PhiLInv T lam v = v := by
  have hsq : (Real.exp (2 * T)) ^ 2 ≤ ((lam⁻¹ • v) 0) ^ 2 + ((lam⁻¹ • v) 1) ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_add, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hlam)]
    nlinarith
  have hphi := phiTwist_zero_of_ge_exp hT hsq
  ext i; fin_cases i <;> simp [PhiLInv, rotTwistInv, hphi, hlam.ne']

lemma PhiL_normSq {T lam : ℝ} (hlam : 0 < lam) (v : E2) :
    (PhiL T lam v 0) ^ 2 + (PhiL T lam v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  have h1 := normSq_rotTwist T (lam⁻¹ • v)
  simp only [PhiL, PiLp.smul_apply, smul_eq_mul, mul_pow] at h1 ⊢
  rw [← mul_add, h1, ← mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul]

lemma PhiLInv_normSq {T lam : ℝ} (hlam : 0 < lam) (v : E2) :
    (PhiLInv T lam v 0) ^ 2 + (PhiLInv T lam v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  have h1 := normSq_rotTwistInv T (lam⁻¹ • v)
  simp only [PhiLInv, PiLp.smul_apply, smul_eq_mul, mul_pow] at h1 ⊢
  rw [← mul_add, h1, ← mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_mul]

lemma PhiL_maps_target {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T))
    {v : E2} (hv : v ∈ (FlatTorus.tChart 1 L false false).target) :
    PhiL T lam v ∈ (FlatTorus.tChart 1 L false false).target := by
  by_cases hbig : (lam * Real.exp (2 * T)) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2
  · rwa [PhiL_eq_self hT hlam hbig]
  · push Not at hbig
    have hsq : (PhiL T lam v 0) ^ 2 + (PhiL T lam v 1) ^ 2 < (lam * Real.exp (2 * T)) ^ 2 := by
      rw [PhiL_normSq hlam]; exact hbig
    rw [FlatTorus.mem_tChart_target_iff]
    change (PhiL T lam v 0 ∈ (FlatCircle.chart0 1).target) ∧
      (PhiL T lam v 1 ∈ (FlatCircle.chart0 L).target)
    rw [FlatCircle.mem_chart0_target_iff, FlatCircle.mem_chart0_target_iff]
    have hR : 0 < lam * Real.exp (2 * T) := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg (PhiL T lam v 0), sq_nonneg (PhiL T lam v 1), hlamR₁, hL]

lemma PhiLInv_maps_target {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T))
    {v : E2} (hv : v ∈ (FlatTorus.tChart 1 L false false).target) :
    PhiLInv T lam v ∈ (FlatTorus.tChart 1 L false false).target := by
  by_cases hbig : (lam * Real.exp (2 * T)) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2
  · rwa [PhiLInv_eq_self hT hlam hbig]
  · push Not at hbig
    have hsq : (PhiLInv T lam v 0) ^ 2 + (PhiLInv T lam v 1) ^ 2 <
        (lam * Real.exp (2 * T)) ^ 2 := by
      rw [PhiLInv_normSq hlam]; exact hbig
    rw [FlatTorus.mem_tChart_target_iff]
    change (PhiLInv T lam v 0 ∈ (FlatCircle.chart0 1).target) ∧
      (PhiLInv T lam v 1 ∈ (FlatCircle.chart0 L).target)
    rw [FlatCircle.mem_chart0_target_iff, FlatCircle.mem_chart0_target_iff]
    have hR : 0 < lam * Real.exp (2 * T) := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith [sq_nonneg (PhiLInv T lam v 0), sq_nonneg (PhiLInv T lam v 1), hlamR₁, hL]

lemma closedBall_subset_chart00 {T lam L : ℝ} [Fact (0 < L)] (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T)) :
    Metric.closedBall (0 : E2) (lam * Real.exp (2 * T)) ⊆
      (FlatTorus.tChart 1 L false false).target := by
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have h0 := abs_le.mp ((abs_coord0_le_norm v).trans hv)
  have h1 := abs_le.mp ((abs_coord1_le_norm v).trans hv)
  rw [FlatTorus.mem_tChart_target_iff]
  change (v 0 ∈ (FlatCircle.chart0 1).target) ∧ (v 1 ∈ (FlatCircle.chart0 L).target)
  rw [FlatCircle.mem_chart0_target_iff, FlatCircle.mem_chart0_target_iff]
  have hR : 0 < lam * Real.exp (2 * T) := by positivity
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma PsiMap_left_inv {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T))
    (p : FlatTorus 1 L) : PsiInvMap T lam L (PsiMap T lam L p) = p := by
  set c0 := FlatTorus.tChart 1 L false false
  by_cases hps : p ∈ c0.source
  · have ht := PhiL_maps_target hT hlam hlamR₁ hL (c0.map_source hps)
    have hms : c0.symm (PhiL T lam (c0 p)) ∈ c0.source := c0.map_target ht
    rw [PsiMap_of_mem hps, PsiInvMap_of_mem hms, c0.right_inv ht]
    have hinv : PhiLInv T lam (PhiL T lam (c0 p)) = c0 p := by
      simp [PhiL, PhiLInv, smul_smul, inv_mul_cancel₀ hlam.ne', rotTwistInv_rotTwist,
        mul_inv_cancel₀ hlam.ne']
    rw [hinv, c0.left_inv hps]
  · rw [PsiMap_of_not_mem hps, PsiInvMap_of_not_mem hps]

lemma PsiMap_right_inv {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T))
    (p : FlatTorus 1 L) : PsiMap T lam L (PsiInvMap T lam L p) = p := by
  set c0 := FlatTorus.tChart 1 L false false
  by_cases hps : p ∈ c0.source
  · have ht := PhiLInv_maps_target hT hlam hlamR₁ hL (c0.map_source hps)
    have hms : c0.symm (PhiLInv T lam (c0 p)) ∈ c0.source := c0.map_target ht
    rw [PsiInvMap_of_mem hps, PsiMap_of_mem hms, c0.right_inv ht]
    have hinv : PhiL T lam (PhiLInv T lam (c0 p)) = c0 p := by
      simp [PhiL, PhiLInv, smul_smul, inv_mul_cancel₀ hlam.ne', rotTwist_rotTwistInv,
        mul_inv_cancel₀ hlam.ne']
    rw [hinv, c0.left_inv hps]
  · rw [PsiInvMap_of_not_mem hps, PsiMap_of_not_mem hps]

lemma contMDiff_PsiMap {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T)) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (PsiMap T lam L) := by
  intro p
  set c0 := FlatTorus.tChart 1 L false false
  have hc0_atlas : c0 ∈ atlas E2 (FlatTorus 1 L) :=
    (FlatTorus.mem_atlas_iff 1 L c0).mpr ⟨false, false, rfl⟩
  by_cases hps : p ∈ c0.source
  · have hPhiL_cd : ContDiff ℝ ∞ (PhiL T lam) :=
      ((contDiff_rotTwist hT).comp (contDiff_id.const_smul lam⁻¹)).const_smul lam
    have hev : PsiMap T lam L =ᶠ[𝓝 p] fun x ↦ FlatTorus.mk 1 L (PhiL T lam (c0 x)) := by
      filter_upwards [c0.open_source.mem_nhds hps] with x hx
      rw [PsiMap_of_mem hx, FlatTorus.tChart_symm_eq_mk]
    have hch_cd : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c0 p := by
      rw [contMDiffAt_iff]
      refine ⟨c0.continuousAt hps, ?_⟩
      have hy2 := mem_chart_source E2 p
      have htr : chartAt E2 p p ∈ ((chartAt E2 p).symm.trans c0).source :=
        ⟨(chartAt E2 p).map_source hy2, by simpa [(chartAt E2 p).left_inv hy2] using hps⟩
      obtain ⟨c, hc⟩ := FlatTorus.trans_eventuallyEq_add 1 L
        (chart_mem_atlas E2 p) hc0_atlas htr
      exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
        (by simpa [Function.comp_def, chartAt_self_eq] using hc)).contDiffWithinAt
    have hcomp : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞
        (fun x ↦ FlatTorus.mk 1 L (PhiL T lam (c0 x))) p :=
      ((FlatTorus.contMDiff_mk 1 L _).comp _ (contMDiff_iff_contDiff.mpr hPhiL_cd _)).comp p hch_cd
    exact hcomp.congr_of_eventuallyEq hev
  · let K := Metric.closedBall (0 : E2) (lam * Real.exp (2 * T))
    have hK_sub := closedBall_subset_chart00 hlam hlamR₁ hL
    have hW2_open : IsOpen (c0.symm '' K)ᶜ :=
      ((isCompact_closedBall (0 : E2) (lam * Real.exp (2 * T))).image_of_continuousOn
        (c0.continuousOn_symm.mono hK_sub)).isClosed.isOpen_compl
    have hpW2 : p ∈ (c0.symm '' K)ᶜ := fun ⟨v, hvK, hvp⟩ ↦ hps (hvp ▸ c0.map_target (hK_sub hvK))
    have hev : PsiMap T lam L =ᶠ[𝓝 p] id := by
      filter_upwards [hW2_open.mem_nhds hpW2] with x hx
      classical
      by_cases hxs : x ∈ c0.source
      · rw [PsiMap_of_mem hxs]
        have hnotK : c0 x ∉ K := fun hmem ↦ hx ⟨c0 x, hmem, c0.left_inv hxs⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotK
        have hsq : (lam * Real.exp (2 * T)) ^ 2 ≤ (c0 x 0) ^ 2 + (c0 x 1) ^ 2 := by
          have hn := norm_sq_E2 (c0 x)
          have hpos : 0 < lam * Real.exp (2 * T) := by positivity
          nlinarith [norm_nonneg (c0 x)]
        rw [PhiL_eq_self hT hlam hsq, c0.left_inv hxs]; rfl
      · exact PsiMap_of_not_mem hxs
    exact contMDiffAt_id.congr_of_eventuallyEq hev

lemma continuous_PsiInvMap {T lam L : ℝ} [Fact (0 < L)] (hT : 0 < T) (hlam : 0 < lam)
    (hlamR₁ : lam * Real.exp (2 * T) ≤ 1 / 16) (hL : L = 4 * lam * Real.exp (2 * T)) :
    Continuous (PsiInvMap T lam L) := by
  rw [continuous_iff_continuousAt]
  intro p
  set c0 := FlatTorus.tChart 1 L false false
  by_cases hps : p ∈ c0.source
  · have hPhiLInv_cont : Continuous (PhiLInv T lam) :=
      ((contDiff_rotTwistInv hT).continuous.comp (continuous_id.const_smul lam⁻¹)).const_smul lam
    have hev : PsiInvMap T lam L =ᶠ[𝓝 p] fun x ↦ FlatTorus.mk 1 L (PhiLInv T lam (c0 x)) := by
      filter_upwards [c0.open_source.mem_nhds hps] with x hx
      rw [PsiInvMap_of_mem hx, FlatTorus.tChart_symm_eq_mk]
    exact (((FlatTorus.continuous_mk 1 L).comp hPhiLInv_cont).continuousAt.comp
      (c0.continuousAt hps)).congr hev.symm
  · let K := Metric.closedBall (0 : E2) (lam * Real.exp (2 * T))
    have hK_sub := closedBall_subset_chart00 hlam hlamR₁ hL
    have hW2_open : IsOpen (c0.symm '' K)ᶜ :=
      ((isCompact_closedBall (0 : E2) (lam * Real.exp (2 * T))).image_of_continuousOn
        (c0.continuousOn_symm.mono hK_sub)).isClosed.isOpen_compl
    have hpW2 : p ∈ (c0.symm '' K)ᶜ := fun ⟨v, hvK, hvp⟩ ↦ hps (hvp ▸ c0.map_target (hK_sub hvK))
    have hev : PsiInvMap T lam L =ᶠ[𝓝 p] id := by
      filter_upwards [hW2_open.mem_nhds hpW2] with x hx
      classical
      by_cases hxs : x ∈ c0.source
      · rw [PsiInvMap_of_mem hxs]
        have hnotK : c0 x ∉ K := fun hmem ↦ hx ⟨c0 x, hmem, c0.left_inv hxs⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotK
        have hsq : (lam * Real.exp (2 * T)) ^ 2 ≤ (c0 x 0) ^ 2 + (c0 x 1) ^ 2 := by
          have hn := norm_sq_E2 (c0 x)
          have hpos : 0 < lam * Real.exp (2 * T) := by positivity
          nlinarith [norm_nonneg (c0 x)]
        rw [PhiLInv_eq_self hT hlam hsq, c0.left_inv hxs]; rfl
      · exact PsiInvMap_of_not_mem hxs
    exact continuousAt_id.congr hev.symm

lemma fTwist_grad_exists {ε M lam L : ℝ} [Fact (0 < L)]
    (hε0 : 0 < ε) (hε1 : ε < 1 / 100) (hM0 : 0 < M) (hM : ∀ t : ℝ, |deriv bump t| ≤ M)
    (hlam : 0 < lam) (hlamR₁ : lam * Real.exp (2 * (Real.pi * M / ε + 1)) ≤ 1 / 16)
    (hL : L = 4 * lam * Real.exp (2 * (Real.pi * M / ε + 1)))
    (x : FlatTorus 1 L) :
    let T := Real.pi * M / ε + 1
    ∃ G : E2,
      (∀ w : TangentSpace 𝓘(ℝ, E2) x,
        tsToModel (fTwist T lam L x)
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (fTwist T lam L) x w) = inner ℝ G (tsToModel x w)) ∧
      (1 + ε)⁻¹ ^ 2 ≤ (G 0) ^ 2 + (G 1) ^ 2 ∧
      (G 0) ^ 2 + (G 1) ^ 2 ≤ (1 - ε)⁻¹ ^ 2 := by
  intro T
  have hT : 0 < T := by positivity
  set c0 := FlatTorus.tChart 1 L false false
  have hc0_atlas : c0 ∈ atlas E2 (FlatTorus 1 L) :=
    (FlatTorus.mem_atlas_iff 1 L c0).mpr ⟨false, false, rfl⟩
  by_cases hxs : x ∈ c0.source
  · obtain ⟨G, hG_fd, hG_lo, hG_hi⟩ := gTwist_grad_bounds hε0 hε1 hM0 hM (lam⁻¹ • c0 x)
    refine ⟨G, ?_, hG_lo, hG_hi⟩
    have hev : fTwist T lam L =ᶠ[𝓝 x]
        fun z ↦ FlatCircle.mk 1 (lam * gTwist T (lam⁻¹ • c0 z)) := by
      filter_upwards [c0.open_source.mem_nhds hxs] with z hz
      rw [fTwist, PsiMap_of_mem hz, FlatTorus.tChart_symm_eq_mk, FlatTorus.fst_mk]
      simp only [PhiL, PiLp.smul_apply, smul_eq_mul, rotTwist, gTwist, eProd_zero]; rfl
    have hch_has : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) c0 x
        ((modelToTS (c0 x)).comp (tsToModel x)) := by
      refine ⟨c0.continuousAt hxs, ?_⟩
      have hy2 := mem_chart_source E2 x
      have htr : chartAt E2 x x ∈ ((chartAt E2 x).symm.trans c0).source :=
        ⟨(chartAt E2 x).map_source hy2, by simpa [(chartAt E2 x).left_inv hy2] using hxs⟩
      obtain ⟨c, hc⟩ := FlatTorus.trans_eventuallyEq_add 1 L
        (chart_mem_atlas E2 x) hc0_atlas htr
      exact ((hasFDerivAt_add_const _ c).congr_of_eventuallyEq
        (by simpa [Function.comp_def, writtenInExtChartAt, chartAt_self_eq]
          using hc)).hasFDerivWithinAt
    have hg_cd : ContDiff ℝ ∞ (gTwist T) :=
      (proj0.contDiff.mul (Real.contDiff_cos.comp (contDiff_phiTwist hT))).sub
        (proj1.contDiff.mul (Real.contDiff_sin.comp (contDiff_phiTwist hT)))
    have hg_has : HasFDerivAt (fun v : E2 ↦ lam * gTwist T (lam⁻¹ • v))
        (innerSL ℝ (E := E2) G) (c0 x) := by
      have h1 : HasFDerivAt (gTwist T) (innerSL ℝ (E := E2) G) (lam⁻¹ • c0 x) :=
        ((hg_cd.differentiable (by simp) (lam⁻¹ • c0 x)).hasFDerivAt).congr_fderiv
          (by ext u; exact hG_fd u)
      have h2 : HasFDerivAt (fun v : E2 ↦ lam⁻¹ • v)
          (lam⁻¹ • ContinuousLinearMap.id ℝ E2) (c0 x) :=
        (hasFDerivAt_id (𝕜 := ℝ) (c0 x)).const_smul lam⁻¹
      exact ((h1.comp (c0 x) h2).const_mul lam).congr_fderiv
        (by ext u; simp [hlam.ne'])
    have hfx : fTwist T lam L x = FlatCircle.mk 1 (lam * gTwist T (lam⁻¹ • c0 x)) := hev.eq_of_nhds
    have hcomp := ((FlatCircle.hasMFDerivAt_mk 1 (lam * gTwist T (lam⁻¹ • c0 x))).comp
      (c0 x) hg_has.hasMFDerivAt).comp x hch_has
    have hmf := (hcomp.congr_of_eventuallyEq hev).mfderiv
    intro w
    rw [hmf]
    rfl
  · let K := Metric.closedBall (0 : E2) (lam * Real.exp (2 * T))
    have hK_sub := closedBall_subset_chart00 hlam hlamR₁ hL
    have hW2_open : IsOpen (c0.symm '' K)ᶜ :=
      ((isCompact_closedBall (0 : E2) (lam * Real.exp (2 * T))).image_of_continuousOn
        (c0.continuousOn_symm.mono hK_sub)).isClosed.isOpen_compl
    have hxW2 : x ∈ (c0.symm '' K)ᶜ := fun ⟨v, hvK, hvx⟩ ↦ hxs (hvx ▸ c0.map_target (hK_sub hvK))
    have hev : fTwist T lam L =ᶠ[𝓝 x] FlatTorus.fst 1 L := by
      filter_upwards [hW2_open.mem_nhds hxW2] with z hz
      by_cases hzs : z ∈ c0.source
      · rw [fTwist, PsiMap_of_mem hzs]
        have hnotK : c0 z ∉ K := fun hmem ↦ hz ⟨c0 z, hmem, c0.left_inv hzs⟩
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnotK
        have hsq : (lam * Real.exp (2 * T)) ^ 2 ≤ (c0 z 0) ^ 2 + (c0 z 1) ^ 2 := by
          have hn := norm_sq_E2 (c0 z)
          have hpos : 0 < lam * Real.exp (2 * T) := by positivity
          nlinarith [norm_nonneg (c0 z)]
        rw [PhiL_eq_self hT hlam hsq, c0.left_inv hzs]
      · rw [fTwist, PsiMap_of_not_mem hzs]
    refine ⟨eProd (1, 0), ?_, ?_, ?_⟩
    · intro w
      have hmf := ((FlatTorus.hasMFDerivAt_fst 1 L x).congr_of_eventuallyEq hev).mfderiv
      rw [hmf]
      change (tsToModel x w) 0 = inner ℝ (eProd (1, 0)) (tsToModel x w)
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    · simp only [eProd_zero, eProd_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have h1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : 0 ≤ (1 + ε)⁻¹ := by positivity
      nlinarith
    · simp only [eProd_zero, eProd_one, one_pow, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have h1 : 1 ≤ (1 - ε)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
      nlinarith

theorem counterexample_for_all_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    ∀ δ : ℝ, 0 < δ →
    ∃ (L : ℝ) (_ : Fact (0 < L)) (f : FlatTorus 1 L → FlatCircle 1)
      (a b : ℝ) (γ : ℝ → FlatTorus 1 L),
      OMA.S_mo_428600.IsEpsAlmostRiemannianProperSubmersion E2 ℝ ε f ∧
      (∀ y : FlatCircle 1, ConnectedSpace (f ⁻¹' {y})) ∧
      a < b ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ γ ∧
      (∀ t ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ t 1‖ = 1) ∧
      pathELength 𝓘(ℝ, E2) γ a b = edist (γ a) (γ b) ∧
      γ a ≠ γ b ∧
      f (γ a) = FlatCircle.mk 1 0 ∧ f (γ b) = FlatCircle.mk 1 0 ∧
      OMA.S_mo_428600.IsEpsAlmostOrthogonalToFiber E2 ℝ ε f (γ a)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ a 1) ∧
      (∀ t ∈ Icc a b, edist (f (γ t)) (FlatCircle.mk 1 0) < ENNReal.ofReal δ) := by
  intro δ hδ
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_bump
  let T : ℝ := Real.pi * M / ε + 1
  have hT : 0 < T := by positivity
  let R₁ : ℝ := Real.exp (2 * T)
  let Rstar : ℝ := Real.exp T
  have hR₁_pos : 0 < R₁ := Real.exp_pos _
  have hRstar_pos : 0 < Rstar := Real.exp_pos _
  have hRstar_lt_R₁ : Rstar < R₁ := Real.exp_lt_exp.mpr (by linarith)
  let lam : ℝ := min (1 / (16 * R₁)) (δ / (2 * Rstar))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamR₁ : lam * R₁ ≤ 1 / 16 := by
    have h1 : lam ≤ 1 / (16 * R₁) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hR₁_pos.le
    have h3 : 1 / (16 * R₁) * R₁ = 1 / 16 := by field_simp [hR₁_pos.ne']
    linarith
  have hlamRstar : lam * Rstar ≤ δ / 2 := by
    have h1 : lam ≤ δ / (2 * Rstar) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hRstar_pos.le
    have h3 : δ / (2 * Rstar) * Rstar = δ / 2 := by field_simp [hRstar_pos.ne']
    linarith
  let L : ℝ := 4 * lam * R₁
  have hL_pos : 0 < L := by positivity
  let : Fact (0 < L) := ⟨hL_pos⟩
  have hL_eq : L = 4 * lam * Real.exp (2 * T) := rfl
  let f := fTwist T lam L
  have hPsi_smooth := contMDiff_PsiMap (L := L) hT hlam hlamR₁ hL_eq
  have hPsiInv_cont := continuous_PsiInvMap (L := L) hT hlam hlamR₁ hL_eq
  have hf_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f :=
    (FlatTorus.contMDiff_fst 1 L).comp hPsi_smooth
  have hgrad := fTwist_grad_exists (L := L) hε0 hε1 hM0 hM hlam hlamR₁ hL_eq
  have hf_surj : ∀ x : FlatTorus 1 L, Function.Surjective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x) := by
    intro x y
    obtain ⟨G, hG, hG_lo, _⟩ := hgrad x
    have hG_pos : 0 < (G 0) ^ 2 + (G 1) ^ 2 := lt_of_lt_of_le (by positivity) hG_lo
    let w : TangentSpace 𝓘(ℝ, E2) x :=
      modelToTS x ((tsToModel (f x) y / ((G 0) ^ 2 + (G 1) ^ 2)) • G)
    refine ⟨w, ?_⟩
    change tsToModel (f x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x w) = tsToModel (f x) y
    have hts : tsToModel x w = (tsToModel (f x) y / ((G 0) ^ 2 + (G 1) ^ 2)) • G := rfl
    rw [hG w, hts, inner_smul_right]
    have hGG : inner ℝ G G = (G 0) ^ 2 + (G 1) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_sq_E2]
    rw [hGG]
    field_simp [hG_pos.ne']
  have hf_bounds : ∀ (x : FlatTorus 1 L) (ξ : TangentSpace 𝓘(ℝ, E2) x),
      (∀ v : TangentSpace 𝓘(ℝ, E2) x,
        mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x v = 0 → inner ℝ ξ v = 0) →
      (1 - ε) * ‖mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x ξ‖ ≤ ‖ξ‖ ∧
      ‖ξ‖ ≤ (1 + ε) * ‖mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x ξ‖ := by
    intro x ξ hhor
    obtain ⟨G, hG, hG_lo, hG_hi⟩ := hgrad x
    have hhor' : ∀ v : E2, inner ℝ G v = 0 → inner ℝ (tsToModel x ξ) v = 0 := by
      intro v hv
      have hzero : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x (modelToTS x v) = 0 := by
        change tsToModel (f x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) f x (modelToTS x v)) = 0
        rw [hG]; exact hv
      exact hhor (modelToTS x v) hzero
    have hb := horizontal_norm_bounds hε0 hε1 hG_lo hG_hi hhor'
    rw [FlatCircle.norm_tangent, FlatTorus.norm_tangent, hG ξ, Real.norm_eq_abs]
    exact hb
  have hfib_conn : ∀ y : FlatCircle 1, ConnectedSpace (f ⁻¹' {y}) := by
    intro y
    let eFib : FlatCircle L ≃ₜ (f ⁻¹' {y}) :=
      { toFun := fun θ ↦ ⟨PsiInvMap T lam L (FlatTorus.pair 1 L y θ), by
          simp [f, fTwist, PsiMap_right_inv hT hlam hlamR₁ hL_eq]⟩
        invFun := fun p ↦ FlatTorus.snd 1 L (PsiMap T lam L p.1)
        left_inv := fun θ ↦ by simp [PsiMap_right_inv hT hlam hlamR₁ hL_eq]
        right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (by
          change PsiInvMap T lam L
            (FlatTorus.pair 1 L y (FlatTorus.snd 1 L (PsiMap T lam L q))) = q
          have hp : y = FlatTorus.fst 1 L (PsiMap T lam L q) := hq.symm
          rw [hp, FlatTorus.pair_fst_snd, PsiMap_left_inv hT hlam hlamR₁ hL_eq])
        continuous_toFun :=
          (hPsiInv_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk
            (fun θ ↦ by
              change fTwist T lam L (PsiInvMap T lam L (FlatTorus.pair 1 L y θ)) = y
              simp [fTwist, PsiMap_right_inv hT hlam hlamR₁ hL_eq])
        continuous_invFun :=
          continuous_snd.comp (hPsi_smooth.continuous.comp continuous_subtype_val) }
    exact eFib.connectedSpace_iff.mp inferInstance
  let r : ℝ := lam * Rstar
  have hr0 : 0 < r := by positivity
  have hr_le : r ≤ 1 / 8 := by
    have : lam * Rstar < lam * R₁ := mul_lt_mul_of_pos_left hRstar_lt_R₁ hlam
    linarith
  let γ : ℝ → FlatTorus 1 L := fun t ↦ FlatTorus.mk 1 L (eProd (t, 0))
  obtain ⟨hγ_cd, hγ_norm, hγ_short⟩ := horizontal_shortest_path L hr0 hr_le
  have hγ_ne : γ 0 ≠ γ r := by
    intro h
    have h1 : FlatCircle.mk 1 0 = FlatCircle.mk 1 r := congrArg (FlatTorus.fst 1 L) h
    have hmem : r ∈ Ico (0 : ℝ) 1 := ⟨hr0.le, by linarith⟩
    have hr_zero : r = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp h1.symm
    linarith
  set c0 := FlatTorus.tChart 1 L false false
  have hf_on_seg : ∀ t ∈ Icc 0 r,
      f (γ t) = FlatCircle.mk 1 (t * Real.cos (phiTwist T (eProd (t / lam, 0)))) := by
    intro t ht
    have ht_in : eProd (t, 0) ∈ c0.target := by
      rw [FlatTorus.mem_tChart_target_iff]
      change (eProd (t, 0) 0 ∈ (FlatCircle.chart0 1).target) ∧
        (eProd (t, 0) 1 ∈ (FlatCircle.chart0 L).target)
      rw [FlatCircle.mem_chart0_target_iff, FlatCircle.mem_chart0_target_iff]
      simp only [eProd_zero, eProd_one]
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩⟩
    have hγ_in : γ t ∈ c0.source := c0.map_target ht_in
    have hch : c0 (γ t) = eProd (t, 0) := c0.right_inv ht_in
    rw [show f (γ t) = FlatTorus.fst 1 L (PsiMap T lam L (γ t)) from rfl,
      PsiMap_of_mem hγ_in, hch, FlatTorus.tChart_symm_eq_mk, FlatTorus.fst_mk]
    simp only [PhiL, PiLp.smul_apply, smul_eq_mul, rotTwist, eProd_zero, eProd_one]
    have hsm : lam⁻¹ • eProd (t, 0) = eProd (t / lam, 0) := by
      ext i; fin_cases i <;> simp [div_eq_inv_mul]
    rw [hsm]
    simp [div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne']
  have hf_a : f (γ 0) = FlatCircle.mk 1 0 := by
    rw [hf_on_seg 0 (left_mem_Icc.mpr hr0.le), zero_mul]
  have hf_b : f (γ r) = FlatCircle.mk 1 0 := by
    rw [hf_on_seg r (right_mem_Icc.mpr hr0.le)]
    have hdiv : r / lam = Rstar := mul_div_cancel_left₀ Rstar hlam.ne'
    have hphi : phiTwist T (eProd (Rstar, 0)) = Real.pi / 2 := by
      simp only [phiTwist, eProd_zero, eProd_one, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hlog : (1 / 2 : ℝ) * Real.log (Rstar ^ 2) = T := by
        rw [Real.log_pow, Real.log_exp]; push_cast; ring
      rw [hlog, hTwist, div_self hT.ne', bump_one, mul_one]
    rw [hdiv, hphi, Real.cos_pi_div_two, mul_zero]
  have horth : OMA.S_mo_428600.IsEpsAlmostOrthogonalToFiber E2 ℝ ε f (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1) := by
    have hne : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1 ≠ 0 := by
      intro hz; have := hγ_norm 0; rw [hz, norm_zero] at this; norm_num at this
    refine ⟨hne, fun v hv hfv ↦ ?_⟩
    have h0_target : eProd (0, 0) ∈ c0.target := by
      rw [FlatTorus.mem_tChart_target_iff]
      change (eProd (0, 0) 0 ∈ (FlatCircle.chart0 1).target) ∧
        (eProd (0, 0) 1 ∈ (FlatCircle.chart0 L).target)
      rw [FlatCircle.mem_chart0_target_iff, FlatCircle.mem_chart0_target_iff]
      simp only [eProd_zero, eProd_one]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
    have hγ0_in : γ 0 ∈ c0.source := c0.map_target h0_target
    have hf_near0 : f =ᶠ[𝓝 (γ 0)] FlatTorus.fst 1 L := by
      have hball : {z : FlatTorus 1 L | z ∈ c0.source ∧
          (c0 z 0) ^ 2 + (c0 z 1) ^ 2 < lam ^ 2} ∈ 𝓝 (γ 0) := by
        have hch0 : c0 (γ 0) = eProd (0, 0) := c0.right_inv h0_target
        have hopen : IsOpen {w : E2 | (w 0) ^ 2 + (w 1) ^ 2 < lam ^ 2} :=
          isOpen_lt ((proj0.continuous.pow 2).add (proj1.continuous.pow 2)) continuous_const
        have hmem : c0 (γ 0) ∈ {w : E2 | (w 0) ^ 2 + (w 1) ^ 2 < lam ^ 2} := by
          simp [hch0, hlam]
        exact Filter.inter_mem (c0.open_source.mem_nhds hγ0_in)
          ((c0.continuousAt hγ0_in).preimage_mem_nhds (hopen.mem_nhds hmem))
      filter_upwards [hball] with z ⟨hzs, hzlt⟩
      have hsq : ((lam⁻¹ • c0 z) 0) ^ 2 + ((lam⁻¹ • c0 z) 1) ^ 2 ≤ 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow]
        rw [← mul_add, inv_pow, ← div_eq_inv_mul, div_le_one (sq_pos_of_pos hlam)]
        exact hzlt.le
      have hphi := phiTwist_zero_of_le_one hT hsq
      have hPhi_id : PhiL T lam (c0 z) = c0 z := by
        ext i; fin_cases i <;> simp [PhiL, rotTwist, hphi, hlam.ne']
      rw [show f z = FlatTorus.fst 1 L (PsiMap T lam L z) from rfl,
        PsiMap_of_mem hzs, hPhi_id, c0.left_inv hzs]
    have hfv0 : (tsToModel (γ 0) v) 0 = 0 := by
      have hmf := ((FlatTorus.hasMFDerivAt_fst 1 L (γ 0)).congr_of_eventuallyEq hf_near0).mfderiv
      rw [hmf] at hfv
      exact congrArg (tsToModel (FlatTorus.fst 1 L (γ 0))) hfv
    have hγ0_deriv : tsToModel (γ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1) = eProd (1, 0) := by
      have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞ (fun t : ℝ ↦ eProd (t, 0)) :=
        contMDiff_iff_contDiff.mpr (eProd.contDiff.comp (contDiff_id.prodMk contDiff_const))
      have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 =
          (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (FlatTorus.mk 1 L) (eProd (0, 0))).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun u : ℝ ↦ eProd (u, 0)) 0) :=
        mfderiv_comp (0 : ℝ) ((FlatTorus.contMDiff_mk 1 L _).mdifferentiableAt (by simp))
          (hline.mdifferentiable (by simp) 0)
      change tsToModel (FlatTorus.mk 1 L (eProd (0, 0))) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, FlatTorus.mfderiv_mk_apply, mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun u : ℝ ↦ eProd (u, 0))
          (eProd.toContinuousLinearMap.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) 0 :=
        eProd.hasFDerivAt.comp 0
          ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ)))
      rw [hfd.fderiv]; rfl
    have hinner : inner ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1) v = 0 := by
      rw [FlatTorus.inner_tangent, hγ0_deriv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hfv0]
    have hang : InnerProductGeometry.angle (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) γ 0 1) v = Real.pi / 2 := by
      rw [InnerProductGeometry.angle, hinner, zero_div, Real.arccos_zero]
    simpa [hang] using hε0
  have himg : ∀ t ∈ Icc 0 r, edist (f (γ t)) (FlatCircle.mk 1 0) < ENNReal.ofReal δ := by
    intro t ht
    rw [hf_on_seg t ht]
    refine (FlatCircle.edist_mk_zero_le 1 _).trans_lt ?_
    have habs : |t * Real.cos (phiTwist T (eProd (t / lam, 0)))| ≤ δ / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hcos : |Real.cos (phiTwist T (eProd (t / lam, 0)))| ≤ 1 := Real.abs_cos_le_one _
      have htr : t ≤ δ / 2 := ht.2.trans hlamRstar
      nlinarith [ht.1, hcos]
    exact (ENNReal.ofReal_le_ofReal habs).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
  exact ⟨L, inferInstance, f, 0, r, γ,
    ⟨hf_smooth, hf_smooth.continuous.isProperMap, hf_surj, hf_bounds⟩,
    hfib_conn, hr0, hγ_cd, fun t _ ↦ hγ_norm t, hγ_short, hγ_ne, hf_a, hf_b, horth, himg⟩

end

end MO428600

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428600.main) := by
  intro hmain
  obtain ⟨δ, hδ, hδ_prop⟩ := hmain (1 / 200) (by norm_num) (by norm_num)
    ℝ (MO428600.FlatCircle 1) 1 zero_lt_one (MO428600.FlatCircle.isFlat 1)
  obtain ⟨L, hL, f, a, b, γ, hf, hconn, hab, hγ_cd, hγ_norm, hγ_short, hγ_ne, hfa, hfb, horth,
    himg⟩ := MO428600.counterexample_for_all_eps (1 / 200) (by norm_num) (by norm_num) δ hδ
  exact hδ_prop MO428600.E2 (MO428600.FlatTorus 1 L) 2 (by norm_num)
    (MO428600.FlatTorus.isFlat 1 L) f hf hconn (MO428600.FlatCircle.mk 1 0) a b γ
    hab hγ_cd hγ_norm hγ_short hγ_ne hfa hfb horth himg
