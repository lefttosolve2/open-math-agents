import OMAStatements.S_mo_314701
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Mathoverflow314701

open MeasureTheory Bundle Filter Set Manifold Function
open scoped Manifold ContDiff Bundle Topology ENNReal

private noncomputable instance fastTangentTop (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)) :=
  inferInstance

private noncomputable instance fastTangentFB (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    FiberBundle (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) :=
  inferInstance

private instance fastTangentVB (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) :=
  inferInstance

private instance fastTangentCMD (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) (𝓡 n) :=
  inferInstance

private noncomputable instance fastBilinTop (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    TopologicalSpace (TotalSpace
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ)) :=
  inferInstance

private noncomputable instance fastBilinFB (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    FiberBundle (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) :=
  inferInstance

private instance fastBilinVB (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) :=
  inferInstance

private instance fastBilinCMD (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) (𝓡 n) :=
  inferInstance

private lemma inf_ne : (∞ : ℕ∞ω) ≠ 0 := by simp

private lemma le_inf {k : ℕ∞} : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top

private lemma pi2_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private lemma pi8_pos : 0 < 8 * Real.pi := mul_pos (by norm_num) Real.pi_pos
private lemma r3_nn : (0 : ℝ) ≤ 3 := by norm_num

private instance fastManifold1 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) le_inf

private instance fastManifold2 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) le_inf

private instance fastRiem1 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) := IsContMDiffRiemannianBundle.of_le (n := ∞) le_inf

private instance fastRiem0 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] :
    IsContMDiffRiemannianBundle (𝓡 n) 0 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) := IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le

/-! ### Section 1: Riemannian curvature, volume, Gamma-Stirling, and low-dimension bounds -/

/-- A vector field on a smooth `n`-manifold is `C^∞` as a section of the tangent bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- Riemann curvature operator `R(X, Y) Z = cov_X(cov_Y Z) - cov_Y(cov_X Z) - cov_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y : M => cov Z y (Y y)) x (X x) - cov (fun y : M => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- A connection `cov` on `T M` is Levi-Civita if it is metric-compatible and torsion-free. -/
def IsLeviCivitaConnection (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  cov.IsMetricCompatible ∧ cov.torsion = 0

/-- A family `E` of `n` smooth vector fields forming an orthonormal basis of `T_x M` at `x`. -/
def IsSmoothOrthonormalFrameAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) : Prop :=
  (∀ i : Fin n, IsSmoothVectorField n (E i)) ∧
    ∀ i j : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ (E i x) (E j x) = if i = j then 1 else 0

/-- The Ricci curvature quadratic form `Ric_x(V_x, V_x) = ∑_i ⟪R(E_i, V) V, E_i⟫_x` at `x`. -/
noncomputable def ricciQuadratic (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y)
    (V : (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ i : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov (E i) V V x) (E i x)

/-- The scalar curvature `scal(x) = ∑_j Ric_x(E_j(x), E_j(x))` at `x`. -/
noncomputable def scalarCurvatureAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ j : Fin n, ricciQuadratic n cov E (E j) x

/-- Levi-Civita curvature regime with `sec ≥ 0`, `r_lo · g ≤ Ric ≤ r_hi · g`, and `scal ≥ s₀`. -/
def HasCurvatureRegime (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] (r_lo r_hi s₀ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧
    (∀ (X Y : (y : M) → TangentSpace (𝓡 n) y),
      IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M,
        0 ≤ @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x)) ∧
    ∀ (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y), IsSmoothOrthonormalFrameAt n x E →
      (∀ V : (y : M) → TangentSpace (𝓡 n) y, IsSmoothVectorField n V →
        r_lo * ‖V x‖ ^ 2 ≤ ricciQuadratic n cov E V x ∧
          ricciQuadratic n cov E V x ≤ r_hi * ‖V x‖ ^ 2) ∧ s₀ ≤ scalarCurvatureAt n cov E x

/-- Pointwise `Ric ≥ 0` and `scal ≥ s₀` with respect to a Levi-Civita connection. -/
def HasNonnegRicciAndScalarAtLeast (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] (s₀ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧
    ∀ (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y), IsSmoothOrthonormalFrameAt n x E →
      (∀ V : (y : M) → TangentSpace (𝓡 n) y, IsSmoothVectorField n V →
        0 ≤ ricciQuadratic n cov E V x) ∧ s₀ ≤ scalarCurvatureAt n cov E x

/-- Canonical Riemannian volume measure predicate on a smooth Riemannian `n`-manifold `M`. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s, ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin n =>
      @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))).det))

/-- Volume `2 π^((n + 1) / 2) / Γ((n + 1) / 2)` of the unit round `n`-sphere `S^n`. -/
noncomputable def unitSphereVolume (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

/-- Volume `π^(n / 2) / Γ(n / 2 + 1)` of the unit Euclidean `n`-ball in `ℝ^n`. -/
noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

lemma hasNonnegRicciAndScalar_of_regime {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {r_lo r_hi s₀ s₁ : ℝ} (hr : 0 ≤ r_lo) (hs : s₁ ≤ s₀)
    (h : HasCurvatureRegime n M r_lo r_hi s₀) : HasNonnegRicciAndScalarAtLeast n M s₁ :=
  let ⟨cov, hlc, _, hc⟩ := h
  ⟨cov, hlc, fun x E hE =>
    ⟨fun V hV => (mul_nonneg hr (sq_nonneg _)).trans ((hc x E hE).1 V hV).1,
      hs.trans (hc x E hE).2⟩⟩

private lemma euc_sum_sq {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, u.ofLp i ^ 2 = ‖u‖ ^ 2 := by
  simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma contDiff_euc_norm_sq (k : ℕ) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin k) => ‖u‖ ^ 2) := by
  simp_rw [← euc_sum_sq]
  exact .sum fun i _ => ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff).pow 2

/-- Existence of global smooth vector-field extensions and smooth local orthonormal frames. -/
theorem exists_smoothFrame_and_extension (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (x : M) :
    (∀ v : TangentSpace (𝓡 n) x, ∃ V : (y : M) → TangentSpace (𝓡 n) y,
      IsSmoothVectorField n V ∧ V x = v) ∧
    ∃ E : Fin n → (y : M) → TangentSpace (𝓡 n) y, IsSmoothOrthonormalFrameAt n x E := by
  have hext (v : TangentSpace (𝓡 n) x) :
      ∃ V : (y : M) → TangentSpace (𝓡 n) y, IsSmoothVectorField n V ∧ V x = v := by
    let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hx : x ∈ e.source ∩ tr.baseSet :=
      ⟨mem_chart_source _ x, mem_baseSet_trivializationAt _ _ x⟩
    have hU := e.open_source.inter tr.open_baseSet
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU) (e x)
      ⟨e.map_source hx.1, by change e.symm (e x) ∈ e.source ∩ tr.baseSet; rwa [e.left_inv hx.1]⟩
    let χ (u : EuclideanSpace ℝ (Fin n)) := Real.smoothTransition (1 - 4 * ‖u - e x‖ ^ 2 / δ ^ 2)
    have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul ((contDiff_euc_norm_sq n).comp (by fun_prop))).div_const _))
    have hcb := (Metric.closedBall_subset_ball (x := e x) (half_lt_self hδ)).trans hball
    have hKc := ((isCompact_closedBall (e x) (δ / 2)).image_of_continuousOn
      (e.continuousOn_invFun.mono fun _ hu => (hcb hu).1)).isClosed
    classical
    let V (y : M) : TangentSpace (𝓡 n) y :=
      if y ∈ e.source ∩ tr.baseSet then χ (e y) • tr.symm y (tr ⟨x, v⟩).2 else 0
    refine ⟨V, fun y => ?_, by simp [V, hx.1, hx.2, χ, tr.symm_apply_apply_mk hx.2]⟩
    by_cases hy : y ∈ e.source ∩ tr.baseSet
    · rw [← contMDiffWithinAt_univ, tr.contMDiffWithinAt_section _ hy.2, contMDiffWithinAt_univ]
      refine ((hχ.contMDiff.contMDiffAt.comp y ((contMDiffOn_chart y hy.1).contMDiffAt
        (e.open_source.mem_nhds hy.1))).smul (contMDiffAt_const (c := (tr ⟨x, v⟩).2))
        ).congr_of_eventuallyEq (mem_of_superset (hU.mem_nhds hy) fun z hz => ?_)
      have hlm := congrFun (tr.coe_linearMapAt_of_mem (R := ℝ) hz.2)
      change (tr ⟨z, if z ∈ _ then _ else _⟩).2 = χ (e z) • (tr ⟨x, v⟩).2
      rw [if_pos hz, ← hlm, map_smul, hlm, tr.apply_mk_symm hz.2]
    · refine (contMDiff_zeroSection ℝ (TangentSpace (𝓡 n) : M → Type _) y).congr_of_eventuallyEq
        (mem_of_superset (hKc.isOpen_compl.mem_nhds fun ⟨_, hu, h⟩ => hy (h ▸ (hcb hu).2))
          fun z hz => congrArg (TotalSpace.mk' _ z) ?_)
      by_cases hzs : z ∈ e.source ∩ tr.baseSet
      · have : δ / 2 < ‖e z - e x‖ := lt_of_not_ge fun h =>
          hz ⟨e z, by rwa [Metric.mem_closedBall, dist_eq_norm], e.left_inv hzs.1⟩
        simp [V, hzs.1, hzs.2, χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
          (show 1 ≤ 4 * ‖e z - e x‖ ^ 2 / δ ^ 2 by rw [one_le_div (sq_pos_of_pos hδ)]; nlinarith))]
      · simp only [V, if_neg hzs]
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (Fintype.equivFinOfCardEq
      (by simp [show Module.finrank ℝ (TangentSpace (𝓡 n) x) = n from finrank_euclideanSpace_fin]))
  choose E hEs hEe using fun i => hext (b i)
  exact ⟨hext, E, hEs, fun i j => by rw [hEe, hEe, orthonormal_iff_ite.mp b.orthonormal]⟩

/-! #### Sphere and ball volumes and half-integer Stirling bounds -/

lemma unitSphereVolume_pos (n : ℕ) : 0 < unitSphereVolume n := by
  unfold unitSphereVolume; exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

lemma unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  unfold unitBallVolume; exact div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

private lemma unitSphereVolume_one : unitSphereVolume 1 = 2 * Real.pi := by
  rw [unitSphereVolume, Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one,
    Real.Gamma_one, div_one]

lemma unitSphereVolume_add_two (n : ℕ) :
    unitSphereVolume (n + 2) = 2 * Real.pi / ((n : ℝ) + 1) * unitSphereVolume n := by
  unfold unitSphereVolume
  have hs : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [show (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 by push_cast; ring,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hs.ne']
  have := (Real.Gamma_pos_of_pos hs).ne'; field_simp

lemma unitSphereVolume_two : unitSphereVolume 2 = 4 * Real.pi := by
  rw [unitSphereVolume_add_two 0, unitSphereVolume, Nat.cast_zero, zero_add,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']; norm_num; ring

lemma unitSphereVolume_three : unitSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [unitSphereVolume_add_two 1, unitSphereVolume_one]; norm_num; ring

lemma unitSphereVolume_four : unitSphereVolume 4 = 8 / 3 * Real.pi ^ 2 := by
  rw [unitSphereVolume_add_two 2, unitSphereVolume_two]; norm_num; ring

lemma unitSphereVolume_five : unitSphereVolume 5 = Real.pi ^ 3 := by
  rw [unitSphereVolume_add_two 3, unitSphereVolume_three]; norm_num; ring

lemma unitSphereVolume_six : unitSphereVolume 6 = 16 / 15 * Real.pi ^ 3 := by
  rw [unitSphereVolume_add_two 4, unitSphereVolume_four]; norm_num; ring

lemma unitBallVolume_add_two (n : ℕ) :
    unitBallVolume (n + 2) = 2 * Real.pi / ((n : ℝ) + 2) * unitBallVolume n := by
  unfold unitBallVolume
  have hs : (0 : ℝ) < (n : ℝ) / 2 + 1 := by positivity
  rw [show ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 by push_cast; ring, Real.rpow_add Real.pi_pos,
    Real.rpow_one, Real.Gamma_add_one hs.ne']
  have := (Real.Gamma_pos_of_pos hs).ne'; field_simp

lemma euclidean_volume_closedBall_eq (k : ℕ) (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin k))
    {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall x R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin, ← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (pow_nonneg hR k), mul_comm (R ^ k), unitBallVolume, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, show 1 / 2 * (k : ℝ) = k / 2 by ring]

private noncomputable def stirlingRem (z : ℝ) : ℝ :=
  Real.log (Real.Gamma z) - (Real.log (2 * Real.pi) / 2 + (z - 1 / 2) * Real.log z - z)

/-- Sharp two-sided Stirling inequality for all half-integers `m / 2` with `m ≥ 1`. -/
theorem log_Gamma_half_bounds (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * Real.pi) / 2 + ((m : ℝ) / 2 - 1 / 2) * Real.log ((m : ℝ) / 2) - (m : ℝ) / 2 ≤
      Real.log (Real.Gamma ((m : ℝ) / 2)) ∧
    Real.log (Real.Gamma ((m : ℝ) / 2)) ≤
      Real.log (2 * Real.pi) / 2 + ((m : ℝ) / 2 - 1 / 2) * Real.log ((m : ℝ) / 2) -
        (m : ℝ) / 2 + 1 / (6 * (m : ℝ)) := by
  have hstep {w : ℝ} (hw : 0 < w) : 0 ≤ stirlingRem w - stirlingRem (w + 1) ∧
      stirlingRem w - stirlingRem (w + 1) ≤ 1 / (12 * w) - 1 / (12 * (w + 1)) := by
    let t : ℝ := (2 * w + 1)⁻¹
    let f (k : ℕ) := (1 : ℝ) / (2 * k + 1) * (t ^ 2) ^ k
    have h1 : HasSum f ((w + 1 / 2) * Real.log (1 + w⁻¹)) :=
      ((Real.hasSum_log_one_add_inv hw).mul_left (w + 1 / 2)).congr_fun fun k => by
        simp only [f, t, one_div, ← pow_mul, pow_add, pow_one]; field_simp
    have hs : HasSum (fun k => f (k + 1)) (stirlingRem w - stirlingRem (w + 1)) :=
      (hasSum_nat_add_iff (f := f) 1).mpr <| by
        rw [Finset.sum_range_one, show stirlingRem w - stirlingRem (w + 1) + f 0 =
          (w + 1 / 2) * Real.log (1 + w⁻¹) by
            dsimp only [f]; unfold stirlingRem; rw [Real.Gamma_add_one hw.ne',
              Real.log_mul hw.ne' (Real.Gamma_pos_of_pos hw).ne',
              show 1 + w⁻¹ = (w + 1) / w by field_simp, Real.log_div (by positivity) hw.ne']
            norm_num; ring]; exact h1
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg t)
      (by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith))).mul_left (1 / 3 * t ^ 2)
    refine ⟨hs.nonneg fun _ => by dsimp [f]; positivity, (hasSum_le (fun k => by
      dsimp only [f]; rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
        zero_lt_three (by push_cast; linarith)) (sq_nonneg t)) (by positivity)) hs hg).trans_eq ?_⟩
    rw [show 1 - t ^ 2 = 4 * w * (w + 1) / (2 * w + 1) ^ 2 by dsimp [t]; field_simp; ring]
    dsimp [t]; field_simp; ring
  have hnat : Tendsto (fun N : ℕ => stirlingRem ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have heq (N : ℕ) : stirlingRem ((N : ℝ) + 1) =
        Real.log (Stirling.stirlingSeq (N + 1)) - Real.log (Real.sqrt Real.pi) := by
      have hN : (0 : ℝ) < N + 1 := by positivity
      rw [Stirling.log_stirlingSeq_formula, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        ← Real.Gamma_nat_eq_factorial, Real.log_mul hN.ne' (Real.Gamma_pos_of_pos hN).ne',
        stirlingRem, Real.log_mul two_ne_zero hN.ne', Real.log_div hN.ne' (Real.exp_pos 1).ne',
        Real.log_exp, Real.log_mul two_ne_zero Real.pi_pos.ne', Real.sqrt_eq_rpow,
        Real.log_rpow Real.pi_pos]; ring
    simpa [heq] using ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))).sub_const
      (Real.log (Real.sqrt Real.pi))
  have hhalf : Tendsto (fun N : ℕ => stirlingRem ((N : ℝ) + 1 / 2)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hdup (N : ℕ) : stirlingRem (((N + 1 : ℕ) : ℝ) + 1 / 2) =
        stirlingRem (((2 * N + 1 : ℕ) : ℝ) + 1) - stirlingRem ((N : ℝ) + 1) -
          ((N : ℝ) + 1) * Real.log (1 + (2 * ((N : ℝ) + 1))⁻¹) + 1 / 2 := by
      let s : ℝ := N + 1
      have hs : 0 < s := by positivity
      have hG := congrArg Real.log (Real.Gamma_mul_Gamma_add_half s)
      rw [Real.log_mul (Real.Gamma_pos_of_pos hs).ne' (Real.Gamma_pos_of_pos (by positivity)).ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity),
        Real.log_rpow zero_lt_two, Real.sqrt_eq_rpow, Real.log_rpow Real.pi_pos] at hG
      rw [show ((N + 1 : ℕ) : ℝ) = s from Nat.cast_succ N,
        show ((2 * N + 1 : ℕ) : ℝ) + 1 = 2 * s by dsimp [s]; push_cast; ring,
        show (N : ℝ) + 1 = s from rfl]; unfold stirlingRem
      rw [show Real.log (s + 1 / 2) = Real.log (2 * s + 1) - Real.log 2 by
          rw [show s + 1 / 2 = (2 * s + 1) / 2 by ring, Real.log_div (by positivity) two_ne_zero],
        show 1 + (2 * s)⁻¹ = (2 * s + 1) / (2 * s) by field_simp,
        Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hs.ne',
        Real.log_mul two_ne_zero Real.pi_pos.ne']; linarith
    have hu : Tendsto (fun N : ℕ => (2 * ((N : ℝ) + 1))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp
        (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop
          zero_lt_two)) (.of_forall fun _ => Set.mem_Ioi.mpr (by positivity))
    have h0 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have hlog : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * Real.log (1 + (2 * ((N : ℝ) + 1))⁻¹))
        atTop (𝓝 (1 / 2)) :=
      ((by simpa using h0.tendsto_slope_zero_right.div_const 2 :
        Tendsto (fun u : ℝ => u⁻¹ * Real.log (1 + u) / 2) (𝓝[>] 0) _).comp hu).congr
        fun _ => by dsimp; rw [inv_inv]; ring
    simp_rw [hdup]; simpa using (((hnat.comp (tendsto_atTop_mono
      (fun N : ℕ => show N ≤ 2 * N + 1 by omega) tendsto_id)).sub hnat).sub hlog).add_const
      (1 / 2 : ℝ)
  let z : ℝ := (m : ℝ) / 2
  have htele (N : ℕ) : 0 ≤ stirlingRem z - stirlingRem (z + N) ∧
      stirlingRem z - stirlingRem (z + N) ≤ 1 / (6 * (m : ℝ)) - 1 / (12 * (z + N)) := by
    induction N with
    | zero => simp [z, show (12 * ((m : ℝ) / 2))⁻¹ = (6 * (m : ℝ))⁻¹ by ring]
    | succ N ih =>
      have := hstep (show 0 < z + N by positivity)
      rw [Nat.cast_succ, ← add_assoc]; exact ⟨by linarith, by linarith⟩
  have ht : Tendsto (fun N : ℕ => stirlingRem (z + N)) atTop (𝓝 0) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hnat.comp (tendsto_add_atTop_nat (k - 1))).congr fun _ => congrArg stirlingRem
        (by dsimp [z]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring)
    · exact (hhalf.comp (tendsto_add_atTop_nat k)).congr fun _ =>
        congrArg stirlingRem (by dsimp [z]; push_cast; ring)
  have hlo : 0 ≤ stirlingRem z := by
    simpa using ge_of_tendsto (tendsto_const_nhds.sub ht) (.of_forall fun N => (htele N).1)
  have hhi : stirlingRem z ≤ 1 / (6 * (m : ℝ)) := by
    simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ht) (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop ((tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num))))
      (.of_forall fun N => (htele N).2)
  unfold stirlingRem at hlo hhi; dsimp only [z] at hlo hhi; exact ⟨by linarith, by linarith⟩

/-! #### Sharp low-dimension bounds (`n = 1, 2`) and positive-definite forms -/

/-- On a smooth Riemannian `2`-manifold, `scal = 2 K`, so `scal ≥ 2` is equivalent to `K ≥ 1`. -/
theorem surface_scalar_eq_two_gauss {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 2) : M → Type _)]
    (cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : M → Type _))
    (hskew : ∀ (X : (y : M) → TangentSpace (𝓡 2) y), IsSmoothVectorField 2 X → ∀ y : M,
      @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov X X X y) (X y) = 0)
    (hsym : ∀ (X Y : (y : M) → TangentSpace (𝓡 2) y),
      IsSmoothVectorField 2 X → IsSmoothVectorField 2 Y → ∀ y : M,
      @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov X Y Y y) (X y) =
        @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov Y X X y) (Y y))
    (x : M) (E : Fin 2 → (y : M) → TangentSpace (𝓡 2) y) (hE : IsSmoothOrthonormalFrameAt 2 x E) :
    scalarCurvatureAt 2 cov E x =
      2 * @inner ℝ (TangentSpace (𝓡 2) x) _
        (riemannCurvature 2 cov (E 0) (E 1) (E 1) x) (E 0 x) ∧
    (2 ≤ scalarCurvatureAt 2 cov E x ↔
      1 ≤ @inner ℝ (TangentSpace (𝓡 2) x) _
        (riemannCurvature 2 cov (E 0) (E 1) (E 1) x) (E 0 x)) := by
  have h : scalarCurvatureAt 2 cov E x =
      2 * inner ℝ (riemannCurvature 2 cov (E 0) (E 1) (E 1) x) (E 0 x) := by
    simp only [scalarCurvatureAt, ricciQuadratic, Fin.sum_univ_two, hskew _ (hE.1 _) x,
      hsym (E 1) (E 0) (hE.1 1) (hE.1 0) x]; ring
  exact ⟨h, by rw [h]; constructor <;> intro <;> linarith⟩

/-- Sharp volume upper bounds `vol ≤ unitSphereVolume n` in dimensions `n = 1` and `n = 2`. -/
theorem low_dimension_volume_impossibility :
    (∀ {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] (μ : Measure M)
      (γ : ℝ → M) {d : ℝ}, 0 ≤ d → Metric.diam (univ : Set M) ≤ d →
      (∃ x₀ : M, γ 0 = x₀ ∧ ∀ y : M, ∃ s : ℝ, |s| ≤ dist x₀ y ∧ γ s = y) →
      (∀ a b : ℝ, a ≤ b → μ (γ '' Icc a b) ≤ ENNReal.ofReal (b - a)) →
      (μ univ).toReal ≤ 2 * d ∧ (d ≤ Real.pi → (μ univ).toReal ≤ unitSphereVolume 1)) ∧
    (∀ (j j' K : ℝ → ℝ) {r : ℝ}, 0 ≤ r → j 0 = 0 → j' 0 = 1 →
      (∀ t ∈ Icc 0 r, HasDerivAt j (j' t) t) →
      (∀ t ∈ Icc 0 r, HasDerivAt j' (-K t * j t) t) →
      (∀ t ∈ Ioo 0 r, 0 < j t) → (∀ t ∈ Icc 0 r, 1 ≤ K t) →
      r ≤ Real.pi ∧ (∀ t ∈ Icc 0 r, j t ≤ Real.sin t) ∧
      2 * Real.pi * (∫ t in (0 : ℝ)..r, j t) ≤ unitSphereVolume 2) := by
  refine ⟨?_, fun j j' K {r} hr hj0 hj'0 hdj hdj' hjpos hK => ?_⟩
  · intro M _ _ _ μ γ d hd hdiam ⟨x₀, _, hsurj⟩ hmeas
    have hle : (μ univ).toReal ≤ 2 * d := ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (t := γ '' Icc (-d) d) fun y _ => let ⟨s, hs, hy⟩ := hsurj y; ⟨s, abs_le.mp
        (hs.trans ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial).trans
          hdiam)), hy⟩
        ).trans ((hmeas (-d) d (by linarith)).trans_eq (congrArg _ (by ring))))
    exact ⟨hle, fun _ => by rw [unitSphereVolume_one]; linarith⟩
  · have hjc : ContinuousOn j (Icc 0 r) := fun t ht => (hdj t ht).continuousAt.continuousWithinAt
    have hj_nn (t : ℝ) (ht : t ∈ Icc 0 r) : 0 ≤ j t :=
      ht.1.eq_or_lt.elim (fun h => by simp [← h, hj0]) fun ht0 =>
        ht.2.eq_or_lt.elim (fun h => ge_of_tendsto ((hdj t ht).continuousAt.continuousWithinAt)
          (mem_of_superset (Ioo_mem_nhdsLT ht0) fun s hs => (hjpos s (h ▸ hs)).le))
          fun htr => (hjpos t ⟨ht0, htr⟩).le
    let W (t : ℝ) := j' t * Real.sin t - j t * Real.cos t
    have hWd {t} (ht : t ∈ Icc 0 r) : HasDerivAt W ((1 - K t) * j t * Real.sin t) t :=
      (((hdj' t ht).mul (Real.hasDerivAt_sin t)).sub
        ((hdj t ht).mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
    have hmr {s} (hs : s ∈ Icc 0 (min r Real.pi)) : s ∈ Icc 0 r :=
      ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
    have hWle (t) (ht : t ∈ Icc 0 (min r Real.pi)) : W t ≤ 0 := by
      simpa [W, hj0] using antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 _)
        (fun _ hs => (hWd (hmr hs)).continuousAt.continuousWithinAt)
        (fun _ hs => (hWd (hmr (interior_subset hs))).hasDerivWithinAt) (fun s hs => by
          rw [interior_Icc] at hs
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [hK s (hmr ⟨hs.1.le, hs.2.le⟩)]) (hj_nn s (hmr ⟨hs.1.le, hs.2.le⟩)))
            (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.le.trans (min_le_right _ _))))
        ⟨le_rfl, le_min hr Real.pi_pos.le⟩ ht ht.1
    have hr_le : r ≤ Real.pi := le_of_not_gt fun hlt =>
      not_le.mpr (hjpos Real.pi ⟨Real.pi_pos, hlt⟩)
        (by simpa [W] using hWle Real.pi ⟨Real.pi_pos.le, le_min hlt.le le_rfl⟩)
    rw [min_eq_left hr_le] at hWle
    have hjs (t : ℝ) (ht : t ∈ Icc 0 r) : j t ≤ Real.sin t :=
      ht.1.eq_or_lt.elim (fun h => by simp [← h, hj0]) fun ht0 =>
        (ht.2.trans hr_le).eq_or_lt.elim (fun h => by subst h; simpa [W] using hWle Real.pi ht)
          fun htpi => by
            have hqd {s : ℝ} (hs : s ∈ Ioc 0 t) :
                HasDerivAt (fun u => j u / Real.sin u) (W s / Real.sin s ^ 2) s :=
              (hdj s ⟨hs.1.le, hs.2.trans ht.2⟩).div (Real.hasDerivAt_sin s)
                (Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_lt htpi)).ne'
            have hqa := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 t)
              (fun _ hs => (hqd hs).continuousAt.continuousWithinAt)
              (fun _ hs => (hqd (interior_subset hs)).hasDerivWithinAt) fun s hs => by
                rw [interior_Ioc] at hs
                exact div_nonpos_of_nonpos_of_nonneg (hWle s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
                  (sq_nonneg _)
            have hlq : Tendsto (fun s => j s / Real.sin s) (𝓝[>] 0) (𝓝 1) :=
              (div_one (1 : ℝ) ▸ Tendsto.div
                (by simpa [hj0, hj'0] using (hdj 0 ⟨le_rfl, hr⟩).tendsto_slope_zero_right)
                (by simpa using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right)
                one_ne_zero).congr' (mem_of_superset self_mem_nhdsWithin fun s (hs : 0 < s) =>
                  mul_div_mul_left _ _ (inv_ne_zero hs.ne'))
            exact (div_le_one (Real.sin_pos_of_pos_of_lt_pi ht0 htpi)).mp <| ge_of_tendsto hlq <|
              mem_of_superset (Ioo_mem_nhdsGT ht0) fun _ hs =>
                hqa ⟨hs.1, hs.2.le⟩ ⟨ht0, le_rfl⟩ hs.2.le
    refine ⟨hr_le, hjs, ?_⟩
    have hsi (a b) := Real.continuous_sin.intervalIntegrable (μ := volume) a b
    have hi := (intervalIntegral.integral_add_adjacent_intervals (hsi 0 r) (hsi r Real.pi)).trans
      (by rw [integral_sin, Real.cos_zero, Real.cos_pi])
    rw [unitSphereVolume_two]
    nlinarith [Real.pi_pos, intervalIntegral.integral_mono_on hr
      (hjc.intervalIntegrable_of_Icc hr) (hsi 0 r) hjs,
      intervalIntegral.integral_nonneg (μ := volume) hr_le fun _ ht =>
        Real.sin_nonneg_of_nonneg_of_le_pi (hr.trans ht.1) ht.2]

lemma posDef_isVonNBounded {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hpos : ∀ v, v ≠ 0 → 0 < A v v) :
    Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin n) | A v v < 1} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (NormedSpace.isVonNBounded_ball ℝ _ 1).subset fun v _ => by simp [Subsingleton.elim v 0]
  · obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩ (A.continuous.clm_apply continuous_id).continuousOn
    have hc : 0 < A v₀ v₀ := hpos v₀ fun h => by simp [h] at hv₀
    refine (NormedSpace.isVonNBounded_ball ℝ _ ((Real.sqrt (A v₀ v₀))⁻¹ + 1)).subset fun v hv =>
      (Metric.mem_ball.mpr <| (dist_zero_right v).trans_lt <| lt_of_le_of_lt ?_ (lt_add_one _))
    rcases eq_or_ne v 0 with rfl | hv0; · simp [Real.sqrt_nonneg]
    have hnv := norm_ne_zero_iff.mpr hv0
    have h1 : A v₀ v₀ ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * A v v) := by
      simpa [map_smul] using hmin (show ‖v‖⁻¹ • v ∈ _ by simp [norm_smul, inv_mul_cancel₀ hnv])
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖); field_simp [hnv] at h2
    rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hc)]
    exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hc.le]; linarith [hv.out]) zero_le_one

private lemma bilin_triv_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (p : M) {q : M} (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (A : TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    ((trivializationAt (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ) p) ⟨q, A⟩).2 ξ η =
      A ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ q ξ)
        ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ q η) := by
  let E := EuclideanSpace ℝ (Fin n)
  have h1 := congrArg (·.2 ξ η) (_root_.hom_trivializationAt_apply (σ := RingHom.id ℝ) (F₁ := E)
    (E₁ := (TangentSpace (𝓡 n) : M → Type _)) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace (𝓡 n) x →L[ℝ] ℝ) p ⟨q, A⟩)
  have h2 := congrArg (·.2 η) (_root_.hom_trivializationAt_apply (σ := RingHom.id ℝ) (F₁ := E)
    (E₁ := (TangentSpace (𝓡 n) : M → Type _)) (F₂ := ℝ) (E₂ := fun _ : M => ℝ) p
    ⟨q, A ((trivializationAt E (TangentSpace (𝓡 n)) p).symmL ℝ q ξ)⟩)
  dsimp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, Trivialization.continuousLinearMapAt_apply,
    congrFun ((trivializationAt (E →L[ℝ] ℝ) (fun x : M => TangentSpace (𝓡 n) x →L[ℝ] ℝ)
      p).coe_linearMapAt_of_mem (⟨hq, trivial⟩ : q ∈ (chartAt E p).source ∩ univ)),
    h2, Trivialization.continuousLinearMapAt_apply,
    congrFun ((trivializationAt ℝ (fun _ : M => ℝ) p).coe_linearMapAt_of_mem (mem_univ q))]; rfl

/-! ### Section 2: Smooth round spheres `RoundSphere m r` and unit-sphere calibration -/

/-- Closed round `m`-sphere of radius `r` embedded in `ℝ^{m + 1}` (`{x : ℝ^{m + 1} | ‖x‖ = r}`). -/
structure RoundSphere (m : ℕ) (r : ℝ) where
  /-- Ambient Euclidean coordinate vector in `ℝ^{m + 1}`. -/
  val : EuclideanSpace ℝ (Fin (m + 1))
  /-- Defining sphere equation `‖val‖ = r`. -/
  norm_val : ‖val‖ = r

lemma sphere_ext {m : ℕ} {r : ℝ} {p q : RoundSphere m r} (h : p.val = q.val) : p = q :=
  by cases p; cases q; cases h; rfl

private lemma sphere_inner_self {m : ℕ} {r : ℝ} (p : RoundSphere m r) :
    inner ℝ p.val p.val = r ^ 2 := by rw [real_inner_self_eq_norm_sq, p.norm_val]

private lemma sphere_abs_inner_le {m : ℕ} {r : ℝ} (p q : RoundSphere m r) :
    |inner ℝ p.val q.val| ≤ r ^ 2 :=
  (abs_real_inner_le_norm p.val q.val).trans_eq (by rw [p.norm_val, q.norm_val, sq])

/-- Subspace topology on `RoundSphere m r` induced from `ℝ^{m + 1}`. -/
instance instTopologicalSpaceRoundSphere (m : ℕ) (r : ℝ) :
    TopologicalSpace (RoundSphere m r) :=
  TopologicalSpace.induced RoundSphere.val inferInstance

lemma isEmbedding_roundSphere_val (m : ℕ) (r : ℝ) :
    Topology.IsEmbedding (RoundSphere.val : RoundSphere m r → EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨⟨rfl⟩, fun _ _ => sphere_ext⟩

lemma roundSphere_isCompact (m : ℕ) (r : ℝ) : IsCompact (univ : Set (RoundSphere m r)) := by
  have hr : range (RoundSphere.val : RoundSphere m r → _) = Metric.sphere 0 r :=
    Set.ext fun x => ⟨fun ⟨p, h⟩ => by simp [← h, p.norm_val],
      fun h => ⟨⟨x, by simpa using h⟩, rfl⟩⟩
  convert (Topology.IsClosedEmbedding.mk (isEmbedding_roundSphere_val m r)
    (hr ▸ Metric.isClosed_sphere)).isCompact_preimage (isCompact_sphere 0 r)
  ext p; simp [p.norm_val]

/-- Compactness of `RoundSphere m r`. -/
instance instCompactSpaceRoundSphere (m : ℕ) (r : ℝ) : CompactSpace (RoundSphere m r) :=
  ⟨roundSphere_isCompact m r⟩

/-- Hausdorff separation on `RoundSphere m r`. -/
instance instT2SpaceRoundSphere (m : ℕ) (r : ℝ) : T2Space (RoundSphere m r) :=
  (isEmbedding_roundSphere_val m r).t2Space

/-- Second-countability on `RoundSphere m r`. -/
instance instSecondCountableRoundSphere (m : ℕ) (r : ℝ) :
    SecondCountableTopology (RoundSphere m r) :=
  (isEmbedding_roundSphere_val m r).secondCountableTopology

/-- Borel measurable space on `RoundSphere m r`. -/
instance instMeasurableSpaceRoundSphere (m : ℕ) (r : ℝ) :
    MeasurableSpace (RoundSphere m r) :=
  borel (RoundSphere m r)

/-- `RoundSphere m r` carries the Borel σ-algebra of its topology. -/
instance instBorelSpaceRoundSphere (m : ℕ) (r : ℝ) : BorelSpace (RoundSphere m r) := ⟨rfl⟩

/-- First-coordinate sign flip on `ℝ^{m + 1}`. -/
def poleFlipFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases (-x.ofLp 0) fun i => x.ofLp i.succ)

lemma poleFlip_map_add (m : ℕ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipFun m (x + y) = poleFlipFun m x + poleFlipFun m y := by
  ext k; refine Fin.cases ?_ (fun _ => rfl) k; simp [poleFlipFun, add_comm]

lemma poleFlip_map_smul (m : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipFun m (c • x) = c • poleFlipFun m x := by
  ext k; refine Fin.cases ?_ (fun _ => rfl) k; simp [poleFlipFun, mul_neg]

/-- First-coordinate reflection CLM on `ℝ^{m + 1}`. -/
noncomputable def poleFlipCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap ⟨⟨poleFlipFun m, poleFlip_map_add m⟩, poleFlip_map_smul m⟩

private lemma poleFlipCLM_inner (m : ℕ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (poleFlipCLM m x) (poleFlipCLM m y) = inner ℝ x y := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, poleFlipCLM, poleFlipFun]

lemma poleFlipCLM_invol (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipCLM m (poleFlipCLM m x) = x := by
  ext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [poleFlipCLM, poleFlipFun]

lemma poleFlip_norm {m : ℕ} {r : ℝ} (p : RoundSphere m r) : ‖poleFlipCLM m p.val‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, poleFlipCLM_inner,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), p.norm_val]

/-- North-south pole reflection on `RoundSphere m r`. -/
noncomputable def poleFlip (m : ℕ) (r : ℝ) (p : RoundSphere m r) : RoundSphere m r :=
  ⟨poleFlipCLM m p.val, poleFlip_norm p⟩

lemma poleFlip_cont (m : ℕ) (r : ℝ) : Continuous (poleFlip m r) :=
  (isEmbedding_roundSphere_val m r).continuous_iff.mpr
    ((poleFlipCLM m).continuous.comp (isEmbedding_roundSphere_val m r).continuous)

/-! #### Stereographic two-chart `C^∞` atlas on `RoundSphere m r` -/

/-- Forward north-pole stereographic projection. -/
noncomputable def stereoFwd (m : ℕ) (r : ℝ) (p : RoundSphere m r) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m => p.val.ofLp i.succ / (r - p.val.ofLp 0))

/-- Ambient inverse stereographic projection. -/
noncomputable def stereoInvVec (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases (r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1))
    (fun i : Fin m => 2 * r * u.ofLp i / (‖u‖ ^ 2 + 1)))

lemma stereoInvVec_norm (m : ℕ) {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin m)) :
    ‖stereoInvVec m r u‖ = r := by
  suffices h : ‖stereoInvVec m r u‖ ^ 2 = r ^ 2 by nlinarith [norm_nonneg (stereoInvVec m r u)]
  rw [← euc_sum_sq, Fin.sum_univ_succ]
  simp only [stereoInvVec, Fin.cases_zero, Fin.cases_succ, div_pow, mul_pow, ← Finset.sum_div,
    ← Finset.mul_sum, euc_sum_sq]; field_simp; ring

/-- Inverse stereographic projection into `RoundSphere m r`. -/
noncomputable def stereoInvPt (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : RoundSphere m r :=
  ⟨stereoInvVec m r u, stereoInvVec_norm m hr.out u⟩

lemma stereoInvPt_zero_ne (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : (stereoInvPt m r u).val.ofLp 0 ≠ r := fun he => by
  have h : r - (stereoInvPt m r u).val.ofLp 0 = 2 * r / (‖u‖ ^ 2 + 1) := by
    change r - r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) = _; field_simp; ring
  linarith [show 0 < 2 * r / (‖u‖ ^ 2 + 1) from have := hr.out; by positivity]

lemma stereo_right_inv (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : stereoFwd m r (stereoInvPt m r u) = u := by
  have := hr.out.ne'
  ext i; change (2 * r * u.ofLp i / (‖u‖ ^ 2 + 1)) / (r - r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) = _
  rw [show r - r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) = 2 * r / (‖u‖ ^ 2 + 1) by field_simp; ring]
  field_simp

lemma stereo_left_inv (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] {p : RoundSphere m r}
    (hp : p.val.ofLp 0 ≠ r) : stereoInvPt m r (stereoFwd m r p) = p := by
  have := hr.out.ne'; have := sub_ne_zero.mpr hp.symm
  have hsum : p.val.ofLp 0 ^ 2 + ∑ i : Fin m, p.val.ofLp i.succ ^ 2 = r ^ 2 := by
    simpa [Fin.sum_univ_succ, p.norm_val] using euc_sum_sq p.val
  have hnsq : ‖stereoFwd m r p‖ ^ 2 + 1 = 2 * r / (r - p.val.ofLp 0) := by
    simp only [← euc_sum_sq, stereoFwd, div_pow, ← Finset.sum_div,
      show ∑ i : Fin m, p.val.ofLp i.succ ^ 2 = r ^ 2 - p.val.ofLp 0 ^ 2 by linarith]
    field_simp; ring
  refine sphere_ext (PiLp.ext fun k => Fin.cases ?_ (fun i => ?_) k)
  · change r * (‖stereoFwd m r p‖ ^ 2 - 1) / (‖stereoFwd m r p‖ ^ 2 + 1) = p.val.ofLp 0
    rw [show ‖stereoFwd m r p‖ ^ 2 - 1 = (‖stereoFwd m r p‖ ^ 2 + 1) - 2 by ring, hnsq]
    field_simp; ring
  · change 2 * r * (p.val.ofLp i.succ / (r - p.val.ofLp 0)) / (‖stereoFwd m r p‖ ^ 2 + 1) = _
    rw [hnsq]; field_simp

private lemma contDiff_stereoInvVec (m : ℕ) (r : ℝ) : ContDiff ℝ ∞ (stereoInvVec m r) := by
  have hd := (contDiff_euc_norm_sq m).add (contDiff_const (c := (1 : ℝ)))
  exact (contDiff_piLp 2).mpr fun k => Fin.cases
    ((contDiff_const.mul ((contDiff_euc_norm_sq m).sub contDiff_const)).div hd fun _ =>
      by positivity) (fun i => (contDiff_const.mul
        (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff).div hd fun _ => by positivity) k

lemma stereoN_cont_toFun (m : ℕ) (r : ℝ) :
    ContinuousOn (stereoFwd m r) {p : RoundSphere m r | p.val.ofLp 0 ≠ r} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv := (isEmbedding_roundSphere_val m r).continuous.comp
    (continuous_subtype_val (p := fun p : RoundSphere m r => p.val.ofLp 0 ≠ r))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((EuclideanSpace.proj i.succ).continuous.comp hv).div (continuous_const.sub
      ((EuclideanSpace.proj 0).continuous.comp hv)) fun q => sub_ne_zero.mpr q.2.symm)

lemma stereoN_cont_invFun (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    Continuous (stereoInvPt m r) :=
  (isEmbedding_roundSphere_val m r).continuous_iff.mpr (contDiff_stereoInvVec m r).continuous

/-- North-pole stereographic chart `RoundSphere m r \ {N} ≃ₜ ℝ^m`. -/
noncomputable def stereoN (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m)) where
  toFun := stereoFwd m r
  invFun := stereoInvPt m r
  source := {p | p.val.ofLp 0 ≠ r}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ := stereoInvPt_zero_ne m r u
  left_inv' _ hp := stereo_left_inv m r hp
  right_inv' u _ := stereo_right_inv m r u
  open_source := isOpen_ne.preimage <| (EuclideanSpace.proj 0).continuous.comp
    (isEmbedding_roundSphere_val m r).continuous
  open_target := isOpen_univ
  continuousOn_toFun := stereoN_cont_toFun m r
  continuousOn_invFun := (stereoN_cont_invFun m r).continuousOn

/-- South-pole stereographic chart `RoundSphere m r \ {S} ≃ₜ ℝ^m`. -/
noncomputable def stereoS (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m)) where
  toFun p := stereoFwd m r (poleFlip m r p)
  invFun u := poleFlip m r (stereoInvPt m r u)
  source := {p | p.val.ofLp 0 ≠ -r}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ h := stereoInvPt_zero_ne m r u (neg_inj.mp h)
  left_inv' p hp := (congrArg (poleFlip m r) (stereo_left_inv m r
    (fun h => hp (neg_eq_iff_eq_neg.mp h)))).trans (sphere_ext (poleFlipCLM_invol m p.val))
  right_inv' u _ := (congrArg (stereoFwd m r)
    (sphere_ext (poleFlipCLM_invol m (stereoInvVec m r u)))).trans (stereo_right_inv m r u)
  open_source := isOpen_ne.preimage <| (EuclideanSpace.proj 0).continuous.comp
    (isEmbedding_roundSphere_val m r).continuous
  open_target := isOpen_univ
  continuousOn_toFun := (stereoN_cont_toFun m r).comp (poleFlip_cont m r).continuousOn
    fun _ hp h => hp (neg_eq_iff_eq_neg.mp h)
  continuousOn_invFun := ((poleFlip_cont m r).comp (stereoN_cont_invFun m r)).continuousOn

lemma sphere_chart_mem_atlas (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _) (stereoS m r) (stereoN m r) ∈
      ({stereoN m r, stereoS m r} : Set (OpenPartialHomeomorph _ _)) := by split_ifs <;> simp

lemma sphere_mem_chart_source (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r) :
    p ∈ (@ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
      (stereoS m r) (stereoN m r)).source := by
  split_ifs with h; · change p.val.ofLp 0 ≠ -r; linarith [hr.out]
  · exact h

/-- Two-chart stereographic `ChartedSpace` structure on `RoundSphere m r`. -/
noncomputable instance instChartedSpaceRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ChartedSpace (EuclideanSpace ℝ (Fin m)) (RoundSphere m r) where
  atlas := {stereoN m r, stereoS m r}
  chartAt p := @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _) (stereoS m r) (stereoN m r)
  mem_chart_source p := sphere_mem_chart_source m r p
  chart_mem_atlas p := sphere_chart_mem_atlas m r p

private lemma chartAt_roundSphere_eq {m : ℕ} {r : ℝ} [Fact (0 < r)] (p : RoundSphere m r) :
    chartAt (EuclideanSpace ℝ (Fin m)) p =
      @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _) (stereoS m r) (stereoN m r) := rfl

private noncomputable def stereoTrans (m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := (‖u‖ ^ 2)⁻¹ • u

private lemma stereo_symm_trans_eq (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    stereoFwd m r (poleFlip m r (stereoInvPt m r u)) = stereoTrans m u := by
  have := hr.out.ne'; have := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  ext i; change (2 * r * u.ofLp i / (‖u‖ ^ 2 + 1)) / (r - -(r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1))) =
    (‖u‖ ^ 2)⁻¹ * u.ofLp i
  rw [show r - -(r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) = 2 * r * ‖u‖ ^ 2 / (‖u‖ ^ 2 + 1) by
    field_simp; ring]; field_simp

private lemma stereoInvPt_zero_ne_neg (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : (stereoInvPt m r u).val.ofLp 0 ≠ -r ↔ u ≠ 0 := by
  change r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) ≠ -r ↔ u ≠ 0
  rw [ne_eq, div_eq_iff (by positivity), ← ne_eq]
  exact ⟨fun h hu => h (by simp [hu]), fun hu h =>
    (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne' (by nlinarith [hr.out])⟩

lemma roundSphere_isManifold (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsManifold (𝓡 m) ∞ (RoundSphere m r) := by
  apply isManifold_of_contDiffOn (𝓡 m) ∞ (RoundSphere m r)
  have hcd : ContDiffOn ℝ ∞ (fun u => stereoFwd m r (poleFlip m r (stereoInvPt m r u)))
      {u | u ≠ 0} := (((contDiff_euc_norm_sq m).contDiffOn.inv
    fun _ hu => pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)).smul contDiffOn_id).congr
    fun _ => stereo_symm_trans_eq m r
  rintro e e' (rfl | rfl) (rfl | rfl) <;>
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp,
      range_id, inter_univ, preimage_id_eq, id_eq]
  · exact contDiffOn_id.congr fun _ hu => (stereoN m r).right_inv hu.1
  · exact hcd.mono fun u hu => (stereoInvPt_zero_ne_neg m r u).mp hu.2
  · exact hcd.mono fun u hu => (stereoInvPt_zero_ne_neg m r u).mp fun h =>
      hu.2 (by change -_ = r; linarith)
  · exact contDiffOn_id.congr fun _ hu => (stereoS m r).right_inv hu.1

/-- `RoundSphere m r` is a `C^∞` boundaryless smooth `m`-manifold for all `r > 0`. -/
instance instIsManifoldRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsManifold (𝓡 m) ∞ (RoundSphere m r) :=
  roundSphere_isManifold m r

/-! #### Connectedness (`m ≥ 1`) and simple connectedness (`m ≥ 2`) -/

private lemma roundSphere_pathConnected (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)] :
    PathConnectedSpace (RoundSphere m r) := by
  have hcN := stereoN_cont_invFun m r
  have hjN {q : RoundSphere m r} (hq : q.val.ofLp 0 ≠ r) : Joined (stereoInvPt m r 0) q :=
    ⟨((PathConnectedSpace.joined 0 (stereoN m r q)).somePath.map hcN).cast
      rfl ((stereoN m r).left_inv hq).symm⟩
  have hj0 (q : RoundSphere m r) : Joined (stereoInvPt m r 0) q := by
    by_cases hq : q.val.ofLp 0 ≠ r; · exact hjN hq
    let u₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm.out⟩ 1
    exact (hjN (stereoInvPt_zero_ne m r u₁)).trans
      ⟨((PathConnectedSpace.joined (stereoS m r (stereoInvPt m r u₁))
        (stereoS m r q)).somePath.map ((poleFlip_cont m r).comp hcN)).cast
        ((stereoS m r).left_inv ((stereoInvPt_zero_ne_neg m r u₁).mpr (by simp [u₁]))).symm
        ((stereoS m r).left_inv (show q.val.ofLp 0 ≠ -r by linarith [not_not.mp hq, hr.out])).symm⟩
  exact ⟨⟨stereoInvPt m r 0⟩, fun a b => (hj0 a).symm.trans (hj0 b)⟩

lemma roundSphere_connectedSpace (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    ConnectedSpace (RoundSphere m r) :=
  let _ := roundSphere_pathConnected m r; inferInstance

/-- Every round sphere `RoundSphere m r` (`m ≥ 1`, `r > 0`) is connected. -/
instance instConnectedSpaceRoundSphere (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)] :
    ConnectedSpace (RoundSphere m r) :=
  roundSphere_connectedSpace m r

/-- Every round sphere `RoundSphere m r` (`m ≥ 2`, `r > 0`) is simply connected. -/
theorem roundSphere_simplyConnected {m : ℕ} (hm : 2 ≤ m) (r : ℝ) [hr : Fact (0 < r)] :
    SimplyConnectedSpace (RoundSphere m r) := by
  let _ : NeZero m := ⟨by omega⟩
  have hpc := roundSphere_pathConnected m r
  let ch (b : Bool) := if b then stereoN m r else stereoS m r
  have hpunc : IsPathConnected ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ) := by
    let e (i : Fin m) : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
    have hlin {a : EuclideanSpace ℝ (Fin m)} (i j : Fin m) (ha : a.ofLp i ≠ 0) (hij : i ≠ j) :
        JoinedIn {0}ᶜ (e j) a :=
      JoinedIn.symm ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • e j, by fun_prop⟩, by simp, by simp⟩,
        fun t ht => (eq_or_ne (t : ℝ) 1).elim (fun h => by simp [h, e] at ht) fun h =>
          mul_ne_zero (sub_ne_zero.mpr h.symm) ha (by
            simpa [e, hij] using congrArg (fun z => z.ofLp i) ht)⟩
    let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
    refine ⟨e i₀, by simp [e], fun a (ha : a ≠ 0) => ?_⟩
    obtain ⟨j, hj⟩ := not_forall.mp fun h => ha (PiLp.ext h)
    have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne one_ne_zero
    exact (eq_or_ne j i₀).elim (fun h => (hlin i₁ i₀ (by simp [e]) h10).trans
      (hlin i₀ i₁ (h ▸ hj) h10.symm)) (hlin j i₀ hj)
  have himg : stereoInvPt m r '' {(0 : EuclideanSpace ℝ (Fin m))}ᶜ =
      (ch true).source ∩ (ch false).source := Set.ext fun p =>
    ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨stereoInvPt_zero_ne m r u, (stereoInvPt_zero_ne_neg m r u).mpr hu⟩,
     fun ⟨hN, hS⟩ => ⟨stereoFwd m r p, (stereoInvPt_zero_ne_neg m r _).mp
       (by rwa [stereo_left_inv m r hN]), stereo_left_inv m r hN⟩⟩
  obtain ⟨x₀, hx₀, hUV⟩ := himg ▸ hpunc.image (stereoN_cont_invFun m r)
  have hxW (b : Bool) : x₀ ∈ (ch b).source := by cases b; exacts [hx₀.2, hx₀.1]
  have hloop (b : Bool) (p : Path x₀ x₀) (hp : ∀ t, p t ∈ (ch b).source) :
      p.Homotopic (.refl x₀) := by
    have hic : Continuous (ch b).symm := by
      cases b; exacts [(poleFlip_cont m r).comp (stereoN_cont_invFun m r), stereoN_cont_invFun m r]
    exact ⟨{
      toFun := fun q => (ch b).symm ((1 - (q.1 : ℝ)) • ch b (p q.2) + (q.1 : ℝ) • ch b x₀)
      continuous_toFun := hic.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul
        ((ch b).continuousOn.comp_continuous (p.continuous.comp continuous_snd) fun q => hp q.2)
        ).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
      map_zero_left := fun s => by simp [(ch b).left_inv (hp s)]
      map_one_left := fun _ => by simp [(ch b).left_inv (hxW b)]
      prop' := fun _ _ hs => by
        rcases hs with rfl | rfl <;> simp [← add_smul, sub_add_cancel, (ch b).left_inv (hxW b)] }⟩
  have hswap {w z : RoundSphere m r} {α β : Path w z}
      (h : (α.trans β.symm).Homotopic (.refl w)) : α.Homotopic β :=
    (Path.Homotopic.trans_refl α).symm.trans <| ((Path.Homotopic.refl α).hcomp
      (Path.Homotopic.symm_trans β).symm).trans <| (Path.Homotopic.trans_assoc α β.symm β
      ).symm.trans ((h.hcomp (.refl β)).trans (.refl_trans β))
  have hnull (γ : Path x₀ x₀) : γ.Homotopic (.refl x₀) := by
    let arc (a b : unitInterval) : Path (γ a) (γ b) :=
      ⟨⟨fun s => γ ⟨(1 - (s : ℝ)) * a + s * b, by nlinarith only [s.2.1, s.2.2, a.2.1, b.2.1],
          by nlinarith only [s.2.1, s.2.2, a.2.2, b.2.2]⟩,
        γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩,
        congrArg γ (Subtype.ext (by simp)), congrArg γ (Subtype.ext (by simp))⟩
    let pre (c : unitInterval) : Path x₀ (γ c) := (arc 0 c).cast γ.source.symm rfl
    obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (c := fun b => γ ⁻¹' (ch b).source) (fun b => (ch b).open_source.preimage γ.continuous)
      fun t _ => mem_iUnion.mpr <| (eq_or_ne ((γ t).val.ofLp 0) r).elim
        (fun _ => ⟨false, show (γ t).val.ofLp 0 ≠ -r by linarith [hr.out]⟩) (⟨true, ·⟩)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt δ⁻¹
    let N := N₀ + 1
    have hN' : (0 : ℝ) < N := by positivity
    have hNδ : (1 : ℝ) / N < δ := (div_lt_iff₀ hN').mpr <| by
      simpa [mul_inv_cancel₀ hδ.ne'] using
        mul_lt_mul_of_pos_left (hN₀.trans (by exact_mod_cast N₀.lt_succ_self)) hδ
    let pt (k : ℕ) (hk : k ≤ N) : unitInterval :=
      ⟨(k : ℝ) / N, by positivity, (div_le_one hN').mpr (by exact_mod_cast hk)⟩
    have htin {b y z} {α : Path x₀ y} {σ : Path y z} (h1 : ∀ t, α t ∈ (ch b).source)
        (h2 : ∀ t, σ t ∈ (ch b).source) (t : unitInterval) : (α.trans σ) t ∈ (ch b).source := by
      rw [Path.trans_apply]; split_ifs <;> [exact h1 _; exact h2 _]
    have hind (k : ℕ) : ∀ hk : k ≤ N, ∃ (b : Bool) (α : Path x₀ (γ (pt k hk))),
        (∀ t, α t ∈ (ch b).source) ∧ (pre (pt k hk)).Homotopic α := by
      induction k with
      | zero => exact fun hk => ⟨true, pre (pt 0 hk), fun _ => by
          simpa [pre, arc, show pt 0 hk = 0 from Subtype.ext (by simp [pt])] using hxW true,
          .refl _⟩
      | succ k ih =>
        intro hk; have hk0 := k.le_succ.trans hk
        obtain ⟨b, α, hα, hhom⟩ := ih hk0
        obtain ⟨b', hb'⟩ := hL (pt k hk0) trivial
        let σ := arc (pt k hk0) (pt (k + 1) hk)
        have hσ (t : unitInterval) : σ t ∈ (ch b').source := hb' <| by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
            show ((1 - (t : ℝ)) * (k / N) + t * (((k + 1 : ℕ) : ℝ) / N)) - k / N = t * (1 / N) by
              push_cast; ring, abs_of_nonneg (mul_nonneg t.2.1 (by positivity))]
          nlinarith [t.2.2, div_pos one_pos hN']
        have hsub : (pre (pt (k + 1) hk)).Homotopic ((pre (pt k hk0)).trans σ) := by
          let q : ℝ := k / (k + 1 : ℝ)
          have hq : q ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr
            (by linarith)⟩
          let φ (s : unitInterval) : ℝ :=
            if (s : ℝ) ≤ 1 / 2 then 2 * s * q else (2 - 2 * (s : ℝ)) * q + (2 * s - 1)
          let f : unitInterval → unitInterval := fun s => ⟨φ s, by
            dsimp [φ]; split_ifs with hh <;>
              exact ⟨by nlinarith only [hh, s.2.1, s.2.2, hq.1, hq.2],
                by nlinarith only [hh, s.2.1, s.2.2, hq.1, hq.2]⟩⟩
          have hf : Continuous f := Continuous.subtype_mk (Continuous.if_le (by fun_prop)
            (by fun_prop) continuous_subtype_val continuous_const fun _ h => by rw [h]; ring) _
          have heq : (pre (pt (k + 1) hk)).reparam f hf (Subtype.ext (by simp [f, φ]))
              (Subtype.ext (by norm_num [f, φ])) = (pre (pt k hk0)).trans σ := by
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            have h1 (s : unitInterval) : φ s = if (s : ℝ) ≤ 1 / 2 then 2 * s * q
                else (2 - 2 * (s : ℝ)) * q + (2 * s - 1) := rfl
            ext s; rw [Path.trans_apply]; by_cases h : (s : ℝ) ≤ 1 / 2
            · rw [dif_pos h]; change γ ⟨(1 - φ s) * 0 + φ s * pt (k + 1) hk, _⟩ = γ ⟨_, _⟩
              exact congrArg γ (Subtype.ext (by
                simp only [h1, h, ↓reduceIte, q, pt, Set.Icc.coe_zero]; push_cast; field_simp
                ring))
            · rw [dif_neg h]; change γ ⟨(1 - φ s) * 0 + φ s * pt (k + 1) hk, _⟩ = γ ⟨_, _⟩
              exact congrArg γ (Subtype.ext (by
                simp only [h1, h, ↓reduceIte, q, pt]; push_cast; field_simp; ring))
          exact heq ▸ ⟨Path.Homotopy.reparam (pre (pt (k + 1) hk)) f hf _ _⟩
        by_cases hbb : b = b'
        · subst hbb; exact ⟨b, α.trans σ, htin hα hσ, hsub.trans (hhom.hcomp (.refl σ))⟩
        · obtain ⟨β, hβ⟩ := hUV (by
            have h1 : γ (pt k hk0) ∈ (ch b).source := by simpa using hα 1
            have h2 : γ (pt k hk0) ∈ (ch b').source := by simpa [σ, arc] using hσ 0
            cases b <;> cases b'; exacts [(hbb rfl).elim, ⟨h2, h1⟩, ⟨h1, h2⟩, (hbb rfl).elim])
          have hβW (c : Bool) (t) : β t ∈ (ch c).source := by cases c; exacts [(hβ t).2, (hβ t).1]
          exact ⟨b', β.trans σ, htin (hβW b') hσ, hsub.trans
            ((hhom.trans (hswap (hloop b _ (htin hα fun _ => hβW b _)))).hcomp (.refl σ))⟩
    obtain ⟨b, α, hα, ⟨H⟩⟩ := hind N le_rfl
    have hpN : pt N le_rfl = 1 := Subtype.ext (div_self hN'.ne')
    have ht : x₀ = γ (pt N le_rfl) := (hpN ▸ γ.target).symm
    have hge : (pre (pt N le_rfl)).cast rfl ht = γ := by ext s; simp [pre, arc, hpN]
    exact Path.Homotopic.trans (hge ▸ (⟨H⟩ : ((pre (pt N le_rfl)).cast rfl ht).Homotopic
      (α.cast rfl ht))) (hloop b _ hα)
  refine simply_connected_iff_paths_homotopic'.mpr ⟨hpc, fun {y _} p₁ p₂ => hswap ?_⟩
  let σ := (hpc.joined x₀ y).somePath
  exact (Path.Homotopic.refl_trans _).symm.trans <| (((Path.Homotopic.symm_trans σ).symm.hcomp
    (.refl _)).trans (.trans_assoc σ.symm σ _)).trans <| ((Path.Homotopic.refl σ.symm).hcomp
      (hswap <| (Path.Homotopic.trans_assoc σ _ σ.symm).trans (hnull _))).trans (.symm_trans σ)

/-- Typeclass wrapper for `roundSphere_simplyConnected` when `2 ≤ m`. -/
instance instSimplyConnectedRoundSphere (m : ℕ) (r : ℝ) [hm : Fact (2 ≤ m)] [Fact (0 < r)] :
    SimplyConnectedSpace (RoundSphere m r) :=
  roundSphere_simplyConnected hm.out r

/-! #### Riemannian metric, geodesic distance, and diameter on `RoundSphere m r` -/

private noncomputable def stereoScale {m : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  4 * r ^ 2 / (‖u‖ ^ 2 + 1) ^ 2

private noncomputable def stereoInvD (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ => WithLp.toLp 2 (Fin.cases (4 * r * inner ℝ u ξ / (‖u‖ ^ 2 + 1) ^ 2)
        fun i => 2 * r * ((‖u‖ ^ 2 + 1) * ξ.ofLp i - 2 * inner ℝ u ξ * u.ofLp i) /
          (‖u‖ ^ 2 + 1) ^ 2)
      map_add' := fun _ _ => by
        ext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [inner_add_right] <;> ring
      map_smul' := fun _ _ => by
        ext k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp [inner_smul_right] <;> ring }

private lemma hasFDerivAt_stereoInvVec (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (stereoInvVec m r) (stereoInvD m r u) u := by
  have hd : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  have hns := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hden := (hasFDerivAt_inv hd).comp u (hns.add (hasFDerivAt_const (1 : ℝ) u))
  have hc (k : Fin (m + 1)) : HasFDerivAt (fun v => (stereoInvVec m r v).ofLp k)
      ((EuclideanSpace.proj k).comp (stereoInvD m r u)) u := Fin.cases
    ((((hns.sub (hasFDerivAt_const (1 : ℝ) u)).const_mul r).mul hden).congr_fderiv (by
      ext ξ; change _ = (stereoInvD m r u ξ).ofLp 0
      simp only [stereoInvD, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_zero, add_apply, sub_apply, smul_apply, zero_apply,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, comp_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, innerSL_apply_apply]
      field_simp [hd]; ring))
    (fun i => (((EuclideanSpace.proj i : _ →L[ℝ] ℝ).hasFDerivAt.const_mul (2 * r)).mul
        hden).congr_fderiv (by
      ext ξ; change _ = (stereoInvD m r u ξ).ofLp i.succ
      have hpr (w : EuclideanSpace ℝ (Fin m)) :
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) w = w.ofLp i := rfl
      simp only [stereoInvD, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_succ, add_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, comp_apply, Pi.add_apply, smul_eq_mul,
        innerSL_apply_apply, hpr]
      field_simp [hd]; ring)) k
  exact ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
    u (hasFDerivAt_pi.mpr hc)).congr_fderiv (by ext; rfl)

private lemma stereoInvD_orth (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u ξ : EuclideanSpace ℝ (Fin m)) : inner ℝ (stereoInvD m r u ξ) (stereoInvVec m r u) = 0 := by
  have hd := (hasFDerivAt_stereoInvVec m r u).inner ℝ (hasFDerivAt_stereoInvVec m r u)
  rw [show (fun v => inner ℝ (stereoInvVec m r v) (stereoInvVec m r v)) = fun _ => r ^ 2 from
    funext fun v => by rw [real_inner_self_eq_norm_sq, stereoInvVec_norm m hr.out]] at hd
  have h0 := congrArg (· ξ) (hd.unique (hasFDerivAt_const (r ^ 2) u))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply] at h0
  rw [real_inner_comm] at h0; linarith

private lemma euc_inner_eq {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ∑ i, a.ofLp i * b.ofLp i = inner ℝ a b := by simp [PiLp.inner_apply, mul_comm]

private lemma stereoInvD_inner (m : ℕ) (r : ℝ) (u ξ η : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (stereoInvD m r u ξ) (stereoInvD m r u η) = stereoScale r u * inner ℝ ξ η := by
  have hd : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [← euc_inner_eq, Fin.sum_univ_succ]
  simp only [stereoInvD, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Fin.cases_zero, Fin.cases_succ]
  let d := ‖u‖ ^ 2 + 1; let c := 2 * r / d ^ 2
  have hs : ∑ i : Fin m, 2 * r * (d * ξ.ofLp i - 2 * inner ℝ u ξ * u.ofLp i) / d ^ 2 *
      (2 * r * (d * η.ofLp i - 2 * inner ℝ u η * u.ofLp i) / d ^ 2) =
      c ^ 2 * (d ^ 2 * ∑ i, ξ.ofLp i * η.ofLp i -
        2 * d * inner ℝ u η * ∑ i, u.ofLp i * ξ.ofLp i -
        2 * d * inner ℝ u ξ * ∑ i, u.ofLp i * η.ofLp i +
        4 * inner ℝ u ξ * inner ℝ u η * ∑ i, u.ofLp i ^ 2) := by
    simp only [c, mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]; simp only [c, d, euc_inner_eq, euc_sum_sq, stereoScale]; field_simp [hd]; ring

/-- Coordinate formula for the tangential left-inverse of `stereoInvD m r u`. -/
noncomputable def stereoProjFun (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => (w.ofLp 0 * u.ofLp i + (‖u‖ ^ 2 + 1) / 2 * w.ofLp i.succ -
    (∑ j, w.ofLp j.succ * u.ofLp j) * u.ofLp i) / r

lemma stereoProjD_add (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoProjFun m r u (w₁ + w₂) = stereoProjFun m r u w₁ + stereoProjFun m r u w₂ := by
  ext i; simp only [stereoProjFun, PiLp.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma stereoProjD_smul (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoProjFun m r u (c • w) = c • stereoProjFun m r u w := by
  ext i; simp only [stereoProjFun, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- Tangential left-inverse of the stereographic differential `stereoInvD m r u`. -/
noncomputable def stereoProjD (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨stereoProjFun m r u, stereoProjD_add m r u⟩, stereoProjD_smul m r u⟩

private lemma stereoProjD_comp_invD (m : ℕ) {r : ℝ} (hr : 0 < r)
    (u ξ : EuclideanSpace ℝ (Fin m)) : stereoProjD m r u (stereoInvD m r u ξ) = ξ := by
  have hd : ‖u‖ ^ 2 + 1 ≠ 0 := by positivity
  have hs : ∑ j : Fin m, (stereoInvD m r u ξ).ofLp j.succ * u.ofLp j =
      2 * r * (1 - ‖u‖ ^ 2) * inner ℝ u ξ / (‖u‖ ^ 2 + 1) ^ 2 := by
    rw [show 2 * r * (1 - ‖u‖ ^ 2) * inner ℝ u ξ = 2 * r * ((‖u‖ ^ 2 + 1) * ∑ j, u.ofLp j *
        ξ.ofLp j - 2 * inner ℝ u ξ * ∑ j, u.ofLp j ^ 2) by rw [euc_inner_eq, euc_sum_sq]; ring]
    simp only [stereoInvD, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cases_succ, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have := hr.ne'; ext i; simp only [stereoProjD, stereoProjFun, stereoInvD,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero,
    Fin.cases_succ] at hs ⊢; rw [hs]; field_simp; ring

private lemma stereoInvD_comp_projD (m : ℕ) {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoInvD m r u (stereoProjD m r u w) =
      w - (inner ℝ w (stereoInvVec m r u) / r ^ 2) • stereoInvVec m r u := by
  have := hr.ne'
  let S : ℝ := ∑ j : Fin m, w.ofLp j.succ * u.ofLp j
  have hup : inner ℝ u (stereoProjD m r u w) =
      (w.ofLp 0 * ‖u‖ ^ 2 + (1 - ‖u‖ ^ 2) / 2 * S) / r := by
    rw [← euc_inner_eq, show w.ofLp 0 * ‖u‖ ^ 2 + (1 - ‖u‖ ^ 2) / 2 * S =
      w.ofLp 0 * ∑ i, u.ofLp i ^ 2 + (‖u‖ ^ 2 + 1) / 2 * S - S * ∑ i, u.ofLp i ^ 2 by
        rw [euc_sum_sq]; ring]
    simp only [stereoProjD, stereoProjFun, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, S, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hwp : inner ℝ w (stereoInvVec m r u) =
      r * (w.ofLp 0 * (‖u‖ ^ 2 - 1) + 2 * S) / (‖u‖ ^ 2 + 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, stereoInvVec,
      Fin.cases_zero, Fin.cases_succ, S, Finset.mul_sum, mul_add, add_div, Finset.sum_div]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
  ext k; refine Fin.cases ?_ (fun i => ?_) k
  · change 4 * r * inner ℝ u (stereoProjD m r u w) / (‖u‖ ^ 2 + 1) ^ 2 =
      w.ofLp 0 - inner ℝ w (stereoInvVec m r u) / r ^ 2 * (r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1))
    rw [hup, hwp]; field_simp; ring
  · change 2 * r * ((‖u‖ ^ 2 + 1) * ((w.ofLp 0 * u.ofLp i + (‖u‖ ^ 2 + 1) / 2 * w.ofLp i.succ -
        S * u.ofLp i) / r) - 2 * inner ℝ u (stereoProjD m r u w) * u.ofLp i) / (‖u‖ ^ 2 + 1) ^ 2 =
      w.ofLp i.succ - inner ℝ w (stereoInvVec m r u) / r ^ 2 * (2 * r * u.ofLp i / (‖u‖ ^ 2 + 1))
    rw [hup, hwp]; field_simp; ring

private lemma stereoTrans_fderiv (m : ℕ) {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
    HasFDerivAt (stereoTrans m) ((‖u‖ ^ 2)⁻¹ • (.id ℝ (EuclideanSpace ℝ (Fin m)) -
      ((2 / ‖u‖ ^ 2) • innerSL ℝ u).smulRight u)) u :=
  (((hasFDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))).comp u
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt).smul (hasFDerivAt_id u)).congr_fderiv
    (by have := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu); ext ξ i; simp [two_smul]; field_simp; ring)

private lemma contMDiff_roundSphere_val (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ContMDiff (𝓡 m) (𝓡 (m + 1)) ∞
      (RoundSphere.val : RoundSphere m r → EuclideanSpace ℝ (Fin (m + 1))) := fun p => by
  rw [contMDiffAt_iff]; refine ⟨(isEmbedding_roundSphere_val m r).continuous.continuousAt, ?_⟩
  simp only [chartAt_roundSphere_eq, extChartAt, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, range_id]; split_ifs
  · exact ((poleFlipCLM m).contDiff.comp (contDiff_stereoInvVec m r)).contDiffAt.contDiffWithinAt
  · exact (contDiff_stereoInvVec m r).contDiffAt.contDiffWithinAt

/-- Ambient tangent embedding `ι_p = d(val)_p : T_p S^m(r) →L[ℝ] ℝ^{m + 1}`. -/
noncomputable def sphereEmb (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  mfderiv (𝓡 m) (𝓡 (m + 1)) RoundSphere.val p

private lemma sphereEmb_eq (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    (sphereEmb m r p : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) =
      @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
        ((poleFlipCLM m).comp (stereoInvD m r (stereoS m r p)))
        (stereoInvD m r (stereoN m r p)) := by
  simp only [sphereEmb, mfderiv, (contMDiff_roundSphere_val m r p).mdifferentiableAt inf_ne,
    ↓reduceIte, writtenInExtChartAt, chartAt_roundSphere_eq, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    fderivWithin_univ]; split_ifs
  · exact ((poleFlipCLM m).hasFDerivAt.comp _ (hasFDerivAt_stereoInvVec m r _)).fderiv
  · exact (hasFDerivAt_stereoInvVec m r _).fderiv

private lemma sphereEmb_orth (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r)
    (v : TangentSpace (𝓡 m) p) : inner ℝ (sphereEmb m r p v) p.val = 0 := by
  have he : sphereEmb m r p v = _ := congrArg (· v) (sphereEmb_eq m r p)
  rw [he]; split_ifs with hp
  · rw [congrArg RoundSphere.val ((stereoS m r).left_inv
      (by change _ ≠ -r; linarith [hr.out])).symm]
    exact (poleFlipCLM_inner m _ _).trans (stereoInvD_orth m r _ v)
  · rw [congrArg RoundSphere.val ((stereoN m r).left_inv hp).symm]
    exact stereoInvD_orth m r _ v

/-- Ambient orthogonal projection `π_p : ℝ^{m + 1} →L[ℝ] T_p S^m(r)`. -/
noncomputable def spherePrj (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] TangentSpace (𝓡 m) p :=
  @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
    ((stereoProjD m r (stereoS m r p)).comp (poleFlipCLM m))
    (stereoProjD m r (stereoN m r p))

private lemma spherePrj_emb (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r)
    (v : TangentSpace (𝓡 m) p) : spherePrj m r p (sphereEmb m r p v) = v := by
  have hv : sphereEmb m r p v = _ := congrArg (· v) (sphereEmb_eq m r p)
  rw [hv, spherePrj]; by_cases hp : p.val.ofLp 0 = r <;> simp only [hp, ↓reduceIte]
  · exact (congrArg (stereoProjD m r _) (poleFlipCLM_invol m _)).trans
      (stereoProjD_comp_invD m hr.out _ v)
  · exact stereoProjD_comp_invD m hr.out _ v

private lemma sphereEmb_prj (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    sphereEmb m r p (spherePrj m r p w) = w - (inner ℝ w p.val / r ^ 2) • p.val := by
  have he : sphereEmb m r p _ = _ := congrArg (· (spherePrj m r p w)) (sphereEmb_eq m r p)
  rw [he, spherePrj]; by_cases hp : p.val.ofLp 0 = r <;> simp only [hp, ↓reduceIte]
  · change poleFlipCLM m (stereoInvD m r _ (stereoProjD m r _ (poleFlipCLM m w))) = _
    have hv : poleFlipCLM m (stereoInvVec m r (stereoS m r p)) = p.val :=
      congrArg RoundSphere.val ((stereoS m r).left_inv (by change _ ≠ -r; linarith [hr.out]))
    rw [stereoInvD_comp_projD m hr.out, map_sub, map_smul, poleFlipCLM_invol, hv,
      ← poleFlipCLM_inner m (poleFlipCLM m w), poleFlipCLM_invol, hv]
  · exact (stereoInvD_comp_projD m hr.out _ w).trans
      (by rw [show stereoInvVec m r _ = p.val from
        congrArg RoundSphere.val ((stereoN m r).left_inv hp)])

private lemma val_comp_chart_symm_fderiv (m : ℕ) (r : ℝ) [Fact (0 < r)]
    {e : OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin m)) (RoundSphere m r))
    (u ξ : EuclideanSpace ℝ (Fin m)) :
    sphereEmb m r (e.symm u) (mfderiv (𝓡 m) (𝓡 m) e.symm u ξ) =
      fderiv ℝ (RoundSphere.val ∘ e.symm) u ξ := by
  have het : e.target = univ := by rcases he with rfl | rfl <;> rfl
  exact (congrArg (· ξ) (mfderiv_comp u
    ((contMDiff_roundSphere_val m r _).mdifferentiableAt inf_ne)
    (((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
      (IsManifold.subset_maximalAtlas he) u (het ▸ trivial)).contMDiffAt
      (het ▸ univ_mem)).mdifferentiableAt inf_ne))).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)

private lemma sphere_triv_symmL (m : ℕ) (r : ℝ) [Fact (0 < r)] {p q : RoundSphere m r}
    (hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin m)) p).source) (ξ : EuclideanSpace ℝ (Fin m)) :
    sphereEmb m r q
      ((trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).symmL ℝ q ξ) =
      @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
        (poleFlipCLM m (stereoInvD m r (stereoS m r q) ξ))
        (stereoInvD m r (stereoN m r q) ξ) := by
  let e := chartAt (EuclideanSpace ℝ (Fin m)) p
  have hsu := ((contMDiffOn_chart_symm (I := 𝓡 m) (n := ∞) (x := p) (e q)
    (e.map_source hq)).contMDiffAt (e.open_target.mem_nhds (e.map_source hq))).mdifferentiableAt
    (by simp)
  have hsym : (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).symmL ℝ q ξ =
      mfderiv (𝓡 m) (𝓡 m) e.symm (e q) ξ := by
    rw [show ((trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).symmL ℝ q :
        _ →L[ℝ] _) = _ from (tangentBundleCore (𝓡 m) (RoundSphere m r)).trivializationAt_symmL hq]
    simp [mfderiv, hsu, writtenInExtChartAt, extChartAt, tangentBundleCore, e, e.left_inv hq]; rfl
  have h1 := val_comp_chart_symm_fderiv m r (chart_mem_atlas _ p) (e q) ξ
  rw [show e.symm (e q) = q from e.left_inv hq] at h1
  refine (congrArg _ hsym).trans (h1.trans ?_)
  dsimp only [e]; rw [chartAt_roundSphere_eq p]; split_ifs
  · exact congrArg (· ξ)
      ((poleFlipCLM m).hasFDerivAt.comp _ (hasFDerivAt_stereoInvVec m r _)).fderiv
  · exact congrArg (· ξ) (hasFDerivAt_stereoInvVec m r _).fderiv

/-- Standard Euclidean inner product as a continuous `ℝ`-bilinear map. -/
noncomputable def eucInnerCLM (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => innerSL ℝ v
      map_add' := fun u v => map_add (innerSL ℝ) u v
      map_smul' := fun c v => map_smul (innerSL ℝ) c v }

/-- Pointwise round inner product bilinear form on `RoundSphere m r`. -/
noncomputable def sphereInnerCLM (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] TangentSpace (𝓡 m) p →L[ℝ] ℝ :=
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := sphereEmb m r p
  ((eucInnerCLM (m + 1)).bilinearComp L L :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)

lemma sphereMetric_pos (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r)
    (v : TangentSpace (𝓡 m) p) (hv : v ≠ 0) : 0 < sphereInnerCLM m r p v v := by
  have := hr.out; let v' : EuclideanSpace ℝ (Fin m) := v
  have hv' : 0 < inner ℝ v' v' := real_inner_self_pos.mpr hv
  change 0 < inner ℝ ((sphereEmb m r p : _ →L[ℝ] _) v') ((sphereEmb m r p : _ →L[ℝ] _) v')
  rw [sphereEmb_eq m r p]; split_ifs
  · change 0 < inner ℝ (poleFlipCLM m (stereoInvD m r _ v')) (poleFlipCLM m (stereoInvD m r _ v'))
    rw [poleFlipCLM_inner, stereoInvD_inner, stereoScale]; positivity
  · change 0 < inner ℝ (stereoInvD m r _ v') (stereoInvD m r _ v')
    rw [stereoInvD_inner, stereoScale]; positivity

lemma sphereMetric_smooth (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ContMDiff (𝓡 m)
      ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) ∞
      (fun p : RoundSphere m r =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) p
          (sphereInnerCLM m r p)) := fun p => by
  have hsc : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin m) =>
      stereoScale r u • innerSL ℝ (E := EuclideanSpace ℝ (Fin m))) :=
    (contDiff_const.div (((contDiff_euc_norm_sq m).add contDiff_const).pow 2)
      fun _ => by positivity).smul contDiff_const
  let e := chartAt (EuclideanSpace ℝ (Fin m)) p
  have hp : p ∈ e.source := mem_chart_source _ p
  rw [contMDiffAt_section p]
  refine (hsc.contMDiff.contMDiffAt.comp p ((contMDiffOn_chart p hp).contMDiffAt
    (e.open_source.mem_nhds hp))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  ext ξ η; refine (bilin_triv_apply p hq (sphereInnerCLM m r q) ξ η).trans ?_
  let sL := (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).symmL ℝ q
  change inner ℝ (sphereEmb m r q (sL ξ)) (sphereEmb m r q (sL η)) =
    stereoScale r (e q) * inner ℝ ξ η
  rw [sphere_triv_symmL m r hq, sphere_triv_symmL m r hq]
  by_cases hpn : p.val.ofLp 0 = r <;>
    simp [hpn, poleFlipCLM_inner, stereoInvD_inner, e, chartAt_roundSphere_eq p]

/-- Smooth round Riemannian metric tensor on `RoundSphere m r`. -/
noncomputable def roundSphereMetric (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) where
  inner p := sphereInnerCLM m r p
  symm p v w := real_inner_comm (sphereEmb m r p w) (sphereEmb m r p v)
  pos p v hv := sphereMetric_pos m r p v hv
  isVonNBounded p := posDef_isVonNBounded (sphereMetric_pos m r p)
  contMDiff := sphereMetric_smooth m r

/-- `RiemannianBundle` instance on `RoundSphere m r`. -/
noncomputable instance instRiemannianBundleRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    RiemannianBundle (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).toRiemannianMetric⟩

/-- `IsContMDiffRiemannianBundle` instance on `RoundSphere m r`. -/
instance instIsContMDiffRiemannianRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).inner, (roundSphereMetric m r).contMDiff, fun _ _ _ => rfl⟩

/-- `IsContinuousRiemannianBundle` instance on `RoundSphere m r`. -/
instance instIsContinuousRiemannianRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).inner, (roundSphereMetric m r).contMDiff.continuous, fun _ _ _ => rfl⟩

private lemma sphere_inner_eq (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r)
    (v w : TangentSpace (𝓡 m) p) :
    inner ℝ v w = inner ℝ (sphereEmb m r p v) (sphereEmb m r p w) := rfl

private lemma speed_continuousOn_Icc {k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    [RiemannianBundle (TangentSpace (𝓡 k) : N → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : N → Type _)]
    {c : ℝ → N} (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 k) 1 c (Icc 0 1)) :
    ContinuousOn (fun t => ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) c (Icc 0 1) t 1‖) (Icc 0 1) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 k) 0 (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : N → Type _) := IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 0
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) := fun _ _ =>
    (contMDiffAt_totalSpace.mpr
      ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := (1 : ℝ))⟩).contMDiffWithinAt
  have hsec : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 k).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 0
      (fun t => (⟨c t, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) c (Icc 0 1) t 1⟩ : TangentBundle (𝓡 k) N))
      (Icc 0 1) :=
    (hc.contMDiffOn_tangentMapWithin le_rfl (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn).comp h1
      fun _ ht => ht
  exact (Real.continuous_sqrt.comp_continuousOn (by
    simpa only [← real_inner_self_eq_norm_sq] using (hsec.inner_bundle hsec).continuousOn)).congr
    fun _ _ => (Real.sqrt_sq (norm_nonneg _)).symm

private lemma sphere_speed {m : ℕ} {r : ℝ} [Fact (0 < r)] {γ : ℝ → RoundSphere m r} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) γ t) :
    ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1‖ = ‖deriv (fun s => (γ s).val) t‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, sphere_inner_eq,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact congrArg norm ((congrArg (· (1 : ℝ)) (mfderiv_comp t
    ((contMDiff_roundSphere_val m r _).mdifferentiableAt inf_ne) hγ)).symm.trans
    (by change mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s => (γ s).val) t 1 = _
        rw [mfderiv_eq_fderiv]; rfl))

private lemma sphere_geodesic (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)]
    (p q : RoundSphere m r) :
    ∃ γ : ℝ → RoundSphere m r, ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1‖ = r * Real.arccos (inner ℝ p.val q.val / r ^ 2)) ∧
      riemannianEDist (𝓡 m) p q ≤ .ofReal (r * Real.arccos (inner ℝ p.val q.val / r ^ 2)) := by
  have hr0 : 0 < r := hr.out
  let a := inner ℝ p.val q.val / r ^ 2
  have ha : |a| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr0), div_le_one (sq_pos_of_pos hr0)]
    exact sphere_abs_inner_le p q
  let θ := Real.arccos a
  obtain ⟨w, hnw, hpw, hqw⟩ : ∃ w : EuclideanSpace ℝ (Fin (m + 1)),
      ‖w‖ = r ∧ inner ℝ p.val w = 0 ∧ q.val = Real.cos θ • p.val + Real.sin θ • w := by
    let v := q.val - a • p.val
    have hpv : inner ℝ p.val v = 0 := by
      rw [inner_sub_right, inner_smul_right, sphere_inner_self,
        div_mul_cancel₀ _ (pow_ne_zero 2 hr0.ne'), sub_self]
    have hnv : ‖v‖ = r * Real.sin θ := by
      rw [Real.sin_arccos, ← Real.sqrt_sq (norm_nonneg v), show ‖v‖ ^ 2 = r ^ 2 * (1 - a ^ 2) by
        rw [norm_sub_sq_real, norm_smul, p.norm_val, q.norm_val, inner_smul_right,
          Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm p.val q.val,
          show inner ℝ p.val q.val = a * r ^ 2 by dsimp [a]; field_simp]; ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    by_cases hs0 : Real.sin θ = 0
    · let _ := Module.nontrivial_of_finrank_pos (R := ℝ) (M := (Submodule.span ℝ {p.val})ᗮ) (by
        have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p.val})
        have := finrank_span_singleton (K := ℝ) (norm_ne_zero_iff.mp (p.norm_val.trans_ne hr0.ne'))
        rw [finrank_euclideanSpace_fin] at *; have := Nat.pos_of_ne_zero hm.out; omega)
      obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : (Submodule.span ℝ {p.val})ᗮ)
      refine ⟨(r / ‖u‖) • u, by rw [norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr fun h => hu0 (Subtype.ext h))],
        by rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu,
          mul_zero], by
          rw [hs0, zero_smul, add_zero, Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2]
          exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [hnv, hs0, mul_zero]))⟩
    · have hsp : 0 < Real.sin θ := (Real.sin_arccos a ▸ Real.sqrt_nonneg _).lt_of_ne' hs0
      exact ⟨(Real.sin θ)⁻¹ • v, by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hnv, mul_comm r,
            inv_mul_cancel_left₀ hs0], by rw [inner_smul_right, hpv, mul_zero],
        by rw [smul_inv_smul₀ hs0, Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2]
           dsimp [v]; abel⟩
  have hon (s₁ s₂ : ℝ) : ‖s₁ • p.val + s₂ • w‖ ^ 2 = (s₁ ^ 2 + s₂ ^ 2) * r ^ 2 := by
    simp [norm_add_sq_real, norm_smul, p.norm_val, hnw, inner_smul_left, inner_smul_right, hpw,
      mul_pow]; ring
  let c (t : ℝ) := Real.cos (θ * t) • p.val + Real.sin (θ * t) • w
  let γ (t : ℝ) : RoundSphere m r := ⟨c t, by
    nlinarith [norm_nonneg (c t), hon (Real.cos (θ * t)) (Real.sin (θ * t)),
      Real.cos_sq_add_sin_sq (θ * t)]⟩
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ γ := fun t => by
    rw [contMDiffAt_iff]
    refine ⟨((isEmbedding_roundSphere_val m r).continuous_iff.mpr hc.continuous).continuousAt, ?_⟩
    have hf {g : ℝ → EuclideanSpace ℝ (Fin (m + 1))} (hg : ContDiff ℝ ∞ g) (h : (g t).ofLp 0 ≠ r) :
        ContDiffWithinAt ℝ ∞ (fun s => WithLp.toLp 2 fun i : Fin m =>
          (g s).ofLp i.succ / (r - (g s).ofLp 0)) (range id) t :=
      ((contDiffAt_piLp 2).mpr fun i => (by fun_prop : ContDiffAt ℝ ∞ (fun s => (g s).ofLp i.succ)
        t).div (by fun_prop : ContDiffAt ℝ ∞ (fun s => r - (g s).ofLp 0) t)
          (sub_ne_zero.mpr h.symm)).contDiffWithinAt
    change ContDiffWithinAt ℝ ∞ (extChartAt (𝓡 m) (γ t) ∘ γ) _ t
    by_cases ht : (c t).ofLp 0 = r
    · simpa [comp_def, extChartAt, chartAt_roundSphere_eq, γ, ht, stereoS, stereoFwd, poleFlip]
        using hf ((poleFlipCLM m).contDiff.comp hc)
          (by simp [poleFlipCLM, poleFlipFun, ht]; linarith)
    · simpa [comp_def, extChartAt, chartAt_roundSphere_eq, γ, ht, stereoN, stereoFwd] using hf hc ht
  have hγ0 : γ 0 = p := sphere_ext (by simp [γ, c])
  have hγ1 : γ 1 = q := sphere_ext (by simp [γ, c, hqw])
  have hs (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1‖ = r * θ := by
    let v := (-θ * Real.sin (θ * t)) • p.val + (θ * Real.cos (θ * t)) • w
    have hd : HasDerivAt c v t := (((((hasDerivAt_id t).const_mul θ).cos).smul_const p.val).add
      ((((hasDerivAt_id t).const_mul θ).sin).smul_const w)).congr_deriv
      (by simp [v, mul_comm _ θ, neg_mul, neg_smul])
    rw [sphere_speed ((hγ t).mdifferentiableAt inf_ne), hd.deriv]
    nlinarith [norm_nonneg v, mul_nonneg hr0.le (Real.arccos_nonneg a),
      hon (-θ * Real.sin (θ * t)) (θ * Real.cos (θ * t)),
      show ((-θ * Real.sin (θ * t)) ^ 2 + (θ * Real.cos (θ * t)) ^ 2) * r ^ 2 = (r * θ) ^ 2 by
        linear_combination (r * θ) ^ 2 * Real.sin_sq_add_cos_sq (θ * t)]
  refine ⟨γ, hγ, hγ0, hγ1, hs, (riemannianEDist_le_pathELength
    ((hγ.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn) hγ0 hγ1 zero_le_one).trans_eq ?_⟩
  rw [pathELength_eq_lintegral_mfderiv_Icc, setLIntegral_congr_fun measurableSet_Icc
    fun t _ => by rw [← ofReal_norm, hs t], setLIntegral_const, Real.volume_Icc]; simp [θ, a]

lemma roundSphere_riemannianEDist_ne_top (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)]
    (p q : RoundSphere m r) : riemannianEDist (𝓡 m) p q ≠ ⊤ :=
  (sphere_geodesic m r p q).elim fun _ h => (h.2.2.2.2.trans_lt ENNReal.ofReal_lt_top).ne

/-- Canonical Riemannian `MetricSpace` on `RoundSphere m r` (`m ≥ 1`, `r > 0`). -/
noncomputable instance instMetricSpaceRoundSphere (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    MetricSpace (RoundSphere m r) :=
  (EMetricSpace.ofRiemannianMetric (𝓡 m) (RoundSphere m r)).toMetricSpace
    (roundSphere_riemannianEDist_ne_top m r)

/-- `IsRiemannianManifold` instance on `RoundSphere m r` (`m ≥ 1`, `r > 0`). -/
instance instIsRiemannianManifoldRoundSphere (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    IsRiemannianManifold (𝓡 m) (RoundSphere m r) := ⟨fun _ _ => rfl⟩

/-- Exact great-circle distance, diameter `π r`, and minimizing geodesics on `RoundSphere m r`. -/
theorem roundSphere_dist_and_diam (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)] :
    (∀ p q : RoundSphere m r,
      dist p q = r * Real.arccos (@inner ℝ _ _ p.val q.val / r ^ 2)) ∧
    Metric.diam (univ : Set (RoundSphere m r)) = Real.pi * r ∧
    (∀ p q : RoundSphere m r, ∃ γ : ℝ → RoundSphere m r,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1‖ = dist p q) := by
  have hr0 : 0 < r := hr.out
  let _ : IsContMDiffRiemannianBundle (𝓡 m) 0 (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) bot_le
  have hdist (p q : RoundSphere m r) :
      dist p q = r * Real.arccos (inner ℝ p.val q.val / r ^ 2) := by
    let a := inner ℝ p.val q.val / r ^ 2
    refine le_antisymm (by
      rw [dist_edist, IsRiemannianManifold.out (I := 𝓡 m)]
      exact (sphere_geodesic m r p q).elim fun _ h => ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hr0.le (Real.arccos_nonneg _)) h.2.2.2.2) ?_
    · have hle_s {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : dist p q < ρ) :
          r * Real.arccos (s * a) - r * Real.arccos s ≤ ρ := by
        obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ := exists_lt_locally_constant_of_riemannianEDist_lt
          (by rwa [← IsRiemannianManifold.out (I := 𝓡 m), edist_lt_ofReal] :
            riemannianEDist (𝓡 m) p q < .ofReal ρ) zero_lt_one
        let c (t : ℝ) := (γ t).val
        have hc : ContDiff ℝ 1 c := contMDiff_iff_contDiff.mp
          (((contMDiff_roundSphere_val m r).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγ)
        let u (t : ℝ) := inner ℝ p.val (c t) / r ^ 2
        have hu (t : ℝ) : |u t| ≤ 1 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hr0), div_le_one (sq_pos_of_pos hr0)]
          exact sphere_abs_inner_le p (γ t)
        have hpos (t : ℝ) : 0 < 1 - (s * u t) ^ 2 := by
          have := abs_le.mp (hu t)
          nlinarith [sq_nonneg (u t), show u t ^ 2 ≤ 1 by nlinarith,
            show s ^ 2 < 1 by nlinarith only [hs.1, hs.2]]
        let g' (t : ℝ) := -(s * inner ℝ p.val (deriv c t)) / (r * Real.sqrt (1 - (s * u t) ^ 2))
        have hcd (t) := (hc.differentiable one_ne_zero t).hasDerivAt
        have hgd (t : ℝ) : HasDerivAt (fun τ => r * Real.arccos (s * u τ)) (g' t) t := by
          have := abs_le.mp (hu t)
          exact (((Real.hasDerivAt_arccos (by nlinarith only [hs.1, hs.2, this.1, this.2])
            (by nlinarith only [hs.1, hs.2, this.1, this.2])
            ).comp t ((((hasDerivAt_const t p.val).inner ℝ (hcd t)).div_const _).const_mul s)
            ).const_mul r).congr_deriv
              (by simp only [g', u, inner_zero_left, add_zero]
                  have := (Real.sqrt_pos.mpr (hpos t)).ne'; field_simp)
        have hle (t : ℝ) : g' t ≤ ‖deriv c t‖ := by
          have hcn := (hcd t).inner ℝ (hcd t)
          rw [show (fun τ => inner ℝ (c τ) (c τ)) = fun _ => r ^ 2 from
            funext fun τ => sphere_inner_self (γ τ)] at hcn
          have horth : inner ℝ (c t) (deriv c t) = 0 := by
            linarith [hcn.unique (hasDerivAt_const t (r ^ 2)), real_inner_comm (deriv c t) (c t)]
          have hcs := pow_le_pow_left₀ (abs_nonneg _)
            (abs_real_inner_le_norm (p.val - u t • c t) (deriv c t)) 2
          rw [sq_abs, mul_pow, inner_sub_left, inner_smul_left, conj_trivial, horth, mul_zero,
            sub_zero, norm_sub_sq_real, norm_smul, p.norm_val, (γ t).norm_val, inner_smul_right,
            Real.norm_eq_abs, mul_pow, sq_abs,
            show inner ℝ p.val (c t) = u t * r ^ 2 by dsimp [u]; field_simp] at hcs
          have hden := mul_pos hr0 (Real.sqrt_pos.mpr (hpos t))
          rw [div_le_iff₀ hden]; by_cases hneg : 0 ≤ -(s * inner ℝ p.val (deriv c t))
          · refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, mul_pow, Real.sq_sqrt (hpos t).le]
            have hs2 : s ^ 2 ≤ 1 := by nlinarith only [hs.1, hs.2]
            nlinarith [mul_le_mul_of_nonneg_right hs2 (sq_nonneg (inner ℝ p.val (deriv c t))),
              sq_nonneg (s * u t), mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg (r * u t * ‖deriv c
                t‖))]
          · linarith [mul_nonneg (norm_nonneg (deriv c t)) hden.le]
        have hcdc : Continuous fun t => ‖deriv c t‖ :=
          continuous_norm.comp (hc.continuous_deriv le_rfl)
        have hg'c : Continuous g' := by
          have := hc.continuous; have := hc.continuous_deriv le_rfl
          exact Continuous.div (by fun_prop) (by fun_prop)
            fun t => (mul_pos hr0 (Real.sqrt_pos.mpr (hpos t))).ne'
        rw [pathELength_eq_lintegral_mfderiv_Icc, setLIntegral_congr_fun measurableSet_Icc
            fun t _ => by rw [← ofReal_norm, sphere_speed ((hγ t).mdifferentiableAt
              one_ne_zero)],
          ← ofReal_integral_eq_lintegral_ofReal (hcdc.continuousOn.integrableOn_compact
            isCompact_Icc) (Eventually.of_forall fun _ => norm_nonneg _),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hρ)] at hlen
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
          (hg'c.intervalIntegrable (μ := volume) 0 1)
        simp only [u, c, hγ1, hγ0, sphere_inner_self, div_self (pow_ne_zero 2 hr0.ne'),
          mul_one] at hftc
        linarith [intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hg'c.intervalIntegrable 0 1) (hcdc.intervalIntegrable 0 1) fun t _ => hle t]
      refine le_of_tendsto ?_ (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hs =>
        le_of_forall_pos_le_add fun _ hε => hle_s hs (lt_add_of_pos_right _ hε))
      rw [show r * Real.arccos a = r * Real.arccos (1 * a) - r * Real.arccos 1 by simp]
      exact (by fun_prop : Continuous fun s => r * Real.arccos (s * a) -
        r * Real.arccos s).continuousAt.continuousWithinAt
  refine ⟨hdist, le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun _ _ _ _ => by
      rw [hdist, mul_comm]; exact mul_le_mul_of_nonneg_right (Real.arccos_le_pi _) hr0.le) ?_,
    fun p q => let ⟨γ, h1, h2, h3, h4, _⟩ := sphere_geodesic m r p q
      ⟨γ, h1, h2, h3, fun t => by rw [h4, hdist]⟩⟩
  let p₀ := stereoInvPt m r 0
  refine le_trans ?_ (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ p₀) (mem_univ (poleFlip m r p₀)))
  rw [hdist, show inner ℝ p₀.val (poleFlip m r p₀).val = -(r ^ 2) by
    simp [p₀, stereoInvPt, stereoInvVec, poleFlip, poleFlipCLM, poleFlipFun, PiLp.inner_apply,
      Fin.sum_univ_succ]; ring, neg_div, div_self (pow_ne_zero 2 hr0.ne'), Real.arccos_neg_one,
    mul_comm]

/-! #### Levi-Civita connection, curvature, and volume on `RoundSphere` -/

private lemma contMDiff_sphereEmb_apply (m : ℕ) (r : ℝ) [Fact (0 < r)]
    {Y : (p : RoundSphere m r) → TangentSpace (𝓡 m) p} (hY : IsSmoothVectorField m Y) :
    ContMDiff (𝓡 m) (𝓡 (m + 1)) ∞ (fun p => sphereEmb m r p (Y p)) := fun p =>
  (contMDiffAt_totalSpace.mp (((contMDiff_roundSphere_val m r).contMDiff_tangentMap le_rfl
    (⟨p, Y p⟩ : TangentBundle (𝓡 m) (RoundSphere m r))).comp p (hY p))).2.congr_of_eventuallyEq
    (Eventually.of_forall fun _ => by simp; rfl)

/-- Ambient tangential-projection covariant derivative operator on `RoundSphere`. -/
noncomputable def sphereCovOp (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (Y : (p : RoundSphere m r) → TangentSpace (𝓡 m) p) (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] TangentSpace (𝓡 m) p :=
  (spherePrj m r p).comp (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p)

private lemma mdifferentiableAt_sphereEmb_apply (m : ℕ) (r : ℝ) [Fact (0 < r)]
    {W : (q : RoundSphere m r) → TangentSpace (𝓡 m) q} {p : RoundSphere m r}
    (hW : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (W q : TangentBundle (𝓡 m) (RoundSphere m r))) p) :
    MDifferentiableAt (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (W q)) p := by
  have hc := (((contMDiff_roundSphere_val m r).contMDiff_tangentMap (m := ∞) le_rfl
    (⟨p, W p⟩ : TangentBundle (𝓡 m) (RoundSphere m r))).mdifferentiableAt inf_ne).comp p hW
  rw [mdifferentiableAt_totalSpace] at hc; exact hc.2.congr_of_eventuallyEq
    (.of_forall fun _ => by simp; rfl)

lemma sphereCov_add (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (Y Z : (p : RoundSphere m r) → TangentSpace (𝓡 m) p) (p : RoundSphere m r)
    (hY : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Y q : TangentBundle (𝓡 m) (RoundSphere m r))) p)
    (hZ : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Z q : TangentBundle (𝓡 m) (RoundSphere m r))) p) :
    sphereCovOp m r (Y + Z) p = sphereCovOp m r Y p + sphereCovOp m r Z p := by
  ext v
  have hm := congrArg (· v) (mfderiv_add (f := fun q => sphereEmb m r q (Y q))
    (g := fun q => sphereEmb m r q (Z q))
    (mdifferentiableAt_sphereEmb_apply m r hY) (mdifferentiableAt_sphereEmb_apply m r hZ))
  have hmv : (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q ((Y + Z) q)) p v :
      EuclideanSpace ℝ (Fin (m + 1))) =
      id (α := EuclideanSpace ℝ (Fin (m + 1)))
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p v) +
      id (α := EuclideanSpace ℝ (Fin (m + 1)))
        (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Z q)) p v) := by
    rw [show (fun q => sphereEmb m r q ((Y + Z) q)) =
      (fun q => sphereEmb m r q (Y q)) + fun q => sphereEmb m r q (Z q) from
      funext fun _ => map_add _ _ _]; exact hm
  exact (congrArg (spherePrj m r p) hmv).trans (map_add (spherePrj m r p) _ _)

lemma sphereCov_leibniz (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (f : RoundSphere m r → ℝ) (Y : (p : RoundSphere m r) → TangentSpace (𝓡 m) p)
    (p : RoundSphere m r) (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) f p)
    (hY : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Y q : TangentBundle (𝓡 m) (RoundSphere m r))) p) :
    sphereCovOp m r (f • Y) p =
      f p • sphereCovOp m r Y p + (mvfderiv (𝓡 m) f p).smulRight (Y p) := by
  let x₀ : ℝ × EuclideanSpace ℝ (Fin (m + 1)) := (f p, sphereEmb m r p (Y p))
  have hsm := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x₀)).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀))).hasMFDerivAt.comp p
    (hf.hasMFDerivAt.prodMk (mdifferentiableAt_sphereEmb_apply m r hY).hasMFDerivAt)).mfderiv
  ext v
  let dY : EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p v
  have hmv : (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q ((f • Y) q)) p v :
      EuclideanSpace ℝ (Fin (m + 1))) =
      f p • dY + id (α := ℝ) (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f p v) • sphereEmb m r p (Y p) := by
    rw [show (fun q => sphereEmb m r q ((f • Y) q)) = fun q => f q • sphereEmb m r q (Y q) from
      funext fun q => (sphereEmb m r q).map_smul (f q) (Y q)]; exact congrArg (· v) hsm
  exact (congrArg (spherePrj m r p) hmv).trans
    (by rw [map_add, map_smul, map_smul, spherePrj_emb]; rfl)

/-- Ambient tangential-projection Levi-Civita connection on `RoundSphere m r`. -/
noncomputable def roundSphereCov (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) where
  toFun := sphereCovOp m r
  isCovariantDerivativeOnUniv :=
    { add hY hZ _ := sphereCov_add m r _ _ _ hY hZ
      leibniz hY hf _ := sphereCov_leibniz m r _ _ _ hf hY }

private lemma triv_tangent_snd {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {p q : M} (_hq : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (v : TangentSpace (𝓡 n) q) :
    (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p ⟨q, v⟩).2 =
      tangentCoordChange (𝓡 n) q p q v := by simp [TangentBundle.trivializationAt_apply]

private lemma chart_symm_triv_and_mlieBracket {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (p : M) :
    let e := chartAt (EuclideanSpace ℝ (Fin n)) p
    let tr := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p
    (∀ q ∈ e.source, ∀ v : TangentSpace (𝓡 n) q,
      mfderiv (𝓡 n) (𝓡 n) e.symm (e q) (tr ⟨q, v⟩).2 = v) ∧
    (∀ q ∈ e.source, ∀ w : EuclideanSpace ℝ (Fin n),
      (tr ⟨q, mfderiv (𝓡 n) (𝓡 n) e.symm (e q) w⟩).2 = w) ∧
    (∀ X Y : (q : M) → TangentSpace (𝓡 n) q,
      VectorField.mlieBracket (𝓡 n) X Y p =
        fderiv ℝ (fun u => (tr ⟨e.symm u, Y (e.symm u)⟩).2) (e p) (X p) -
        fderiv ℝ (fun u => (tr ⟨e.symm u, X (e.symm u)⟩).2) (e p) (Y p)) := by
  intro e tr
  have htr q (hq : q ∈ e.source) (v : TangentSpace (𝓡 n) q) :
      (tr ⟨q, v⟩).2 = mfderiv (𝓡 n) (𝓡 n) e q v := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hq]; exact triv_tangent_snd hq v
  have he_md {q} (hq : q ∈ e.source) :=
    ((contMDiffOn_chart (I := 𝓡 n) (n := ∞) _ hq).contMDiffAt
      (e.open_source.mem_nhds hq)).mdifferentiableAt inf_ne
  have hs_md {u} (hu : u ∈ e.target) :=
    ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) _ hu).contMDiffAt
      (e.open_target.mem_nhds hu)).mdifferentiableAt inf_ne
  have hsc q (hq : q ∈ e.source) :
      (mfderiv (𝓡 n) (𝓡 n) e.symm (e q)).comp (mfderiv (𝓡 n) (𝓡 n) e q) = .id ℝ _ := by
    rw [← mfderiv_comp q (hs_md (e.map_source hq)) (he_md hq),
      (show e.symm ∘ e =ᶠ[𝓝 q] id from eventuallyEq_of_mem (e.open_source.mem_nhds hq)
        fun _ => e.left_inv).mfderiv_eq, mfderiv_id]
  have hcs {u} (hu : u ∈ e.target) :
      (mfderiv (𝓡 n) (𝓡 n) e (e.symm u)).comp (mfderiv (𝓡 n) (𝓡 n) e.symm u) = .id ℝ _ := by
    rw [← mfderiv_comp _ (he_md (e.map_target hu)) (hs_md hu),
      (show e ∘ e.symm =ᶠ[𝓝 u] id from eventuallyEq_of_mem (e.open_target.mem_nhds hu)
        fun _ => e.right_inv).mfderiv_eq, mfderiv_id]
  refine ⟨fun q hq v => htr q hq v ▸ congrArg (· v) (hsc q hq), fun q hq w =>
    (htr q hq _).trans ((congrArg (fun z => mfderiv (𝓡 n) (𝓡 n) e z _) (e.left_inv hq).symm).trans
      (congrArg (· w) (hcs (e.map_source hq)))), fun X Y => ?_⟩
  have hp := mem_chart_source (EuclideanSpace ℝ (Fin n)) p
  have hpb (V : (q : M) → TangentSpace (𝓡 n) q) :
      VectorField.mpullbackWithin (𝓡 n) (𝓡 n) e.symm V (range (𝓡 n)) =ᶠ[𝓝 (e p)]
        fun u => (tr ⟨e.symm u, V (e.symm u)⟩).2 := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with u hu
    have hs := hsc _ (e.map_target hu); rw [e.right_inv hu] at hs
    simp only [VectorField.mpullbackWithin_apply, modelWithCornersSelf_coe, range_id,
      mfderivWithin_univ, ContinuousLinearMap.inverse_eq hs (hcs hu)]
    exact (htr _ (e.map_target hu) _).symm
  have hid : (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) p).inverse = .id ℝ (TangentSpace (𝓡 n) p) :=
    by rw [mfderiv_extChartAt_self]; exact ContinuousLinearMap.inverse_id
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply, hid]
  refine (ContinuousLinearMap.id_apply _).trans ?_
  rw [show (extChartAt (𝓡 n) p).symm ⁻¹' univ ∩ range (𝓡 n) = univ by simp]
  let W (V : (q : M) → TangentSpace (𝓡 n) q) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin
    n) :=
    VectorField.mpullbackWithin (𝓡 n) (𝓡 n) e.symm V (range (𝓡 n))
  change VectorField.lieBracketWithin ℝ (W X) (W Y) univ (e p) = _
  rw [VectorField.lieBracketWithin_univ, Filter.EventuallyEq.lieBracket_vectorField_eq
    (show W X =ᶠ[𝓝 (e p)] _ from hpb X) (show W Y =ᶠ[𝓝 (e p)] _ from hpb Y),
    VectorField.lieBracket]
  have htp (V : (q : M) → TangentSpace (𝓡 n) q) :
      (tr ⟨e.symm (e p), V (e.symm (e p))⟩).2 = V p := by
    rw [congrArg (fun z => (tr ⟨z, V z⟩).2) (e.left_inv hp), htr p hp]
    exact congrArg (· (V p)) (mfderiv_extChartAt_self (I := 𝓡 n) (x := p))
  exact congrArg₂ (· - ·)
    (congrArg (fderiv ℝ (fun u => (tr ⟨e.symm u, Y (e.symm u)⟩).2) (e p)) (htp X))
    (congrArg (fderiv ℝ (fun u => (tr ⟨e.symm u, X (e.symm u)⟩).2) (e p)) (htp Y))

private lemma mfderiv_ambient_smooth_and_comm {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : M → EuclideanSpace ℝ (Fin N)} (hF : ContMDiff (𝓡 n) (𝓡 N) ∞ F)
    {X : (p : M) → TangentSpace (𝓡 n) p} (hX : IsSmoothVectorField n X) :
    ContMDiff (𝓡 n) (𝓡 N) ∞ (fun p => mfderiv (𝓡 n) (𝓡 N) F p (X p)) ∧
      ∀ {Y : (p : M) → TangentSpace (𝓡 n) p}, IsSmoothVectorField n Y → ∀ p : M,
        id (α := EuclideanSpace ℝ (Fin N))
          (mfderiv (𝓡 n) (𝓡 N) (fun q => mfderiv (𝓡 n) (𝓡 N) F q (Y q)) p (X p)) -
        id (α := EuclideanSpace ℝ (Fin N))
          (mfderiv (𝓡 n) (𝓡 N) (fun q => mfderiv (𝓡 n) (𝓡 N) F q (X q)) p (Y p)) =
        mfderiv (𝓡 n) (𝓡 N) F p (VectorField.mlieBracket (𝓡 n) X Y p) := by
  let E := EuclideanSpace ℝ (Fin n); let EN := EuclideanSpace ℝ (Fin N)
  have hcs (p : M) {u} (hu : u ∈ (chartAt E p).target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt E p).symm u :=
    (contMDiffOn_chart_symm (x := p) u hu).contMDiffAt ((chartAt E p).open_target.mem_nhds hu)
  have hloc {H : M → EN} (hH : ContMDiff (𝓡 n) (𝓡 N) ∞ H) (p : M)
      (V : (q : M) → TangentSpace (𝓡 n) q) {q} (hq : q ∈ (chartAt E p).source) :
      (mfderiv (𝓡 n) (𝓡 N) H q (V q) : EN) = fderiv ℝ (H ∘ (chartAt E p).symm) (chartAt E p q)
        (trivializationAt E (TangentSpace (𝓡 n)) p ⟨q, V q⟩).2 := by
    let e := chartAt E p; let tr := trivializationAt E (TangentSpace (𝓡 n)) p
    let q' := e.symm (e q); have hq' : q' = q := e.left_inv hq
    have hc := congrArg (· (tr ⟨q', V q'⟩).2) (mfderiv_comp (e q)
      ((hH q').mdifferentiableAt inf_ne) ((hcs p (e.map_source hq)).mdifferentiableAt inf_ne))
    have ht := (chart_symm_triv_and_mlieBracket p).1 q' (hq'.symm ▸ hq) (V q')
    rw [e.right_inv (e.map_source hq)] at ht
    refine (congrArg (fun z => (mfderiv (𝓡 n) (𝓡 N) H z (V z) : EN)) hq').symm.trans ?_
    rw [← mfderiv_eq_fderiv, congrArg (fun z => (tr ⟨z, V z⟩).2) hq'.symm]
    exact (hc.trans (congrArg (mfderiv (𝓡 n) (𝓡 N) H q') ht)).symm
  have hsm {V} (hV : IsSmoothVectorField n V) :
      ContMDiff (𝓡 n) (𝓡 N) ∞ (fun q => mfderiv (𝓡 n) (𝓡 N) F q (V q)) := fun p => by
    have hp := mem_chart_source E p
    have hG : ContDiffAt ℝ ∞ (F ∘ (chartAt E p).symm) _ :=
      contMDiffAt_iff_contDiffAt.mp ((hF _).comp _ (hcs p ((chartAt E p).map_source hp)))
    exact (((hG.fderiv_right le_rfl).contMDiffAt.comp p ((contMDiffOn_chart p hp).contMDiffAt
      ((chartAt E p).open_source.mem_nhds hp))).clm_apply
      ((contMDiffAt_section p).mp (hV p))).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((chartAt E p).open_source.mem_nhds hp) fun _ => hloc hF p V)
  refine ⟨hsm hX, fun {Y} hY p => ?_⟩
  let e := chartAt E p; let tr := trivializationAt E (TangentSpace (𝓡 n)) p
  have hp := mem_chart_source E p; have hpt := e.map_source hp
  have htrp (v : TangentSpace (𝓡 n) p) : (tr ⟨p, v⟩).2 = v :=
    (triv_tangent_snd hp v).trans (tangentCoordChange_self (mem_extChartAt_source p))
  have hG : ContDiffAt ℝ ∞ (F ∘ e.symm) (e p) :=
    contMDiffAt_iff_contDiffAt.mp ((hF _).comp (e p) (hcs p hpt))
  have hdir (U V : (q : M) → TangentSpace (𝓡 n) q) (hV : IsSmoothVectorField n V) : id (α := EN)
      (mfderiv (𝓡 n) (𝓡 N) (fun q => mfderiv (𝓡 n) (𝓡 N) F q (V q)) p (U p)) =
      fderiv ℝ (fderiv ℝ (F ∘ e.symm)) (e p) (U p) (V p) + fderiv ℝ (F ∘ e.symm) (e p)
        (fderiv ℝ (fun u => (tr ⟨e.symm u, V (e.symm u)⟩).2) (e p) (U p)) := by
    have hvs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun q => (tr ⟨q, V q⟩).2) (e.symm (e p)) := by
      rw [e.left_inv hp]; exact (contMDiffAt_section p).mp (hV p)
    have hv : ContDiffAt ℝ ∞ (fun u => (tr ⟨e.symm u, V (e.symm u)⟩).2) (e p) :=
      contMDiffAt_iff_contDiffAt.mp (hvs.comp (e p) (hcs p hpt))
    have heq : ((fun q => mfderiv (𝓡 n) (𝓡 N) F q (V q)) ∘ e.symm) =ᶠ[𝓝 (e p)]
        fun u => fderiv ℝ (F ∘ e.symm) u (tr ⟨e.symm u, V (e.symm u)⟩).2 :=
      eventuallyEq_of_mem (e.open_target.mem_nhds hpt) fun u hu =>
        (hloc hF p V (e.map_target hu)).trans (by rw [e.right_inv hu])
    change (mfderiv (𝓡 n) (𝓡 N) _ p (U p) : EuclideanSpace ℝ (Fin N)) = _
    rw [hloc (hsm hV) p U hp, htrp, heq.fderiv_eq,
      (((hG.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt
        one_ne_zero).hasFDerivAt.clm_apply
        (hv.differentiableAt (by simp)).hasFDerivAt).fderiv,
      (congrArg (fun q => (tr ⟨q, V q⟩).2) (e.left_inv hp)).trans (htrp (V p))]
    exact add_comm (fderiv ℝ (F ∘ e.symm) (e p) _) _
  rw [hdir X Y hY, hdir Y X hX, hloc hF p _ hp, htrp, (chart_symm_triv_and_mlieBracket p).2.2 X Y,
    (hG.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq (X p) (Y p), map_sub]
  abel

/-- Isometric ambient Gauss package on a smooth Riemannian `n`-manifold yielding `sec ≥ 0`,
`a · g ≤ Ric ≤ b · g`, and `scal ≥ s₀`. -/
def HasAmbientGauss (n N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (a b s₀ : ℝ) : Prop :=
  ∃ (covD : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (emb : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin N))
    (prj : (p : M) → EuclideanSpace ℝ (Fin N) →L[ℝ] TangentSpace (𝓡 n) p)
    (II : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ]
      EuclideanSpace ℝ (Fin N)),
    (∀ p u v, @inner ℝ _ _ (emb p u) (emb p v) = @inner ℝ (TangentSpace (𝓡 n) p) _ u v) ∧
    (∀ p w u, @inner ℝ (TangentSpace (𝓡 n) p) _ (prj p w) u = @inner ℝ _ _ w (emb p u)) ∧
    (∀ Y : (p : M) → TangentSpace (𝓡 n) p, IsSmoothVectorField n Y →
      ContMDiff (𝓡 n) (𝓡 N) ∞ (fun p => emb p (Y p))) ∧
    (∀ F : M → EuclideanSpace ℝ (Fin N), ContMDiff (𝓡 n) (𝓡 N) ∞ F →
      IsSmoothVectorField n (fun p => prj p (F p))) ∧
    (∀ p u v, II p u v = II p v u) ∧ (∀ p u v, prj p (II p u v) = 0) ∧
    (∀ Y : (p : M) → TangentSpace (𝓡 n) p, IsSmoothVectorField n Y →
      ∀ p v, mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p v = emb p (covD Y p v) + II p v (Y p)) ∧
    (∀ X Y : (p : M) → TangentSpace (𝓡 n) p,
      IsSmoothVectorField n X → IsSmoothVectorField n Y →
      ∀ p, emb p (VectorField.mlieBracket (𝓡 n) X Y p) =
        (id (α := EuclideanSpace ℝ (Fin N)) (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p (X p)) -
          id (α := EuclideanSpace ℝ (Fin N))
            (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (X q)) p (Y p)))) ∧
    (∀ p u v, 0 ≤ @inner ℝ _ _ (II p v v) (II p u u) - @inner ℝ _ _ (II p u v) (II p v u)) ∧
    (∀ (p : M) (f : Fin n → TangentSpace (𝓡 n) p),
      (∀ i j, @inner ℝ (TangentSpace (𝓡 n) p) _ (f i) (f j) = if i = j then 1 else 0) →
      ∀ u,
        a * @inner ℝ (TangentSpace (𝓡 n) p) _ u u ≤
          ∑ i : Fin n, (@inner ℝ _ _ (II p u u) (II p (f i) (f i)) -
            @inner ℝ _ _ (II p (f i) u) (II p u (f i))) ∧
        ∑ i : Fin n, (@inner ℝ _ _ (II p u u) (II p (f i) (f i)) -
            @inner ℝ _ _ (II p (f i) u) (II p u (f i))) ≤
          b * @inner ℝ (TangentSpace (𝓡 n) p) _ u u) ∧
    (∀ (p : M) (f : Fin n → TangentSpace (𝓡 n) p),
      (∀ i j, @inner ℝ (TangentSpace (𝓡 n) p) _ (f i) (f j) = if i = j then 1 else 0) →
      s₀ ≤ ∑ j : Fin n, ∑ i : Fin n,
        (@inner ℝ _ _ (II p (f j) (f j)) (II p (f i) (f i)) -
          @inner ℝ _ _ (II p (f i) (f j)) (II p (f j) (f i))))

private lemma mfderiv_inner_euc {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {A B : M → EuclideanSpace ℝ (Fin N)} {p : M}
    (hA : MDifferentiableAt (𝓡 n) (𝓡 N) A p) (hB : MDifferentiableAt (𝓡 n) (𝓡 N) B p)
    (v : TangentSpace (𝓡 n) p) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => inner ℝ (A q) (B q)) p v : ℝ) =
      @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (mfderiv (𝓡 n) (𝓡 N) A p v) (B p) +
      @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (A p) (mfderiv (𝓡 n) (𝓡 N) B p v) := by
  let x₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) := (A p, B p)
  exact (congrArg (· v) (((hasFDerivAt_fst (𝕜 := ℝ) (p := x₀)).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀))).hasMFDerivAt.comp p
    (hA.hasMFDerivAt.prodMk hB.hasMFDerivAt)).mfderiv).trans (add_comm _ _)

private lemma ambientGauss_lc_and_gauss {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {covD : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)}
    {emb : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {prj : (p : M) → EuclideanSpace ℝ (Fin N) →L[ℝ] TangentSpace (𝓡 n) p}
    {II : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hiso : ∀ p u v, inner ℝ (emb p u) (emb p v) = inner ℝ u v)
    (hadj : ∀ p w u, inner ℝ (prj p w) u = inner ℝ w (emb p u))
    (hemb : ∀ Y, IsSmoothVectorField n Y → ContMDiff (𝓡 n) (𝓡 N) ∞ (fun p => emb p (Y p)))
    (hprj : ∀ F : M → EuclideanSpace ℝ (Fin N), ContMDiff (𝓡 n) (𝓡 N) ∞ F →
      IsSmoothVectorField n (fun p => prj p (F p)))
    (hsym : ∀ p u v, II p u v = II p v u) (hnrm : ∀ p u v, prj p (II p u v) = 0)
    (hgs : ∀ Y, IsSmoothVectorField n Y → ∀ p v,
      (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p v : EuclideanSpace ℝ (Fin N)) =
        emb p (covD Y p v) + II p v (Y p))
    (hlie : ∀ X Y, IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ p,
      emb p (VectorField.mlieBracket (𝓡 n) X Y p) =
        id (α := EuclideanSpace ℝ (Fin N)) (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p (X p)) -
          id (α := EuclideanSpace ℝ (Fin N))
            (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (X q)) p (Y p))) :
    IsLeviCivitaConnection n covD ∧ ∀ X Y Z W,
      IsSmoothVectorField n X → IsSmoothVectorField n Y →
      IsSmoothVectorField n Z → IsSmoothVectorField n W → ∀ p : M,
        inner ℝ (riemannCurvature n covD X Y Z p) (W p) =
          inner ℝ (II p (Y p) (Z p)) (II p (X p) (W p)) -
          inner ℝ (II p (X p) (Z p)) (II p (Y p) (W p)) := by
  let EN := EuclideanSpace ℝ (Fin N)
  have hleft (p u) : prj p (emb p u) = u := ext_inner_right ℝ fun _ => by rw [hadj, hiso]
  have horth (p u v w) : inner ℝ (II p u v) (emb p w) = 0 := by rw [← hadj, hnrm, inner_zero_left]
  have horth' (p w u v) : inner ℝ (emb p w) (II p u v) = 0 := by rw [real_inner_comm, horth]
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    .of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  have hD (p u v w) : covD.derivMetricTensor p u v w = 0 := by
    obtain ⟨X, _, rfl⟩ := (exists_smoothFrame_and_extension n p).1 w
    obtain ⟨Y, hY, rfl⟩ := (exists_smoothFrame_and_extension n p).1 u
    obtain ⟨Z, hZ, rfl⟩ := (exists_smoothFrame_and_extension n p).1 v
    rw [covD.derivMetricTensor_apply p ((hY p).mdifferentiableAt inf_ne)
      ((hZ p).mdifferentiableAt inf_ne)]
    have hm := mfderiv_inner_euc ((hemb Y hY p).mdifferentiableAt inf_ne)
      ((hemb Z hZ p).mdifferentiableAt inf_ne) (X p)
    rw [show (fun q => inner ℝ (emb q (Y q)) (emb q (Z q))) =
        fun q => inner ℝ (Y q) (Z q) from funext fun q => hiso q _ _,
      hgs Y hY p (X p), hgs Z hZ p (X p)] at hm
    simp only [inner_add_left, inner_add_right, hiso, horth, horth'] at hm
    let d0 : ℝ := mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => inner ℝ (Y q) (Z q)) p (X p)
    have hm' : d0 = inner ℝ (covD Y p (X p)) (Z p) + 0 + (inner ℝ (Y p) (covD Z p (X p)) + 0) := hm
    exact show d0 - inner ℝ (covD Y p (X p)) (Z p) - inner ℝ (Y p) (covD Z p (X p)) = 0 by
      rw [hm']; ring
  refine ⟨⟨covD.isMetricCompatible_iff.mpr fun {p X σ τ} _ hσ hτ => by
    have h0 := (covD.derivMetricTensor_apply (X := X) p hσ hτ).symm.trans (hD p (σ p) (τ p) (X p))
    exact eq_of_sub_eq_zero (by simpa [sub_add_eq_sub_sub] using h0), ?_⟩,
    fun X Y Z W hX hY hZ hW p => ?_⟩
  · ext p u v
    obtain ⟨X, hX, rfl⟩ := (exists_smoothFrame_and_extension n p).1 u
    obtain ⟨Y, hY, rfl⟩ := (exists_smoothFrame_and_extension n p).1 v
    rw [covD.torsion_apply ((hX p).mdifferentiableAt inf_ne)
      ((hY p).mdifferentiableAt inf_ne)]
    change _ = (0 : TangentSpace (𝓡 n) p)
    suffices h : emb p (covD Y p (X p) - covD X p (Y p) - VectorField.mlieBracket (𝓡 n) X Y p) = 0
      by simpa only [hleft, map_zero] using congrArg (prj p) h
    rw [map_sub, map_sub, hlie X Y hX hY p, hgs Y hY p (X p), hgs X hX p (Y p), hsym p (X p) (Y p)]
    dsimp only [id]; abel
  · have hcin {Y} (hY : IsSmoothVectorField n Y) (v) : inner ℝ (covD Y p v) (W p) =
        @inner ℝ EN _ (mfderiv (𝓡 n) (𝓡 N) (fun s => emb s (Y s)) p v) (emb p (W p)) := by
      rw [hgs Y hY p v, inner_add_left, hiso, horth, add_zero]
    have h2 {U V : (q : M) → TangentSpace (𝓡 n) q} (hV : IsSmoothVectorField n V) :
        inner ℝ (covD (fun q => covD Z q (V q)) p (U p)) (W p) =
          @inner ℝ EN _ (mfderiv (𝓡 n) (𝓡 N) (fun q => mfderiv (𝓡 n) (𝓡 N) (fun s => emb s (Z s))
            q (V q)) p (U p)) (emb p (W p)) + inner ℝ (II p (V p) (Z p)) (II p (U p) (W p)) := by
      let DZ (q : M) : EN := mfderiv (𝓡 n) (𝓡 N) (fun s => emb s (Z s)) q (V q)
      let IZ (q : M) : EN := II q (V q) (Z q)
      have hDZ := (mfderiv_ambient_smooth_and_comm (hemb Z hZ) hV).1
      have hcZ : IsSmoothVectorField n (fun q => covD Z q (V q)) := by
        simpa only [show ∀ q, prj q (DZ q) = covD Z q (V q) from fun q => by
          change prj q (mfderiv (𝓡 n) (𝓡 N) _ q (V q)) = _
          rw [hgs Z hZ q (V q), map_add, hleft, hnrm, add_zero]] using hprj DZ hDZ
      have hIZ : ContMDiff (𝓡 n) (𝓡 N) ∞ IZ := (hDZ.sub (hemb _ hcZ)).congr fun q => by
        dsimp only [DZ, IZ]; rw [hgs Z hZ q (V q)]; abel
      have hd := mfderiv_inner_euc ((hIZ p).mdifferentiableAt inf_ne)
        ((hemb W hW p).mdifferentiableAt inf_ne) (U p)
      have hd0 : (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => inner ℝ (IZ q) (emb q (W q))) p (U p) : ℝ) = 0 :=
        by rw [show (fun q => inner ℝ (IZ q) (emb q (W q))) = fun _ => (0 : ℝ) from
            funext fun q => horth q _ _ _, mfderiv_const]; rfl
      rw [hd0, hgs W hW p (U p), @inner_add_right ℝ (EuclideanSpace ℝ (Fin N))] at hd
      have h0 := horth p (V p) (Z p) (covD W p (U p))
      rw [hcin hcZ (U p), show (fun s => emb s (covD Z s (V s))) = DZ - IZ from
        funext fun q => eq_sub_of_add_eq (hgs Z hZ q (V q)).symm]
      have hms : (mfderiv (𝓡 n) (𝓡 N) (DZ - IZ) p (U p) : EuclideanSpace ℝ (Fin N)) =
          id (α := EuclideanSpace ℝ (Fin N)) (mfderiv (𝓡 n) (𝓡 N) DZ p (U p)) -
          id (α := EuclideanSpace ℝ (Fin N)) (mfderiv (𝓡 n) (𝓡 N) IZ p (U p)) :=
        congrArg (· (U p)) (mfderiv_sub (f := DZ) (g := IZ)
          ((hDZ p).mdifferentiableAt inf_ne) ((hIZ p).mdifferentiableAt inf_ne))
      have hmi := congrArg (fun v : EuclideanSpace ℝ (Fin N) => inner ℝ v (emb p (W p))) hms
      rw [inner_sub_left] at hmi
      let a₁ : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (mfderiv (𝓡 n) (𝓡 N) DZ p (U p))
        (emb p (W p))
      let a₂ : ℝ := @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (mfderiv (𝓡 n) (𝓡 N) IZ p (U p))
        (emb p (W p))
      let a₃ : ℝ := inner ℝ (IZ p) (II p (U p) (W p))
      have hd' : (0 : ℝ) = a₂ + a₃ := by
        refine hd.trans ?_; change a₂ + (inner ℝ _ _ + a₃) = a₂ + a₃; rw [h0, zero_add]
      exact hmi.trans ((sub_eq_add_neg a₁ a₂).trans
        (congrArg (a₁ + ·) (neg_eq_of_add_eq_zero_right hd'.symm)))
    have hcomm := congrArg (fun v : EuclideanSpace ℝ (Fin N) => inner ℝ v (emb p (W p)))
      ((mfderiv_ambient_smooth_and_comm (hemb Z hZ) hX).2 hY p)
    rw [inner_sub_left] at hcomm; dsimp only [id] at hcomm
    simp only [riemannCurvature, inner_sub_left, h2 hY, h2 hX, hcin hZ]; linarith

/-- Universal Gauss theorem deriving `HasCurvatureRegime` from `HasAmbientGauss`. -/
theorem hasCurvatureRegime_of_ambientGauss {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {a b s₀ : ℝ} (h : HasAmbientGauss n N M a b s₀) :
    HasCurvatureRegime n M a b s₀ := by
  obtain ⟨covD, _, _, _, hiso, hadj, hemb, hprj, hsym, hnrm, hgs, hlie, hsec, hric, hscal⟩ := h
  obtain ⟨hlc, hR⟩ := ambientGauss_lc_and_gauss hiso hadj hemb hprj hsym hnrm hgs hlie
  refine ⟨covD, hlc, fun X Y hX hY p => hR X Y Y X hX hY hY hX p ▸ hsec p (X p) (Y p),
    fun p E hE => ⟨fun X hX => ?_, ?_⟩⟩
  · simpa only [ricciQuadratic, ← real_inner_self_eq_norm_sq,
      hR _ X X _ (hE.1 _) hX hX (hE.1 _) p] using hric p (E · p) hE.2 (X p)
  · simpa only [scalarCurvatureAt, ricciQuadratic,
      hR _ _ _ _ (hE.1 _) (hE.1 _) (hE.1 _) (hE.1 _) p] using hscal p (E · p) hE.2

private lemma tangent_parseval (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (x : M) (e : Fin n → TangentSpace (𝓡 n) x)
    (he : ∀ i j : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace (𝓡 n) x) :
    ∑ i : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ v (e i) *
      @inner ℝ (TangentSpace (𝓡 n) x) _ (e i) w = @inner ℝ (TangentSpace (𝓡 n) x) _ v w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
    simp [hv]
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    let b := (basisOfOrthonormalOfCardEqFinrank (orthonormal_iff_ite.mpr he)
      (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_iff_ite.mpr he)
    simpa [b] using b.sum_inner_mul_inner v w

private lemma roundSphere_ambientGauss_and_riemann (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] :
    HasAmbientGauss m (m + 1) (RoundSphere m r)
      (((m : ℝ) - 1) / r ^ 2) (((m : ℝ) - 1) / r ^ 2) ((m : ℝ) * ((m : ℝ) - 1) / r ^ 2) ∧
    IsLeviCivitaConnection m (roundSphereCov m r) ∧
    ∀ (X Y Z : (p : RoundSphere m r) → TangentSpace (𝓡 m) p),
      IsSmoothVectorField m X → IsSmoothVectorField m Y → IsSmoothVectorField m Z →
      ∀ p : RoundSphere m r, riemannCurvature m (roundSphereCov m r) X Y Z p =
        (1 / r ^ 2) • (@inner ℝ (TangentSpace (𝓡 m) p) _ (Y p) (Z p) • X p -
          @inner ℝ (TangentSpace (𝓡 m) p) _ (X p) (Z p) • Y p) := by
  have hr0 : 0 < r := hr.out
  let II (p : RoundSphere m r) : TangentSpace (𝓡 m) p →L[ℝ] TangentSpace (𝓡 m) p →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    ((ContinuousLinearMap.smulRightL ℝ (TangentSpace (𝓡 m) p)
      (EuclideanSpace ℝ (Fin (m + 1)))).flip (-(r ^ 2)⁻¹ • p.val)).comp (sphereInnerCLM m r p)
  have hII (p u v) : II p u v = -((inner ℝ u v / r ^ 2) • p.val) := by
    change inner ℝ u v • (-(r ^ 2)⁻¹ • p.val) = _
    rw [smul_smul, mul_neg, ← neg_smul, div_eq_mul_inv]
  have hII_in (p u v w z) : inner ℝ (II p u v) (II p w z) =
      inner ℝ u v * inner ℝ w z / r ^ 2 := by
    simp only [hII, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      conj_trivial, sphere_inner_self]; field_simp
  have hprj_cd : ContDiff ℝ ∞ (fun uw : EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin (m + 1)) => stereoProjD m r uw.1 uw.2) := by
    have h1 (j : Fin m) := ((EuclideanSpace.proj j : _ →L[ℝ] ℝ).contDiff (n := ∞)).comp
      (contDiff_fst (F := EuclideanSpace ℝ (Fin (m + 1))))
    have h2 (k : Fin (m + 1)) := ((EuclideanSpace.proj k : _ →L[ℝ] ℝ).contDiff (n := ∞)).comp
      (contDiff_snd (E := EuclideanSpace ℝ (Fin m)))
    exact (contDiff_piLp 2).mpr fun i => ((((h2 0).mul (h1 i)).add
      (((((contDiff_euc_norm_sq m).comp contDiff_fst).add contDiff_const).div_const 2).mul
        (h2 i.succ))).sub ((ContDiff.sum fun j _ => (h2 j.succ).mul (h1 j)).mul (h1 i))).div_const r
  have hpr0 (u) : stereoProjD m r u (stereoInvVec m r u) = 0 := by
    simpa [real_inner_self_eq_norm_sq, stereoInvVec_norm m hr0, hr0.ne',
      stereoProjD_comp_invD m hr0] using
      congrArg (stereoProjD m r u) (stereoInvD_comp_projD m hr0 u (stereoInvVec m r u))
  have hprj_sm F (hF : ContMDiff (𝓡 m) (𝓡 (m + 1)) ∞ F) :
      IsSmoothVectorField m (fun p => spherePrj m r p (F p)) := fun p => by
    let e := chartAt (EuclideanSpace ℝ (Fin m)) p
    let tr := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p
    have hp := mem_chart_source (EuclideanSpace ℝ (Fin m)) p; rw [contMDiffAt_section p]
    have hG : ContMDiffAt (𝓡 m) (𝓡 (m + 1)) ∞
        (if p.val.ofLp 0 = r then poleFlipCLM m ∘ F else F) p := by
      split_ifs; exacts [(poleFlipCLM m).contDiff.contMDiff.contMDiffAt.comp p (hF p), hF p]
    refine (hprj_cd.contMDiff.contMDiffAt.comp p (((contMDiffOn_chart p hp).contMDiffAt
      (e.open_source.mem_nhds hp)).prodMk_space hG)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    have heq := (sphere_triv_symmL m r hq (tr ⟨q, spherePrj m r q (F q)⟩).2).symm.trans
      (by rw [tr.symmL_apply hq, tr.symm_apply_apply_mk hq, sphereEmb_prj])
    dsimp only [e] at hq ⊢; rw [chartAt_roundSphere_eq p] at hq ⊢
    by_cases hpn : p.val.ofLp 0 = r <;> simp only [hpn, ↓reduceIte] at heq hq ⊢
    · have hqv : poleFlipCLM m q.val = stereoInvVec m r (stereoS m r q) :=
        (congrArg (fun z : RoundSphere m r => poleFlipCLM m z.val)
          ((stereoS m r).left_inv hq)).symm.trans (poleFlipCLM_invol m _)
      simpa [poleFlipCLM_invol, stereoProjD_comp_invD m hr0, map_sub, map_smul, hqv, hpr0]
        using congrArg (fun z => stereoProjD m r (stereoS m r q) (poleFlipCLM m z)) heq
    · simpa [stereoProjD_comp_invD m hr0, map_sub, map_smul, hpr0,
        show q.val = stereoInvVec m r (stereoN m r q) from
          (congrArg RoundSphere.val ((stereoN m r).left_inv hq)).symm]
        using congrArg (stereoProjD m r (stereoN m r q)) heq
  have hadj (p w u) : inner ℝ (spherePrj m r p w) u = inner ℝ w (sphereEmb m r p u) := by
    simp [sphere_inner_eq, sphereEmb_prj, inner_sub_left, inner_smul_left,
      real_inner_comm (sphereEmb m r p u) p.val, sphereEmb_orth]
  have hsym (p u v) : II p u v = II p v u := by simp [hII, real_inner_comm u v]
  have hnrm (p u v) : spherePrj m r p (II p u v) = 0 := ext_inner_right ℝ fun w => by
    simp [hadj, hII, inner_smul_left, real_inner_comm (sphereEmb m r p w) p.val, sphereEmb_orth]
  have hgs Y (hY : IsSmoothVectorField m Y) p v :
      (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p v :
        EuclideanSpace ℝ (Fin (m + 1))) =
        sphereEmb m r p (roundSphereCov m r Y p v) + II p v (Y p) := by
    have hd := mfderiv_inner_euc ((contMDiff_sphereEmb_apply m r hY p).mdifferentiableAt inf_ne)
      ((contMDiff_roundSphere_val m r p).mdifferentiableAt inf_ne) v
    have hd0 : (mfderiv (𝓡 m) 𝓘(ℝ, ℝ)
        (fun q : RoundSphere m r => inner ℝ (sphereEmb m r q (Y q)) q.val) p v : ℝ) = 0 := by
      rw [show (fun q : RoundSphere m r => inner ℝ (sphereEmb m r q (Y q)) q.val) = fun _ => (0 : ℝ)
        from funext fun q => sphereEmb_orth m r q (Y q), mfderiv_const]; rfl
    let dw : EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p v
    rw [hd0] at hd
    change (0 : ℝ) = inner ℝ dw p.val + inner ℝ (sphereEmb m r p (Y p)) (sphereEmb m r p v) at hd
    have hpr : inner ℝ dw p.val = -inner ℝ v (Y p) := by
      have h1 := real_inner_comm (sphereEmb m r p v) (sphereEmb m r p (Y p))
      rw [sphere_inner_eq]; linarith
    change dw = sphereEmb m r p (spherePrj m r p dw) + II p v (Y p)
    rw [sphereEmb_prj, hpr, hII]; module
  have hlie X Y hX hY p :=
    ((mfderiv_ambient_smooth_and_comm (contMDiff_roundSphere_val m r) (X := X) hX).2 (Y := Y)
      hY p).symm
  obtain ⟨hlc, hcurv⟩ := ambientGauss_lc_and_gauss (fun _ _ _ => rfl) hadj
    (fun _ => contMDiff_sphereEmb_apply m r) hprj_sm hsym hnrm hgs hlie
  refine ⟨⟨roundSphereCov m r, sphereEmb m r, spherePrj m r, II, fun _ _ _ => rfl, hadj,
      fun _ => contMDiff_sphereEmb_apply m r, hprj_sm, hsym, hnrm, hgs, hlie,
      fun p u v => ?_, fun p f hf u => ?_, fun p f hf => ?_⟩, hlc,
    fun X Y Z hX hY hZ p => ext_inner_right ℝ fun w => ?_⟩
  · rw [hII_in, hII_in, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v u, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr (by
      simpa [mul_pow, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v u) 2))
      (sq_nonneg r)
  · have h : ∑ i, (inner ℝ (II p u u) (II p (f i) (f i)) -
        inner ℝ (II p (f i) u) (II p u (f i))) = ((m : ℝ) - 1) / r ^ 2 * inner ℝ u u := by
      simp_rw [hII_in, show ∀ i, inner ℝ (f i) (f i) = 1 from fun i => (hf i i).trans (if_pos rfl),
        mul_one, mul_comm (inner ℝ (f _) u), ← sub_div, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        tangent_parseval m p f hf u u]; ring
    exact h ▸ ⟨le_rfl, le_rfl⟩
  · refine le_of_eq (by
      have hd (i) : inner ℝ (f i) (f i) = 1 := (hf i i).trans (if_pos rfl)
      have ho (i j) : inner ℝ (f i) (f j) * inner ℝ (f j) (f i) = if i = j then 1 else 0 := by
        rw [hf i j, hf j i]; by_cases h : i = j <;> simp [h]
      simp_rw [hII_in, hd, one_mul, ho, ← sub_div, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring)
  · obtain ⟨W, hW, rfl⟩ := (exists_smoothFrame_and_extension m p).1 w
    simp only [hcurv X Y Z W hX hY hZ hW p, hII_in, inner_smul_left, inner_sub_left, conj_trivial]
    ring

/-- Exact Einstein Ricci and scalar curvature and curvature regime of `RoundSphere m r`. -/
theorem roundSphere_curvature (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    (∀ (x : RoundSphere m r) (E : Fin m → (y : RoundSphere m r) → TangentSpace (𝓡 m) y),
      IsSmoothOrthonormalFrameAt m x E →
        (∀ V : (y : RoundSphere m r) → TangentSpace (𝓡 m) y, IsSmoothVectorField m V →
          ricciQuadratic m (roundSphereCov m r) E V x = ((m : ℝ) - 1) / r ^ 2 * ‖V x‖ ^ 2) ∧
        scalarCurvatureAt m (roundSphereCov m r) E x = (m : ℝ) * ((m : ℝ) - 1) / r ^ 2) ∧
    HasCurvatureRegime m (RoundSphere m r)
      (((m : ℝ) - 1) / r ^ 2) (((m : ℝ) - 1) / r ^ 2) ((m : ℝ) * ((m : ℝ) - 1) / r ^ 2) := by
  obtain ⟨hamb, _, hR⟩ := roundSphere_ambientGauss_and_riemann m r
  have hric (x) (E) (hE : IsSmoothOrthonormalFrameAt m x E) (V) (hV : IsSmoothVectorField m V) :
      ricciQuadratic m (roundSphereCov m r) E V x = ((m : ℝ) - 1) / r ^ 2 * ‖V x‖ ^ 2 := by
    simp_rw [ricciQuadratic, hR _ V V (hE.1 _) hV hV x, inner_smul_left, inner_sub_left,
      inner_smul_left, conj_trivial,
      show ∀ i, inner ℝ (E i x) (E i x) = 1 from fun i => (hE.2 i i).trans (if_pos rfl), mul_one,
      mul_comm (inner ℝ (E _ x) (V x)), ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      tangent_parseval m x (E · x) hE.2 (V x) (V x), real_inner_self_eq_norm_sq]; ring
  refine ⟨fun x E hE => ⟨hric x E hE, ?_⟩, hasCurvatureRegime_of_ambientGauss hamb⟩
  simp_rw [scalarCurvatureAt, hric x E hE _ (hE.1 _), ← real_inner_self_eq_norm_sq,
    show ∀ i, inner ℝ (E i x) (E i x) = 1 from fun i => (hE.2 i i).trans (if_pos rfl), mul_one,
    Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Conformal Riemannian volume density in stereographic coordinates. -/
noncomputable def stereoDensity (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * r / (‖u‖ ^ 2 + 1)) ^ m)

/-- Canonical Riemannian volume measure on `RoundSphere m r`. -/
noncomputable def roundSphereVolume (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    Measure (RoundSphere m r) :=
  (volume.withDensity (stereoDensity m r)).map (stereoN m r).symm

/-- `roundSphereVolume m r` is the Riemannian volume on `RoundSphere m r` of mass
`r ^ m * unitSphereVolume m`. -/
theorem roundSphere_isRiemannianVolume_and_total (m : ℕ) (r : ℝ)
    [hm : NeZero m] [hr : Fact (0 < r)] :
    IsRiemannianVolume m (RoundSphere m r) (roundSphereVolume m r) ∧
    roundSphereVolume m r univ = ENNReal.ofReal (r ^ m * unitSphereVolume m) ∧
    (roundSphereVolume m r univ).toReal = r ^ m * unitSphereVolume m := by
  have hm1 := Nat.one_le_iff_ne_zero.mpr hm.out; have hr0 := hr.out
  let _ : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hinv_m : Measurable ((stereoN m r).symm : _ → RoundSphere m r) :=
    (stereoN_cont_invFun m r).measurable
  have hgram {e : OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m))}
      (he : e ∈ atlas (EuclideanSpace ℝ (Fin m)) (RoundSphere m r)) (u) :
      ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin m => inner ℝ
        (mfderiv (𝓡 m) (𝓡 m) e.symm u (EuclideanSpace.single i 1))
        (mfderiv (𝓡 m) (𝓡 m) e.symm u (EuclideanSpace.single j 1))).det)) =
      stereoDensity m r u := by
    have hent (i j : Fin m) : inner ℝ (mfderiv (𝓡 m) (𝓡 m) e.symm u (EuclideanSpace.single i 1))
        (mfderiv (𝓡 m) (𝓡 m) e.symm u (EuclideanSpace.single j 1)) =
        stereoScale r u * if i = j then 1 else 0 := by
      rw [sphere_inner_eq, val_comp_chart_symm_fderiv m r he,
        val_comp_chart_symm_fderiv m r he, show (if i = j then (1 : ℝ) else 0) =
          inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1) by
          simp [EuclideanSpace.inner_single_right, eq_comm]]
      rcases he with rfl | rfl
      · change inner ℝ (fderiv ℝ (stereoInvVec m r) u _) (fderiv ℝ (stereoInvVec m r) u _) = _
        rw [(hasFDerivAt_stereoInvVec m r u).fderiv, stereoInvD_inner]
      · change inner ℝ (fderiv ℝ (poleFlipCLM m ∘ stereoInvVec m r) u _)
          (fderiv ℝ (poleFlipCLM m ∘ stereoInvVec m r) u _) = _
        rw [((poleFlipCLM m).hasFDerivAt.comp u (hasFDerivAt_stereoInvVec m r u)).fderiv]
        simp [poleFlipCLM_inner, stereoInvD_inner]
    rw [show (Matrix.of fun i j : Fin m => _) = stereoScale r u • (1 : Matrix (Fin m) (Fin m) ℝ) by
        ext i j; simp [hent, Matrix.one_apply], Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
      mul_one, stereoDensity, stereoScale,
      show (4 * r ^ 2 / (‖u‖ ^ 2 + 1) ^ 2) ^ m = ((2 * r / (‖u‖ ^ 2 + 1)) ^ m) ^ 2 by
        rw [← pow_mul, mul_comm m 2, pow_mul]; congr 1; rw [div_pow, mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hisR : IsRiemannianVolume m (RoundSphere m r) (roundSphereVolume m r) :=
    fun e he s hs hsub => by
      have het : e.target = univ := by rcases he with rfl | rfl <;> rfl
      have hpre : e.symm ⁻¹' s = e '' s := Set.ext fun u =>
        ⟨fun hu => ⟨e.symm u, hu, e.right_inv (het ▸ trivial)⟩,
         fun ⟨q, hq, h⟩ => h ▸ show e.symm (e q) ∈ s by rwa [e.left_inv (hsub hq)]⟩
      have him : MeasurableSet (e '' s) := hpre ▸ by
        rcases he with rfl | rfl
        exacts [hinv_m hs, ((poleFlip_cont m r).measurable.comp hinv_m) hs]
      rw [setLIntegral_congr_fun him fun u _ => hgram he u, roundSphereVolume,
        Measure.map_apply hinv_m hs]
      rcases he with rfl | rfl
      · rw [hpre, withDensity_apply _ him]
      · let A := (stereoN m r).symm ⁻¹' s \ {0}
        have hAm : MeasurableSet A := (hinv_m hs).diff (measurableSet_singleton 0)
        have hnsq {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
            ‖stereoTrans m u‖ ^ 2 = (‖u‖ ^ 2)⁻¹ := by
          have := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
          rw [stereoTrans, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; field_simp
        have hinv {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) :
            stereoTrans m (stereoTrans m u) = u := by
          rw [stereoTrans, hnsq hu, inv_inv, stereoTrans,
            smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))]
        have himg : stereoTrans m '' A = stereoS m r '' s \ {0} := by
          ext v; simp only [A, mem_image, Set.mem_sdiff, mem_singleton_iff]
          refine ⟨fun ⟨u, ⟨hus, hu0⟩, h⟩ => h ▸ ⟨⟨_, hus, stereo_symm_trans_eq m r hu0⟩,
            smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0))) hu0⟩, ?_⟩
          rintro ⟨⟨q, hq, rfl⟩, hv0⟩
          have hqN : q.val.ofLp 0 ≠ r := fun h0 => hv0 <| by
            have hsum : ∑ i : Fin m, q.val.ofLp i.succ ^ 2 = 0 := by
              have := euc_sum_sq q.val; rw [Fin.sum_univ_succ, q.norm_val, h0] at this; linarith
            ext i; have hi : q.val.ofLp i.succ = 0 := sq_eq_zero_iff.mp (le_antisymm
              ((Finset.single_le_sum (fun j _ => sq_nonneg (q.val.ofLp j.succ))
                (Finset.mem_univ i)).trans hsum.le) (sq_nonneg _))
            simp [stereoS, stereoFwd, poleFlip, poleFlipCLM, poleFlipFun, hi]
          have hu0 : stereoN m r q ≠ 0 := (stereoInvPt_zero_ne_neg m r _).mp
            (by rw [show stereoInvPt m r _ = q from (stereoN m r).left_inv hqN]; exact hsub hq)
          exact ⟨stereoN m r q, ⟨show (stereoN m r).symm _ ∈ s by
            rwa [(stereoN m r).left_inv hqN], hu0⟩, (stereo_symm_trans_eq m r hu0).symm.trans
            (congrArg (stereoS m r) ((stereoN m r).left_inv hqN))⟩
        rw [← measure_sdiff_null (withDensity_absolutelyContinuous _ _ (measure_singleton 0)),
          withDensity_apply _ hAm, ← setLIntegral_congr (s := stereoS m r '' s \ {0})
            (t := stereoS m r '' s) (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
              (measure_singleton (0 : EuclideanSpace ℝ (Fin m))))),
          ← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
            (fun _ hu => (stereoTrans_fderiv m hu.2).hasFDerivWithinAt)
            (fun _ h1 _ h2 h => by rw [← hinv h1.2, h, hinv h2.2])]
        refine setLIntegral_congr_fun hAm fun u hu => ?_
        have hnu := norm_ne_zero_iff.mpr hu.2
        let S := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
          ((2 / ‖u‖ ^ 2) • innerSL ℝ u).smulRight u).toLinearMap
        have hS : S.det ^ 2 = 1 := by
          rw [sq, ← LinearMap.det_comp, show S.comp S = .id by
            ext ξ i; simp [S, inner_sub_right, inner_smul_right]; field_simp; ring,
            LinearMap.det_id]
        change _ = ENNReal.ofReal |((‖u‖ ^ 2)⁻¹ • S).det| * _
        rw [LinearMap.det_smul, finrank_euclideanSpace_fin, abs_mul,
          show |S.det| = 1 by nlinarith only [hS, sq_abs S.det, abs_nonneg S.det], mul_one,
          abs_of_nonneg (by positivity), stereoDensity, stereoDensity, hnsq hu.2,
          ← ENNReal.ofReal_mul (by positivity),
          ← mul_pow, show (‖u‖ ^ 2)⁻¹ * (2 * r / ((‖u‖ ^ 2)⁻¹ + 1)) = 2 * r / (‖u‖ ^ 2 + 1) by
            field_simp [hnu]; ring]
  have htot : roundSphereVolume m r univ = .ofReal (r ^ m * unitSphereVolume m) := by
    rw [roundSphereVolume, Measure.map_apply hinv_m .univ, preimage_univ, withDensity_apply _ .univ,
      Measure.restrict_univ]
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hG {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
        ∫⁻ t in Ioi (0 : ℝ), .ofReal (t ^ (s - 1) * Real.exp (-A * t)) =
          .ofReal (Real.Gamma s * A ^ (-s)) := by
      have hI : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-A * t) = Real.Gamma s * A ^ (-s) := by
        simpa [Real.rpow_one, sub_add_cancel, mul_comm] using
          integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (show -1 < s - 1 by linarith) hA
      rw [← hI, ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hI.symm ▸
        (mul_pos (Real.Gamma_pos_of_pos hs) (Real.rpow_pos_of_pos hA _)).ne'))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ (ht : 0 < _) =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))]
    have hgs {t : ℝ} (ht : 0 < t) : ∫⁻ u : EuclideanSpace ℝ (Fin m),
        .ofReal (Real.exp (-t * ‖u‖ ^ 2)) = .ofReal (Real.pi ^ ((m : ℝ) / 2) * t ^ (-((m : ℝ) / 2)))
      := by
      rw [← (PiLp.volume_preserving_toLp (Fin m)).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
      simp_rw [show ∀ x : Fin m → ℝ, Real.exp (-t * ‖WithLp.toLp 2 x‖ ^ 2) =
        ∏ i, Real.exp (-t * x i ^ 2) from fun _ => by rw [← euc_sum_sq, Finset.mul_sum,
          Real.exp_sum]]
      have hip : Integrable (fun x : Fin m → ℝ => ∏ i, Real.exp (-t * x i ^ 2)) volume :=
        Integrable.fin_nat_prod (μ := fun _ => volume) fun _ => integrable_exp_neg_mul_sq ht
      rw [← ofReal_integral_eq_lintegral_ofReal hip
          (.of_forall fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _),
        integral_fintype_prod_volume_eq_pow fun s : ℝ => Real.exp (-t * s ^ 2), Fintype.card_fin,
        integral_gaussian t, Real.sqrt_div Real.pi_pos.le, div_pow, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
        ← Real.rpow_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le, one_div_mul_eq_div]
    let F (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
      .ofReal (t ^ ((m : ℝ) - 1) * Real.exp (-(‖u‖ ^ 2 + 1) * t))
    have hGp := Real.Gamma_pos_of_pos hm0
    have hbase : ∫⁻ u : EuclideanSpace ℝ (Fin m), .ofReal (((‖u‖ ^ 2 + 1) ^ m)⁻¹) =
        .ofReal (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2) / Real.Gamma m) :=
      (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hGp).ne' ENNReal.ofReal_ne_top).mp <| by
        rw [← ENNReal.ofReal_mul hGp.le, mul_div_cancel₀ _ hGp.ne',
          ← lintegral_const_mul _ (by fun_prop), lintegral_congr fun u => by
            simpa only [Real.rpow_neg (by positivity : 0 ≤ ‖u‖ ^ 2 + 1), Real.rpow_natCast,
              ENNReal.ofReal_mul hGp.le] using (hG hm0 (by positivity : 0 < ‖u‖ ^ 2 + 1)).symm,
          ← lintegral_lintegral_swap (by fun_prop : Measurable (uncurry F)).aemeasurable,
          setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
            simp_rw [show ∀ u, F t u = .ofReal (t ^ ((m : ℝ) - 1) * Real.exp (-1 * t)) *
              .ofReal (Real.exp (-t * ‖u‖ ^ 2)) from fun u => by
                dsimp only [F]; rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add,
                  show -1 * t + -t * ‖u‖ ^ 2 = -(‖u‖ ^ 2 + 1) * t by ring]]
            rw [lintegral_const_mul _ (by fun_prop), hgs ht, ← ENNReal.ofReal_mul (by positivity),
              show t ^ ((m : ℝ) - 1) * Real.exp (-1 * t) *
                (Real.pi ^ ((m : ℝ) / 2) * t ^ (-((m : ℝ) / 2))) = Real.pi ^ ((m : ℝ) / 2) *
                ((t ^ ((m : ℝ) - 1) * t ^ (-((m : ℝ) / 2))) * Real.exp (-1 * t)) by ring,
              ← Real.rpow_add ht, show (m : ℝ) - 1 + -((m : ℝ) / 2) = (m : ℝ) / 2 - 1 by ring,
              ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi ^ ((m : ℝ) / 2))],
          lintegral_const_mul _ (by fun_prop), hG (half_pos hm0) zero_lt_one, Real.one_rpow,
          mul_one, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [stereoDensity, div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 *
      r) ^ m)]
    rw [lintegral_const_mul _ (by fun_prop), hbase, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hdup := Real.Gamma_mul_Gamma_add_half ((m : ℝ) / 2)
    have hm2 : (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 := by ring
    rw [hm2, mul_div_cancel₀ _ two_ne_zero] at hdup
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (1 - (m : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add zero_lt_two, add_sub_cancel, Real.rpow_one]
    have hpi : Real.pi ^ ((m : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ (((m : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, hm2]
    rw [unitSphereVolume, mul_pow, ← mul_div_assoc, ← mul_div_assoc,
      div_eq_div_iff hGp.ne' (Real.Gamma_pos_of_pos (by positivity)).ne']
    linear_combination r ^ m * (2 : ℝ) ^ m * Real.pi ^ ((m : ℝ) / 2) * hdup +
      r ^ m * Real.Gamma m * Real.pi ^ ((m : ℝ) / 2) * Real.sqrt Real.pi * h2 +
      2 * r ^ m * Real.Gamma m * hpi
  exact ⟨hisR, htot, htot ▸ ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr0.le m)
    (unitSphereVolume_pos m).le)⟩

/-- Unit-sphere calibration (`n ≥ 1`): `RoundSphere n 1` has `diam = π`, `Ric = (n - 1) g ≥ 0`,
`scal = n (n - 1)`, and Riemannian volume `unitSphereVolume n`. -/
theorem unitSphere_calibration (n : ℕ) [NeZero n] :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    IsRiemannianVolume n (RoundSphere n 1) (roundSphereVolume n 1) ∧
    Metric.diam (univ : Set (RoundSphere n 1)) = Real.pi ∧
    HasCurvatureRegime n (RoundSphere n 1) ((n : ℝ) - 1) ((n : ℝ) - 1)
      ((n : ℝ) * ((n : ℝ) - 1)) ∧
    HasNonnegRicciAndScalarAtLeast n (RoundSphere n 1) ((n : ℝ) * ((n : ℝ) - 1)) ∧
    (roundSphereVolume n 1 univ).toReal = unitSphereVolume n := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hvol := roundSphere_isRiemannianVolume_and_total n 1
  have hcurv := (roundSphere_curvature n 1).2
  simp only [one_pow, div_one, one_mul] at hvol hcurv
  exact ⟨hvol.1, by simpa using (roundSphere_dist_and_diam n 1).2.1, hcurv,
    hasNonnegRicciAndScalar_of_regime
      (sub_nonneg.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))) le_rfl hcurv,
    hvol.2.2⟩

/-! ### Section 3: Lattice flat tori `LatticeTorus k B` and permutohedral `A_k^*` -/

/-- Integer lattice embedding `(Fin k → ℤ) → ℝ^k`. -/
noncomputable def intVec {k : ℕ} (z : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => z i

private lemma intVec_zero (k : ℕ) : intVec (0 : Fin k → ℤ) = 0 := by ext; simp [intVec]
private lemma intVec_add {k : ℕ} (a b : Fin k → ℤ) : intVec (a + b) = intVec a + intVec b := by
  ext; simp [intVec]
private lemma intVec_neg {k : ℕ} (z : Fin k → ℤ) : intVec (-z) = -intVec z := by ext; simp [intVec]
private lemma intVec_sub {k : ℕ} (a b : Fin k → ℤ) : intVec (a - b) = intVec a - intVec b := by
  ext; simp [intVec]

/-- Covolume `|det B|` of the lattice `B(ℤ^k) ⊂ ℝ^k`. -/
noncomputable def latticeCovolume (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  |LinearMap.det B.toLinearMap|

/-- Covering radius `μ(B(ℤ^k)) = sup_x inf_z ‖x - B z‖`. -/
noncomputable def latticeCoveringRadius (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup (range fun x => sInf (range fun z : Fin k → ℤ => ‖x - B (intVec z)‖))

/-- Covering density `Θ(B(ℤ^k)) = ω_k μ(B(ℤ^k))^k / covol(B(ℤ^k))`. -/
noncomputable def latticeCoveringDensity (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  unitBallVolume k * latticeCoveringRadius k B ^ k / latticeCovolume k B

lemma latticeCovolume_pos (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : 0 < latticeCovolume k B := by
  refine abs_pos.mpr fun h0 => one_ne_zero (α := ℝ) ?_
  have hd := congrArg LinearMap.det (show B.toLinearMap.comp B.symm.toLinearMap = .id by ext; simp)
  rwa [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id, eq_comm] at hd

/-- Euclidean distance from `x` to `B(ℤ^k)`. -/
noncomputable def latticeDist (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := sInf (range fun z : Fin k → ℤ => ‖x - B (intVec z)‖)

/-- Quarter-injectivity radius threshold of `B(ℤ^k)`. -/
noncomputable def latticeSep (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  (4 * max (1 : ℝ) ‖B.symm.toContinuousLinearMap‖)⁻¹

private lemma latticeSep_pos {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : 0 < latticeSep k B :=
  inv_pos.mpr (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

private lemma four_mul_latticeSep_le_norm {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)} {z : Fin k → ℤ} (hz : z ≠ 0) :
    4 * latticeSep k B ≤ ‖B (intVec z)‖ := by
  obtain ⟨i, hi⟩ := ne_iff.mp hz
  have hM : (0 : ℝ) < max 1 ‖B.symm.toContinuousLinearMap‖ :=
    zero_lt_one.trans_le (le_max_left _ _)
  rw [show 4 * latticeSep k B = 1 / max 1 ‖B.symm.toContinuousLinearMap‖ by
    change 4 * (4 * _)⁻¹ = _; field_simp, div_le_iff₀ hM, mul_comm]
  have h2 : ‖intVec z‖ ≤ max 1 ‖B.symm.toContinuousLinearMap‖ * ‖B (intVec z)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] using
      (B.symm.toContinuousLinearMap.le_opNorm (B (intVec z))).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  exact ((show (1 : ℝ) ≤ |(z i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans
    (by simpa [intVec] using PiLp.norm_apply_le (intVec z) i)).trans h2

private lemma latticeDist_le {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) (z : Fin k → ℤ) : latticeDist k B x ≤ ‖x - B (intVec z)‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨z, rfl⟩

open Finset in
private lemma latticeDist_attained {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ∃ z, ‖x - B (intVec z)‖ = latticeDist k B x := by
  let C := ‖B.symm.toContinuousLinearMap‖ * (2 * ‖x‖ + 1); let M : ℤ := ⌈C⌉₊
  let S : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Icc (-M) M
  have h0 : (0 : Fin k → ℤ) ∈ S := by simp [S, M]
  obtain ⟨z₀, _, hmin⟩ := S.exists_min_image (fun z => ‖x - B (intVec z)‖) ⟨0, h0⟩
  refine ⟨z₀, le_antisymm (le_csInf ⟨_, 0, rfl⟩ ?_) (latticeDist_le B x z₀)⟩; rintro _ ⟨z, rfl⟩
  by_cases hz : ‖x - B (intVec z)‖ ≤ ‖x‖ + 1
  · refine hmin z (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp ?_))
    have hB : ‖B (intVec z)‖ ≤ 2 * ‖x‖ + 1 := by
      have h := norm_sub_le x (x - B (intVec z)); rw [sub_sub_cancel] at h; linarith
    have h2 : ‖intVec z‖ ≤ C := by
      simpa only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply, C] using
        (B.symm.toContinuousLinearMap.le_opNorm (B (intVec z))).trans
          (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    exact_mod_cast ((by simpa [intVec] using PiLp.norm_apply_le (intVec z) i :
      |(z i : ℝ)| ≤ ‖intVec z‖).trans (h2.trans (Nat.le_ceil C)) : |(z i : ℝ)| ≤ M)
  · exact (hmin 0 h0).trans (by simp only [intVec_zero, map_zero, sub_zero] at hz ⊢; linarith)

private lemma latticeDist_neg (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : latticeDist k B (-x) = latticeDist k B x := by
  unfold latticeDist; congr 1; ext; constructor <;> rintro ⟨z, rfl⟩ <;>
    exact ⟨-z, by dsimp only; rw [← norm_neg]; exact congrArg norm (by simp [intVec_neg]; abel)⟩

private lemma latticeCoveringRadius_bddAbove {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    BddAbove (range (latticeDist k B)) := by
  refine ⟨‖B.toContinuousLinearMap‖ * √k, ?_⟩; rintro _ ⟨x, rfl⟩
  let u := B.symm x; let z : Fin k → ℤ := fun i => ⌊u.ofLp i⌋
  have hu : ‖u - intVec z‖ ≤ √k := Real.sqrt_sq (norm_nonneg (u - intVec z)) ▸
    Real.sqrt_le_sqrt (by
      rw [← euc_sum_sq]; refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_).trans_eq
        (by simp)
      change (u.ofLp i - z i) ^ 2 ≤ 1
      nlinarith [Int.floor_le (u.ofLp i), Int.lt_floor_add_one (u.ofLp i)])
  exact (latticeDist_le B x z).trans <| (show x - B (intVec z) = B (u - intVec z) by
    simp [u, map_sub]) ▸ (B.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

lemma latticeCoveringRadius_pos (k : ℕ) [hk : NeZero k]
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    0 < latticeCoveringRadius k B := by
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk.out⟩; let x := (1 / 2 : ℝ) • B (.single i0 1)
  obtain ⟨z, hz⟩ := latticeDist_attained B x
  refine lt_of_lt_of_le (show 0 < latticeDist k B x from ?_)
    (le_csSup (latticeCoveringRadius_bddAbove B) ⟨x, rfl⟩)
  rw [← hz, norm_pos_iff]; intro h0
  have hc := congrArg (fun u => (B.symm u).ofLp i0) (sub_eq_zero.mp h0)
  simp only [x, map_smul, B.symm_apply_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one, intVec, WithLp.ofLp_toLp] at hc
  exact (by omega : (1 : ℤ) ≠ 2 * z i0) (by exact_mod_cast (by linarith : (1 : ℝ) = 2 * z i0))

/-! #### Flat torus `LatticeTorus k B`: smooth manifold, metric, curvature, and volume -/

lemma torusRel_iseqv {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Equivalence (fun x y => ∃ z : Fin k → ℤ, x - y = B (intVec z)) :=
  ⟨fun _ => ⟨0, by simp [intVec_zero]⟩, fun ⟨z, h⟩ => ⟨-z, by rw [intVec_neg, map_neg, ← h]; abel⟩,
   fun ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [intVec_add, map_add, ← h₁, ← h₂]; abel⟩⟩

/-- Lattice congruence `x ~ y ↔ x - y ∈ B(ℤ^k)`. -/
noncomputable def torusSetoid (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Setoid (EuclideanSpace ℝ (Fin k)) :=
  ⟨fun x y => ∃ z : Fin k → ℤ, x - y = B (intVec z), torusRel_iseqv B⟩

/-- Flat lattice `k`-torus `ℝ^k / B(ℤ^k)`. -/
def LatticeTorus (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : Type :=
  Quotient (torusSetoid k B)

/-- Canonical quotient projection `ℝ^k → LatticeTorus k B`. -/
noncomputable def torusMk {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x : EuclideanSpace ℝ (Fin k)) : LatticeTorus k B :=
  Quotient.mk (torusSetoid k B) x

lemma torusDist_wd {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin k)} (hx : (torusSetoid k B).r x₁ x₂)
    (hy : (torusSetoid k B).r y₁ y₂) : latticeDist k B (x₁ - y₁) = latticeDist k B (x₂ - y₂) := by
  obtain ⟨zx, hzx⟩ := hx; obtain ⟨zy, hzy⟩ := hy; unfold latticeDist; congr 1; ext
  constructor <;> rintro ⟨z, rfl⟩
  · exact ⟨z - (zx - zy), congrArg norm (by simp [intVec_sub, ← hzx, ← hzy]; abel)⟩
  · exact ⟨z + (zx - zy), congrArg norm (by simp [intVec_add, intVec_sub, ← hzx, ← hzy]; abel)⟩

/-- Quotient flat distance on `LatticeTorus k B`. -/
noncomputable def torusDistFun (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (p q : LatticeTorus k B) : ℝ :=
  Quotient.liftOn₂ p q (fun x y => latticeDist k B (x - y)) fun _ _ _ _ => torusDist_wd B

lemma torusDist_axioms {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    (∀ p, torusDistFun k B p p = 0) ∧ (∀ p q, torusDistFun k B p q = torusDistFun k B q p) ∧
      (∀ p q s, torusDistFun k B p s ≤ torusDistFun k B p q + torusDistFun k B q s) ∧
      ∀ ⦃p q⦄, torusDistFun k B p q = 0 → p = q :=
  ⟨fun p => Quotient.inductionOn p fun x => le_antisymm
      (by change latticeDist k B _ ≤ 0; simpa [intVec_zero] using latticeDist_le B (x - x) 0)
      (Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ norm_nonneg _),
   fun p q => Quotient.inductionOn₂ p q fun x y => by
      change latticeDist k B (x - y) = latticeDist k B (y - x); rw [← latticeDist_neg, neg_sub],
   fun p q s => Quotient.inductionOn₃ p q s fun x y w => by
      obtain ⟨z₁, h₁⟩ := latticeDist_attained B (x - y)
      obtain ⟨z₂, h₂⟩ := latticeDist_attained B (y - w)
      refine (latticeDist_le B (x - w) (z₁ + z₂)).trans ?_
      change _ ≤ latticeDist k B (x - y) + latticeDist k B (y - w)
      rw [← h₁, ← h₂, show x - w - B (intVec (z₁ + z₂)) =
        (x - y - B (intVec z₁)) + (y - w - B (intVec z₂)) by rw [intVec_add, map_add]; abel]
      exact norm_add_le _ _,
   fun p q => Quotient.inductionOn₂ p q fun x y h =>
      let ⟨z, hz⟩ := latticeDist_attained B (x - y)
      Quotient.sound ⟨z, sub_eq_zero.mp (norm_eq_zero.mp (hz.trans h))⟩⟩

/-- Flat quotient `MetricSpace` on `LatticeTorus k B`. -/
noncomputable instance instMetricSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    MetricSpace (LatticeTorus k B) where
  dist := torusDistFun k B
  dist_self := (torusDist_axioms B).1
  dist_comm := (torusDist_axioms B).2.1
  dist_triangle := (torusDist_axioms B).2.2.1
  eq_of_dist_eq_zero h := (torusDist_axioms B).2.2.2 h

private lemma torusMk_dist_le {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x y : EuclideanSpace ℝ (Fin k)) : dist (torusMk (B := B) x) (torusMk y) ≤ ‖x - y‖ := by
  change latticeDist k B (x - y) ≤ ‖x - y‖; simpa [intVec_zero] using latticeDist_le B (x - y) 0

lemma continuous_torusMk (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Continuous (torusMk (k := k) (B := B)) :=
  (LipschitzWith.mk_one fun x y => dist_eq_norm x y ▸ torusMk_dist_le x y).continuous

open Metric in
lemma torusMk_ball_bij {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₀ : EuclideanSpace ℝ (Fin k)) {q : LatticeTorus k B}
    (hq : q ∈ ball (torusMk (B := B) x₀) (latticeSep k B)) :
    ∃! u, u ∈ ball x₀ (latticeSep k B) ∧ torusMk (B := B) u = q := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q; obtain ⟨z, hz⟩ := latticeDist_attained B (y - x₀)
  let u := y - B (intVec z)
  have hub : u ∈ ball x₀ (latticeSep k B) := by
    rwa [mem_ball, dist_eq_norm, show u - x₀ = y - x₀ - B (intVec z) by dsimp [u]; abel, hz]
  have hum : torusMk (B := B) u = torusMk y :=
    Quotient.sound ⟨-z, by dsimp [u]; rw [intVec_neg, map_neg]; abel⟩
  refine ⟨u, ⟨hub, hum⟩, fun v ⟨hvb, hvm⟩ => ?_⟩
  obtain ⟨w, hw⟩ := Quotient.exact (hvm.trans hum.symm)
  by_cases hw0 : w = 0
  · exact sub_eq_zero.mp (by simpa [hw0, intVec_zero] using hw)
  · rw [mem_ball, dist_eq_norm] at hub hvb
    have h := norm_sub_le (v - x₀) (u - x₀); rw [sub_sub_sub_cancel_right, hw] at h
    linarith [four_mul_latticeSep_le_norm (B := B) hw0, latticeSep_pos B]

/-- Local isometric inverse of `torusMk` on a `latticeSep`-ball. -/
noncomputable def torusChartFun (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin k)) (q : LatticeTorus k B) : EuclideanSpace ℝ (Fin k) :=
  @dite _ (q ∈ Metric.ball (torusMk (B := B) x₀) (latticeSep k B)) (Classical.propDecidable _)
    (fun hq => (torusMk_ball_bij x₀ hq).exists.choose) (fun _ => x₀)

open Metric in
lemma torusChartFun_spec {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₀ : EuclideanSpace ℝ (Fin k)) {q : LatticeTorus k B}
    (hq : q ∈ ball (torusMk (B := B) x₀) (latticeSep k B)) :
    torusChartFun k B x₀ q ∈ ball x₀ (latticeSep k B) ∧
      torusMk (B := B) (torusChartFun k B x₀ q) = q := by
  unfold torusChartFun; rw [dif_pos hq]; exact (torusMk_ball_bij x₀ hq).exists.choose_spec

open Metric in
private lemma torusChartFun_isom {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₀ : EuclideanSpace ℝ (Fin k)) {q₁ q₂ : LatticeTorus k B}
    (hq₁ : q₁ ∈ ball (torusMk (B := B) x₀) (latticeSep k B))
    (hq₂ : q₂ ∈ ball (torusMk (B := B) x₀) (latticeSep k B)) :
    ‖torusChartFun k B x₀ q₁ - torusChartFun k B x₀ q₂‖ = dist q₁ q₂ := by
  obtain ⟨hb₁, hm₁⟩ := torusChartFun_spec x₀ hq₁; obtain ⟨hb₂, hm₂⟩ := torusChartFun_spec x₀ hq₂
  set d := torusChartFun k B x₀ q₁ - torusChartFun k B x₀ q₂
  rw [← hm₁, ← hm₂]; change ‖d‖ = latticeDist k B d
  refine le_antisymm ?_ (by simpa [intVec_zero] using latticeDist_le B d 0)
  obtain ⟨z, hz⟩ := latticeDist_attained B d; rw [← hz]
  by_cases hz0 : z = 0
  · simp [hz0, intVec_zero]
  · rw [mem_ball, dist_eq_norm] at hb₁ hb₂
    have h1 := norm_sub_le (torusChartFun k B x₀ q₁ - x₀) (torusChartFun k B x₀ q₂ - x₀)
    have h2 := norm_sub_le d (d - B (intVec z)); rw [sub_sub_sub_cancel_right] at h1
    rw [sub_sub_cancel] at h2; linarith [four_mul_latticeSep_le_norm (B := B) hz0, latticeSep_pos B]

open Metric in
lemma torusChartFun_props {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin k)) :
    MapsTo (torusMk (B := B)) (ball x₀ (latticeSep k B)) (ball (torusMk x₀) (latticeSep k B)) ∧
      (∀ ⦃u⦄, u ∈ ball x₀ (latticeSep k B) → torusChartFun k B x₀ (torusMk u) = u) ∧
      ContinuousOn (torusChartFun k B x₀) (ball (torusMk x₀) (latticeSep k B)) := by
  have hm : MapsTo (torusMk (B := B)) (ball x₀ (latticeSep k B))
      (ball (torusMk x₀) (latticeSep k B)) := fun u hu =>
    mem_ball.mpr ((torusMk_dist_le u x₀).trans_lt (by simpa [dist_eq_norm] using hu))
  exact ⟨hm, fun u hu => (torusMk_ball_bij x₀ (hm hu)).unique (torusChartFun_spec x₀ (hm hu))
    ⟨hu, rfl⟩, fun q hq => continuousWithinAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun {_} hq' hd => by rwa [dist_eq_norm, torusChartFun_isom x₀ hq' hq]⟩⟩

/-- Local isometric ball chart on `LatticeTorus k B` centered at `torusMk x₀`. -/
noncomputable def torusBallChart (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin k)) :
    OpenPartialHomeomorph (LatticeTorus k B) (EuclideanSpace ℝ (Fin k)) where
  toFun := torusChartFun k B x₀
  invFun := torusMk
  source := Metric.ball (torusMk x₀) (latticeSep k B)
  target := Metric.ball x₀ (latticeSep k B)
  map_source' _ hq := (torusChartFun_spec x₀ hq).1
  map_target' := (torusChartFun_props B x₀).1
  left_inv' _ hq := (torusChartFun_spec x₀ hq).2
  right_inv' _ hu := (torusChartFun_props B x₀).2.1 hu
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (torusChartFun_props B x₀).2.2
  continuousOn_invFun := (continuous_torusMk k B).continuousOn

lemma torus_mem_chart_source {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (p : LatticeTorus k B) :
    p ∈ (torusBallChart k B (Quotient.out p)).source := by
  simpa [torusBallChart, show torusMk (B := B) (Quotient.out p) = p from Quotient.out_eq p] using
    latticeSep_pos B

/-- Translation-ball `ChartedSpace` structure on `LatticeTorus k B`. -/
noncomputable instance instChartedSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ChartedSpace (EuclideanSpace ℝ (Fin k)) (LatticeTorus k B) where
  atlas := range (torusBallChart k B)
  chartAt p := torusBallChart k B (Quotient.out p)
  mem_chart_source := torus_mem_chart_source B
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

private lemma torus_trans_locally_shift {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₁ x₂ : EuclideanSpace ℝ (Fin k)) {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ ((torusBallChart k B x₁).symm ≫ₕ torusBallChart k B x₂).source) :
    HasFDerivAt (fun v => torusChartFun k B x₂ (torusMk (B := B) v)) (.id ℝ _) u ∧
      ContDiffAt ℝ ∞ (fun v => torusChartFun k B x₂ (torusMk (B := B) v)) u := by
  obtain ⟨z₀, hz₀⟩ := Quotient.exact (torusChartFun_spec x₂ hu.2).2
  have hev : (fun v => torusChartFun k B x₂ (torusMk (B := B) v)) =ᶠ[𝓝 u] (· + B (intVec z₀)) := by
    filter_upwards [((torusBallChart k B x₁).symm ≫ₕ torusBallChart k B x₂).open_source.mem_nhds hu,
      Metric.ball_mem_nhds u (latticeSep_pos B)] with v hv hvb
    obtain ⟨z, hz⟩ := Quotient.exact (torusChartFun_spec x₂ hv.2).2
    refine eq_add_of_sub_eq' ((show z = z₀ by
      by_contra hne; have h4 := four_mul_latticeSep_le_norm (B := B) (sub_ne_zero.mpr hne)
      have hvu : ‖v - u‖ < latticeSep k B := by simpa [dist_eq_norm] using hvb
      let fv := torusChartFun k B x₂ (torusMk v); let fu := torusChartFun k B x₂ (torusMk u)
      have hfu : ‖fv - fu‖ < latticeSep k B :=
        (torusChartFun_isom x₂ hv.2 hu.2).trans_lt ((torusMk_dist_le v u).trans_lt hvu)
      have h1 : fv - v = B (intVec z) := hz; have h0 : fu - u = B (intVec z₀) := hz₀
      have htr := norm_sub_le (fv - fu) (v - u)
      rw [intVec_sub, map_sub, ← h1, ← h0,
        show fv - v - (fu - u) = fv - fu - (v - u) by abel] at h4
      linarith [latticeSep_pos B]) ▸ hz)
  exact ⟨by simpa using ((hasFDerivAt_id u).add (hasFDerivAt_const _ u)).congr_of_eventuallyEq hev,
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev⟩

lemma isManifold_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsManifold (𝓡 k) ∞ (LatticeTorus k B) := by
  apply isManifold_of_contDiffOn (𝓡 k) ∞ (LatticeTorus k B); rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  exact fun _ hu => (torus_trans_locally_shift x₁ x₂ hu).2.contDiffWithinAt

/-- `LatticeTorus k B` is a smooth boundaryless `k`-manifold. -/
instance instIsManifoldLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsManifold (𝓡 k) ∞ (LatticeTorus k B) := isManifold_latticeTorus B

private lemma torus_tangentCoordChange_eq_id {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (p q s : LatticeTorus k B)
    (hs₁ : s ∈ (chartAt (EuclideanSpace ℝ (Fin k)) p).source)
    (hs₂ : s ∈ (chartAt (EuclideanSpace ℝ (Fin k)) q).source) :
    tangentCoordChange (𝓡 k) p q s = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
  change fderivWithin ℝ (fun v => torusChartFun k B _ (torusMk v)) (range (𝓡 k)) _ = _
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (torus_trans_locally_shift (B := B) (Quotient.out p) (Quotient.out q)
    ⟨(torusChartFun_spec _ hs₁).1, by
      change torusMk (B := B) _ ∈ (torusBallChart k B (Quotient.out q)).source
      rwa [(torusChartFun_spec (Quotient.out p) hs₁).2]⟩).1.fderiv

private lemma contMDiff_torusMk (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiff (𝓡 k) (𝓡 k) ∞ (torusMk (k := k) (B := B)) := fun x =>
  contMDiffAt_iff.mpr ⟨(continuous_torusMk k B).continuousAt,
    (torus_trans_locally_shift (B := B) x _ ⟨Metric.mem_ball_self (latticeSep_pos B),
      mem_chart_source (EuclideanSpace ℝ (Fin k)) (torusMk x)⟩).2.contDiffWithinAt⟩

private lemma mfderiv_torusMk (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : mfderiv (𝓡 k) (𝓡 k) (torusMk (k := k) (B := B)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
  simp only [mfderiv, (contMDiff_torusMk k B x).mdifferentiableAt inf_ne, ↓reduceIte,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (torus_trans_locally_shift (B := B) x _ ⟨Metric.mem_ball_self (latticeSep_pos B),
    mem_chart_source (EuclideanSpace ℝ (Fin k)) (torusMk x)⟩).1.fderiv

lemma compactSpace_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CompactSpace (LatticeTorus k B) := ⟨((isCompact_univ_pi fun _ => isCompact_Icc).image
    ((continuous_torusMk k B).comp (B.continuous.comp (PiLp.continuous_toLp 2 _)))
    ).of_isClosed_subset isClosed_univ fun p _ => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p; let z : Fin k → ℤ := fun i => ⌊(B.symm x).ofLp i⌋
      refine ⟨fun i => (B.symm x).ofLp i - z i, fun _ _ => ⟨sub_nonneg.mpr (Int.floor_le _),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩, ?_⟩
      change torusMk (B (B.symm x - intVec z)) = torusMk x; rw [map_sub, B.apply_symm_apply]
      exact Quotient.sound ⟨-z, by rw [intVec_neg, map_neg]; abel⟩⟩

/-- `LatticeTorus k B` is compact. -/
instance instCompactSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CompactSpace (LatticeTorus k B) := compactSpace_latticeTorus B

/-- `LatticeTorus k B` is connected. -/
instance instConnectedSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ConnectedSpace (LatticeTorus k B) :=
  Surjective.connectedSpace Quotient.exists_rep (continuous_torusMk k B)

lemma secondCountable_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    SecondCountableTopology (LatticeTorus k B) :=
  have := TopologicalSpace.isSeparable_univ_iff.mp
    ((TopologicalSpace.isSeparable_range (continuous_torusMk k B)).mono fun p _ =>
      Quotient.exists_rep p)
  UniformSpace.secondCountable_of_separable _

/-- `LatticeTorus k B` is second countable. -/
noncomputable instance instSecondCountableLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    SecondCountableTopology (LatticeTorus k B) := secondCountable_latticeTorus B

/-- Borel measurable space on `LatticeTorus k B`. -/
noncomputable instance instMeasurableSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    MeasurableSpace (LatticeTorus k B) := borel _

/-- `LatticeTorus k B` carries the Borel σ-algebra. -/
instance instBorelSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    BorelSpace (LatticeTorus k B) := ⟨rfl⟩

lemma torusMetric_smooth_sec {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiff (𝓡 k) ((𝓡 k).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) ∞
      (fun q : LatticeTorus k B => (⟨q, (eucInnerCLM k :
        TangentSpace (𝓡 k) q →L[ℝ] TangentSpace (𝓡 k) q →L[ℝ] ℝ)⟩ : TotalSpace
        (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        fun x : LatticeTorus k B => TangentSpace (𝓡 k) x →L[ℝ] TangentSpace (𝓡 k) x →L[ℝ] ℝ)) :=
  fun p => (contMDiffAt_section p).mpr <| (contMDiffAt_const (c := eucInnerCLM k)
    ).congr_of_eventuallyEq <| eventuallyEq_of_mem
    ((chartAt (EuclideanSpace ℝ (Fin k)) p).open_source.mem_nhds (mem_chart_source _ p))
    fun q hq => by
      have hs : ∀ ξ, ((trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) p
          ).symmL ℝ q ξ : EuclideanSpace ℝ (Fin k)) = ξ := fun ξ =>
        congrArg (· ξ) (((tangentBundleCore (𝓡 k) _).trivializationAt_symmL hq).trans
          (torus_tangentCoordChange_eq_id B p q q hq (mem_chart_source _ q)))
      ext ξ η; rw [bilin_triv_apply p hq (eucInnerCLM k : TangentSpace (𝓡 k) q →L[ℝ] _) ξ η]
      change @inner ℝ (EuclideanSpace ℝ (Fin k)) _ _ _ = @inner ℝ _ _ ξ η; rw [hs ξ, hs η]

/-- Flat Euclidean Riemannian metric on `LatticeTorus k B`. -/
noncomputable def latticeTorusMetric (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) where
  inner p := (eucInnerCLM k : TangentSpace (𝓡 k) p →L[ℝ] TangentSpace (𝓡 k) p →L[ℝ] ℝ)
  symm _ v w := real_inner_comm (F := EuclideanSpace ℝ (Fin k)) w v
  pos _ _ hv := (real_inner_self_pos (F := EuclideanSpace ℝ (Fin k))).mpr hv
  isVonNBounded _ := posDef_isVonNBounded fun _ =>
    (real_inner_self_pos (F := EuclideanSpace ℝ (Fin k))).mpr
  contMDiff p := torusMetric_smooth_sec B p

/-- `RiemannianBundle` instance on `LatticeTorus k B`. -/
noncomputable instance instRiemannianBundleLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    RiemannianBundle (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).toRiemannianMetric⟩

/-- `IsContMDiffRiemannianBundle` instance on `LatticeTorus k B`. -/
instance instIsContMDiffRiemannianLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).inner, (latticeTorusMetric k B).contMDiff, fun _ _ _ => rfl⟩

/-- `IsContinuousRiemannianBundle` instance on `LatticeTorus k B`. -/
instance instIsContinuousRiemannianLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).inner, (latticeTorusMetric k B).contMDiff.continuous, fun _ _ _ => rfl⟩

private lemma tangent_norm {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (q : LatticeTorus k B) (v : TangentSpace (𝓡 k) q) :
    ‖v‖ = @norm (EuclideanSpace ℝ (Fin k)) _ v :=
  let w : EuclideanSpace ℝ (Fin k) := v
  (norm_eq_sqrt_real_inner v).trans (norm_eq_sqrt_real_inner w).symm

private lemma torus_geodesic {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (p q : LatticeTorus k B) :
    ∃ γ : ℝ → LatticeTorus k B, ContMDiff 𝓘(ℝ, ℝ) (𝓡 k) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 k) γ t (1 : ℝ)‖ = dist p q := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p; obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  obtain ⟨z, hz⟩ := latticeDist_attained B (y - x); let w := y - x - B (intVec z)
  have hl : ContDiff ℝ ∞ (fun s : ℝ => x + s • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨fun t => torusMk (x + t • w), (contMDiff_torusMk k B).comp hl.contMDiff,
    by simp only [zero_smul, add_zero]; rfl,
    Quotient.sound ⟨-z, by dsimp [w]; rw [intVec_neg, map_neg]; module⟩, fun t => ?_⟩
  have hc := congrArg (· (1 : ℝ)) (mfderiv_comp t
    ((contMDiff_torusMk k B _).mdifferentiableAt inf_ne)
    (hl.contMDiff.contMDiffAt.mdifferentiableAt inf_ne))
  rw [mfderiv_torusMk, mfderiv_eq_fderiv, (show HasDerivAt (fun s : ℝ => x + s • w) w t by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x).hasFDerivAt.fderiv] at hc
  exact (tangent_norm _ _).trans <| (congrArg (fun v : EuclideanSpace ℝ (Fin k) => ‖v‖)
    (hc.trans (one_smul ℝ w))).trans (hz.trans (dist_comm (torusMk (B := B) y) (torusMk x)))

open Metric intervalIntegral in
lemma torus_riemannianEDist_eq {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (p q : LatticeTorus k B) : riemannianEDist (𝓡 k) p q = edist p q := by
  refine le_antisymm ?_ (le_of_forall_gt fun r hr => ?_)
  · obtain ⟨γ, hγ, h0, h1, hsp⟩ := torus_geodesic B p q
    refine (riemannianEDist_le_pathELength (hγ.of_le (by simp)).contMDiffOn h0 h1
      zero_le_one).trans ?_
    have hpl : pathELength (𝓡 k) γ 0 1 = ∫⁻ _ in Icc (0 : ℝ) 1, .ofReal (dist p q) :=
      pathELength_eq_lintegral_mfderiv_Icc.trans <| setLIntegral_congr_fun measurableSet_Icc
        fun t _ => (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (hsp t))
    rw [hpl, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, edist_dist]
  · obtain ⟨γ, h0, h1, hγ, hlt⟩ := exists_lt_of_riemannianEDist_lt hr
    obtain ⟨δ, hδ, hδs⟩ := uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn) _ (latticeSep_pos B)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNr : (0 : ℝ) < N := (div_pos zero_lt_one hδ).trans hN
    let τ : ℕ → ℝ := fun j => j / N
    let f : ℝ → ℝ := fun t => ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) γ (Icc 0 1) t 1‖
    have hfc : ContinuousOn f (Icc 0 1) := speed_continuousOn_Icc hγ
    have hτ : ∀ j : ℕ, τ j < τ (j + 1) := fun j =>
      div_lt_div_of_pos_right (by exact_mod_cast j.lt_succ_self) hNr
    have hsub : ∀ {j}, j < N → Icc (τ j) (τ (j + 1)) ⊆ Icc 0 1 := fun hj _ ht =>
      ⟨(div_nonneg (Nat.cast_nonneg _) hNr.le).trans ht.1,
        ht.2.trans ((div_le_one hNr).mpr (by exact_mod_cast hj))⟩
    have hseg : ∀ j ∈ Finset.range N, dist (γ (τ j)) (γ (τ (j + 1))) ≤ ∫ t in τ j..τ (j + 1), f t :=
      fun j hj => by
        have hjN := Finset.mem_range.mp hj; let I := Icc (τ j) (τ (j + 1))
        let x₀ := Quotient.out (γ (τ j)); let e := torusBallChart k B x₀
        have he : ContMDiffOn (𝓡 k) (𝓡 k) ∞ e e.source := contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas ⟨x₀, rfl⟩)
        have hm : ∀ t ∈ I, γ t ∈ e.source := fun t ht => by
          change dist (γ t) (torusMk x₀) < _
          rw [show torusMk (B := B) x₀ = _ from Quotient.out_eq _]
          refine hδs t (hsub hjN ht) (τ j) (hsub hjN ⟨le_rfl, (hτ j).le⟩) ?_
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, (div_lt_comm₀ hδ hNr).mp hN,
            show τ (j + 1) - τ j = 1 / N by dsimp [τ]; push_cast; ring]
        let g : ℝ → EuclideanSpace ℝ (Fin k) := e ∘ γ
        have hgc : ContDiffOn ℝ 1 g I := contMDiffOn_iff_contDiffOn.mp
          ((he.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hγ.mono (hsub hjN)) hm)
        have hud := uniqueDiffOn_Icc (hτ j)
        have hgd : ∀ t ∈ I, HasDerivWithinAt g (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) γ (Icc 0 1) t 1) I t :=
          fun t ht => by
            have hmd := ((he _ (hm t ht)).contMDiffAt
              (e.open_source.mem_nhds (hm t ht))).mdifferentiableAt inf_ne
            obtain ⟨hu, hum⟩ := torusChartFun_spec x₀ (hm t ht)
            have hc := mfderiv_comp (torusChartFun k B x₀ (γ t)) (by rwa [hum])
              ((contMDiff_torusMk k B _).mdifferentiableAt inf_ne)
            rw [mfderiv_torusMk] at hc; change _ = mfderiv (𝓡 k) (𝓡 k) e _ at hc; rw [hum] at hc
            have hed : mfderiv (𝓡 k) (𝓡 k) e (γ t) = .id ℝ _ := hc.symm.trans
              ((hasMFDerivAt_id _).congr_of_eventuallyEq <| eventuallyEq_of_mem
                (isOpen_ball.mem_nhds hu) fun _ h => (torusChartFun_props B x₀).2.1 h).mfderiv
            have hγd := (hγ t (hsub hjN ht)).mdifferentiableWithinAt one_ne_zero
            have hsq := congrArg (· (1 : ℝ)) <| (mfderivWithin_subset (hsub hjN)
              (hud t ht).uniqueMDiffWithinAt (hmd.comp_mdifferentiableWithinAt t hγd)).trans <| by
                simpa only [mfderivWithin_univ] using mfderivWithin_comp t
                  (hmd.mdifferentiableWithinAt (s := univ)) hγd (subset_univ _)
                  (uniqueDiffOn_Icc zero_lt_one t (hsub hjN ht)).uniqueMDiffWithinAt
            rw [hed, mfderivWithin_eq_fderivWithin] at hsq
            exact (fderivWithin_derivWithin.symm.trans hsq) ▸
              (hgc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
        rw [dist_comm, ← torusChartFun_isom x₀ (hm _ ⟨(hτ j).le, le_rfl⟩)
          (hm _ ⟨le_rfl, (hτ j).le⟩)]; change ‖g (τ (j + 1)) - g (τ j)‖ ≤ _
        rw [← integral_eq_sub_of_hasDeriv_right_of_le (hτ j).le hgc.continuousOn (fun t ht =>
            (hgd t ⟨ht.1.le, ht.2.le⟩).mono_of_mem_nhdsWithin <| mem_of_superset
              (Ico_mem_nhdsGT ht.2) (Ico_subset_Icc_self.trans (Icc_subset_Icc_left ht.1.le)))
          (((hgc.continuousOn_derivWithin hud le_rfl).congr fun t ht =>
            ((hgd t ht).derivWithin (hud t ht)).symm).intervalIntegrable_of_Icc (hτ j).le)]
        exact (intervalIntegral.norm_integral_le_integral_norm (hτ j).le).trans_eq
          (intervalIntegral.integral_congr fun t _ => (tangent_norm (γ t) _).symm)
    refine lt_of_le_of_lt ?_ hlt
    rw [edist_dist, pathELength_eq_lintegral_mfderivWithin_Icc,
      setLIntegral_congr_fun measurableSet_Icc fun _ _ => (ofReal_norm _).symm,
      ← ofReal_integral_eq_lintegral_ofReal (hfc.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal <| by
      simpa [τ, div_self hNr.ne', h0, h1, integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
        using (dist_le_range_sum_dist (fun j => γ (τ j)) N).trans ((Finset.sum_le_sum hseg).trans_eq
          (sum_integral_adjacent_intervals fun j hj =>
            (hfc.mono (hsub hj)).intervalIntegrable_of_Icc (hτ j).le))

/-- `IsRiemannianManifold` instance on `LatticeTorus k B`. -/
instance instIsRiemannianManifoldLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsRiemannianManifold (𝓡 k) (LatticeTorus k B) where
  out p q := (torus_riemannianEDist_eq B p q).symm

/-- Exact diameter `diam(ℝ^k / B(ℤ^k)) = μ(B(ℤ^k))` and minimizing constant-speed geodesics. -/
theorem latticeTorus_diam_and_geodesic (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Metric.diam (univ : Set (LatticeTorus k B)) = latticeCoveringRadius k B ∧
      ∀ p q : LatticeTorus k B, ∃ γ : ℝ → LatticeTorus k B,
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 k) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
          ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 k) γ t (1 : ℝ)‖ = dist p q :=
  ⟨le_antisymm (Metric.diam_le_of_forall_dist_le
      (Real.sSup_nonneg fun _ ⟨_, h⟩ => h ▸ Real.sInf_nonneg fun _ ⟨_, h'⟩ => h' ▸ norm_nonneg _)
      fun p _ q _ => Quotient.inductionOn₂ p q fun x y =>
        le_csSup (latticeCoveringRadius_bddAbove B) ⟨x - y, rfl⟩)
    (csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ => hx ▸ by
      change latticeDist k B x ≤ _
      rw [show latticeDist k B x = dist (torusMk (B := B) x) (torusMk 0) by
        change _ = latticeDist k B (x - 0); rw [sub_zero]]
      exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)),
    torus_geodesic B⟩

/-! #### Flat Levi-Civita connection, zero curvature, and Haar volume on `LatticeTorus` -/

/-- Periodic lift of a vector field on `LatticeTorus k B` to `ℝ^k`. -/
noncomputable def torusVecLift {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (Y (torusMk (B := B) x) : EuclideanSpace ℝ (Fin k))

private lemma torusVecLift_ev {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p) (x : EuclideanSpace ℝ (Fin k)) :
    (fun u => (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) (torusMk x)
      ⟨torusMk u, Y (torusMk u)⟩).2) =ᶠ[𝓝 x] torusVecLift Y := by
  filter_upwards [(continuous_torusMk k B).continuousAt
    ((chartAt (EuclideanSpace ℝ (Fin k)) (torusMk x)).open_source.mem_nhds
      (mem_chart_source _ _))] with u hu
  change tangentCoordChange (𝓡 k) _ _ _ _ = _
  rw [torus_tangentCoordChange_eq_id B _ _ _ (mem_chart_source _ _) hu]; rfl

private lemma torusVecLift_diffAt {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    {Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p} {x : EuclideanSpace ℝ (Fin k)}
    (hY : MDifferentiableAt (𝓡 k) ((𝓡 k).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 k) (LatticeTorus k B))) (torusMk x)) :
    DifferentiableAt ℝ (torusVecLift Y) x :=
  mdifferentiableAt_iff_differentiableAt.mp <| (((mdifferentiableAt_section (𝓡 k) Y).mp hY).comp x
    ((contMDiff_torusMk k B x).mdifferentiableAt inf_ne)).congr_of_eventuallyEq
      (torusVecLift_ev Y x).symm

/-- Flat Euclidean covariant derivative operator on `LatticeTorus k B`. -/
noncomputable def torusCovOp (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p)
    (p : LatticeTorus k B) : TangentSpace (𝓡 k) p →L[ℝ] TangentSpace (𝓡 k) p :=
  fderiv ℝ (torusVecLift Y) (Quotient.out p)

private lemma torusCovOp_mk {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p) (x : EuclideanSpace ℝ (Fin k)) :
    (torusCovOp k B Y (torusMk (B := B) x) :
      EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =
      fderiv ℝ (torusVecLift Y) x := by
  obtain ⟨z, hz⟩ := Quotient.exact (Quotient.out_eq (torusMk (B := B) x))
  conv_rhs => rw [show torusVecLift Y = fun u => torusVecLift Y (u + B (intVec z)) from
    funext fun u => congrArg (fun q => (Y q : EuclideanSpace ℝ (Fin k)))
      (Quotient.sound ⟨z, by abel⟩ : torusMk (B := B) _ = torusMk u).symm]
  rw [fderiv_comp_add_right, (eq_add_of_sub_eq' hz).symm]; rfl

private lemma fderiv_comp_torusMk {k : ℕ}
    {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    {f : LatticeTorus k B → ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hf : MDifferentiableAt (𝓡 k) 𝓘(ℝ, ℝ) f (torusMk (B := B) x)) :
    DifferentiableAt ℝ (f ∘ torusMk (B := B)) x ∧
      fderiv ℝ (f ∘ torusMk (B := B)) x = mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f (torusMk x) := by
  have hm := (contMDiff_torusMk k B x).mdifferentiableAt inf_ne
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hf.comp x hm), ContinuousLinearMap.ext fun v =>
    ?_⟩
  have hc := congrArg (· v) (mfderiv_comp x hf hm)
  rwa [mfderiv_torusMk, mfderiv_eq_fderiv] at hc

lemma torusCov_isCov {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsCovariantDerivativeOn (EuclideanSpace ℝ (Fin k)) (torusCovOp k B) univ where
  add {_ _ p} h₁ h₂ _ :=
    let x := Quotient.out p; have hxp : torusMk (B := B) x = p := Quotient.out_eq p
    fderiv_add (torusVecLift_diffAt (by change MDifferentiableAt _ _ _ (torusMk x); rwa [hxp]))
      (torusVecLift_diffAt (by change MDifferentiableAt _ _ _ (torusMk x); rwa [hxp]))
  leibniz {Y f p} hY hf _ := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p; obtain ⟨hfd, hmfd⟩ := fderiv_comp_torusMk hf
    change (torusCovOp k B (f • Y) (torusMk x) : EuclideanSpace ℝ (Fin k) →L[ℝ] _) = _
    ext v; refine (congrArg (· v) ((torusCovOp_mk B (f • Y) x).trans
      (hfd.hasFDerivAt.smul (torusVecLift_diffAt hY).hasFDerivAt).fderiv)).trans ?_
    let v' : EuclideanSpace ℝ (Fin k) := v
    let df : ℝ := mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f (torusMk x) v'
    let dy : EuclideanSpace ℝ (Fin k) := torusCovOp k B Y (torusMk x) v'
    change f (torusMk x) • fderiv ℝ (torusVecLift Y) x v' +
      fderiv ℝ (f ∘ torusMk) x v' • torusVecLift Y x = f (torusMk x) • dy + df • torusVecLift Y x
    rw [show dy = fderiv ℝ (torusVecLift Y) x v' from congrArg (· v') (torusCovOp_mk B Y x),
      show fderiv ℝ (f ∘ torusMk) x v' = df from congrArg (· v') hmfd]

/-- Flat Euclidean Levi-Civita connection on `LatticeTorus k B`. -/
noncomputable def latticeTorusCov (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CovariantDerivative (𝓡 k) (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) where
  toFun := torusCovOp k B
  isCovariantDerivativeOnUniv := torusCov_isCov B

/-- `latticeTorusCov` is the flat (`R = 0`) Levi-Civita connection certifying zero curvature. -/
theorem latticeTorus_flat_curvature (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsLeviCivitaConnection k (latticeTorusCov k B) ∧
      (∀ X Y Z : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p,
        IsSmoothVectorField k X → IsSmoothVectorField k Y → IsSmoothVectorField k Z →
        ∀ p : LatticeTorus k B, riemannCurvature k (latticeTorusCov k B) X Y Z p = 0) ∧
      HasCurvatureRegime k (LatticeTorus k B) 0 0 0 := by
  have h2le : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hpb : ∀ V : (q : LatticeTorus k B) → TangentSpace (𝓡 k) q,
      VectorField.mpullback (𝓡 k) (𝓡 k) (torusMk (B := B)) V = torusVecLift V := fun V => by
    ext u; simp only [VectorField.mpullback_apply, mfderiv_torusMk]
    exact congrArg (fun L : _ →L[ℝ] _ => L (V (torusMk u))) ContinuousLinearMap.inverse_id
  have hbr : ∀ {X Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p} {x},
      MDifferentiableAt (𝓡 k) ((𝓡 k).prod 𝓘(ℝ, _)) (fun q => (⟨q, X q⟩ : TangentBundle _ _))
        (torusMk x) →
      MDifferentiableAt (𝓡 k) ((𝓡 k).prod 𝓘(ℝ, _)) (fun q => (⟨q, Y q⟩ : TangentBundle _ _))
        (torusMk x) →
      torusVecLift (VectorField.mlieBracket (𝓡 k) X Y) x = fderiv ℝ (torusVecLift Y) x
        (torusVecLift X x) - fderiv ℝ (torusVecLift X) x (torusVecLift Y x) := fun {X Y x} hX hY =>
    by
    let _ : IsManifold (𝓡 k) (minSmoothness ℝ 2) (LatticeTorus k B) := .of_le h2le
    have hp := VectorField.mpullback_mlieBracket (n := ∞) hX hY (contMDiff_torusMk k B x) h2le
    rw [hpb, hpb, hpb] at hp
    have htr : ∀ (V : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) u,
        (trivializationAt (EuclideanSpace ℝ (Fin k)) (TangentSpace (𝓡 k)) x
          ⟨(chartAt _ x).symm u, V ((chartAt _ x).symm u)⟩).2 = V u := fun V u => by
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
        TangentBundle.trivializationAt_apply, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      change fderiv ℝ (fun z => z) u (V u) = V u; rw [fderiv_fun_id]; rfl
    have hm := (chart_symm_triv_and_mlieBracket (n := k) (M := EuclideanSpace ℝ (Fin k)) x).2.2
      (torusVecLift X) (torusVecLift Y)
    rw [funext (htr _), funext (htr _), chartAt_self_eq] at hm; exact hp.trans hm
  have hlc : IsLeviCivitaConnection k (latticeTorusCov k B) :=
    ⟨(CovariantDerivative.isMetricCompatible_iff _).mpr fun {p X Y Z} _ hY hZ => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p; let v : EuclideanSpace ℝ (Fin k) := X (torusMk x)
      change mfderiv (𝓡 k) 𝓘(ℝ, ℝ) _ (torusMk x) v =
        @inner ℝ (EuclideanSpace ℝ (Fin k)) _ ((torusCovOp k B Y (torusMk x) : _ →L[ℝ] _) v)
          (torusVecLift Z x) +
        @inner ℝ (EuclideanSpace ℝ (Fin k)) _ (torusVecLift Y x)
          ((torusCovOp k B Z (torusMk x) : _ →L[ℝ] _) v)
      rw [← (fderiv_comp_torusMk (hY.inner_bundle hZ)).2, torusCovOp_mk, torusCovOp_mk]
      exact (congrArg (· v) ((torusVecLift_diffAt hY).hasFDerivAt.inner ℝ
        (torusVecLift_diffAt hZ).hasFDerivAt).fderiv).trans
          ((fderivInnerCLM_apply (𝕜 := ℝ) (_, _) (_, _)).trans (add_comm _ _)),
     (CovariantDerivative.torsion_eq_zero_iff _).mpr fun {X Y p} hX hY => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      change ((torusCovOp k B Y (torusMk x) : _ →L[ℝ] _) _ -
        (torusCovOp k B X (torusMk x) : _ →L[ℝ] _) _ : EuclideanSpace ℝ (Fin k)) = _
      rw [torusCovOp_mk, torusCovOp_mk]; exact (hbr hX hY).symm⟩
  have hR0 : ∀ X Y Z : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p,
      IsSmoothVectorField k X → IsSmoothVectorField k Y → IsSmoothVectorField k Z →
      ∀ p, riemannCurvature k (latticeTorusCov k B) X Y Z p = 0 := fun X Y Z hX hY hZ p => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    have hsm : ∀ {V : (q : LatticeTorus k B) → TangentSpace (𝓡 k) q},
        IsSmoothVectorField k V → ContDiffAt ℝ ∞ (torusVecLift V) x := fun hV =>
      contMDiffAt_iff_contDiffAt.mp <| (((contMDiffAt_section _).mp (hV _)).comp x
        ((contMDiff_torusMk k B x).of_le (WithTop.coe_le_coe.mpr le_top))).congr_of_eventuallyEq
          (torusVecLift_ev _ x).symm
    have h2 : ∀ {V : (q : LatticeTorus k B) → TangentSpace (𝓡 k) q}, IsSmoothVectorField k V →
        ∀ v, fderiv ℝ (torusVecLift fun q => torusCovOp k B Z q (V q)) x v =
          fderiv ℝ (fderiv ℝ (torusVecLift Z)) x v (torusVecLift V x) +
            fderiv ℝ (torusVecLift Z) x (fderiv ℝ (torusVecLift V) x v) := fun {V} hV v => by
      rw [show torusVecLift (fun q => torusCovOp k B Z q (V q)) = fun u =>
        fderiv ℝ (torusVecLift Z) u (torusVecLift V u) from funext fun u =>
          congrArg (· (torusVecLift V u)) (torusCovOp_mk B Z u)]
      exact (congrArg (· v) ((((hsm hZ).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr
        (le_top : (2 : ℕ∞) ≤ ⊤))).differentiableAt (by simp)).hasFDerivAt.clm_apply
          ((hsm hV).differentiableAt (by simp)).hasFDerivAt).fderiv).trans (add_comm _ _)
    refine (show (riemannCurvature k (latticeTorusCov k B) X Y Z (torusMk x) :
        EuclideanSpace ℝ (Fin k)) =
      fderiv ℝ (torusVecLift fun q => torusCovOp k B Z q (Y q)) x (torusVecLift X x) -
        fderiv ℝ (torusVecLift fun q => torusCovOp k B Z q (X q)) x (torusVecLift Y x) -
        fderiv ℝ (torusVecLift Z) x (torusVecLift (VectorField.mlieBracket (𝓡 k) X Y) x) by
      rw [← torusCovOp_mk, ← torusCovOp_mk, ← torusCovOp_mk]; rfl).trans ?_
    rw [h2 hY, h2 hX, hbr ((hX _).mdifferentiableAt inf_ne)
      ((hY _).mdifferentiableAt inf_ne), map_sub, ((hsm hZ).isSymmSndFDerivAt h2le).eq]; abel
  exact ⟨hlc, hR0, latticeTorusCov k B, hlc, fun X Y hX hY p => by simp [hR0 X Y Y hX hY hY p],
    fun p e he => ⟨fun X hX => by simp [ricciQuadratic, fun i => hR0 (e i) X X (he.1 i) hX hX p],
      by simp [scalarCurvatureAt, ricciQuadratic,
        fun i j => hR0 (e i) (e j) (e j) (he.1 i) (he.1 j) (he.1 j) p]⟩⟩

/-- Fundamental half-open parallelotope `B([0, 1)^k)` of `B(ℤ^k)`. -/
noncomputable def torusFundDom (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  B '' {u : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, u.ofLp i ∈ Ico (0 : ℝ) 1}

private lemma volume_torusFundDom (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    volume (torusFundDom k B) = ENNReal.ofReal (latticeCovolume k B) := by
  let e := (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm
  change volume (B.toLinearMap '' _) = .ofReal |LinearMap.det B.toLinearMap|
  rw [Measure.addHaar_image_linearMap,
    show {u : EuclideanSpace ℝ (Fin k) | ∀ i, u.ofLp i ∈ Ico (0 : ℝ) 1} =
      e ⁻¹' Set.pi univ fun _ => Ico (0 : ℝ) 1 by ext; simp [e],
    ← Measure.map_apply e.measurable (.univ_pi fun _ => measurableSet_Ico),
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).map_eq, volume_pi_pi]
  simp [Real.volume_Ico]

/-- Riemannian Haar volume on `LatticeTorus k B`, pushed forward from `B([0, 1)^k)`. -/
noncomputable def latticeTorusVolume (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : Measure (LatticeTorus k B) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (torusFundDom k B)).map torusMk

open Metric in
/-- `latticeTorusVolume k B` is Riemannian with total mass `|det B|` and `1 ≤ Θ` (`k ≥ 1`). -/
theorem latticeTorus_volume_and_covering (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsRiemannianVolume k (LatticeTorus k B) (latticeTorusVolume k B) ∧
      (latticeTorusVolume k B univ).toReal = latticeCovolume k B ∧
      (1 ≤ k → 1 ≤ latticeCoveringDensity k B) := by
  let F := torusFundDom k B
  have hmk : Measurable (torusMk (B := B)) := (continuous_torusMk k B).measurable
  have hfd : MeasurableSet F := B.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr <| by
    rw [show {u : EuclideanSpace ℝ (Fin k) | ∀ i, u.ofLp i ∈ Ico (0 : ℝ) 1} =
      ⋂ i, EuclideanSpace.proj i ⁻¹' Ico 0 1 by ext; simp]
    exact .iInter fun i => measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hun : ∀ x, ∃! z : Fin k → ℤ, x + B (intVec z) ∈ F := fun x => by
    let u := B.symm x; let z₀ : Fin k → ℤ := fun i => -⌊u.ofLp i⌋
    have hm : ∀ z, x + B (intVec z) ∈ F ↔ ∀ i, u.ofLp i + z i ∈ Ico (0 : ℝ) 1 := fun z =>
      ⟨fun ⟨v, hv, he⟩ => by
        rwa [show v = u + intVec z by simpa [u] using congrArg B.symm he] at hv,
       fun hz => ⟨u + intVec z, hz, by simp [u, map_add]⟩⟩
    have hz₀ : ∀ i, u.ofLp i + z₀ i ∈ Ico (0 : ℝ) 1 := fun i => by
      simp only [z₀, Int.cast_neg, mem_Ico]
      exact ⟨by linarith [Int.floor_le (u.ofLp i)], by linarith [Int.lt_floor_add_one (u.ofLp i)]⟩
    refine ⟨z₀, (hm z₀).mpr hz₀, fun z hz => funext fun i => eq_of_sub_eq_zero <|
      Int.abs_lt_one_iff.mp <| by exact_mod_cast (abs_lt.mpr
        ⟨by push_cast; linarith [((hm z).mp hz i).1, (hz₀ i).2],
         by push_cast; linarith [((hm z).mp hz i).2, (hz₀ i).1]⟩ : |((z i - z₀ i : ℤ) : ℝ)| < 1)⟩
  have htsum : ∀ {S}, MeasurableSet S → ∑' z, volume ((· + B (intVec z)) '' S ∩ F) = volume S :=
    fun {S} hS => by
      simp_rw [show ∀ z, volume ((· + B (intVec z)) '' S ∩ F) =
        volume (S ∩ (· + B (intVec z)) ⁻¹' F) from fun _ => by
          rw [← image_inter_preimage, image_add_right, measure_preimage_add_right]]
      rw [← measure_iUnion (fun _ _ h => disjoint_left.mpr fun u h₁ h₂ =>
        h ((hun u).unique h₁.2 h₂.2)) fun _ => hS.inter (measurable_add_const _ hfd)]
      exact congrArg volume (Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
        fun u hu => mem_iUnion.mpr ⟨_, hu, (hun u).exists.choose_spec⟩)
  refine ⟨fun e ⟨x₀, he⟩ s hs hsub => ?_, ?_, fun hk1 => ?_⟩
  · subst he; let U := torusBallChart k B x₀ '' s
    have hUe : U = ball x₀ (latticeSep k B) ∩ torusMk (B := B) ⁻¹' s := Set.ext fun u =>
      ⟨fun ⟨q, hqs, hq⟩ => ⟨hq ▸ (torusChartFun_spec x₀ (hsub hqs)).1, by
        rw [mem_preimage, ← hq]; exact (torusChartFun_spec x₀ (hsub hqs)).2.symm ▸ hqs⟩,
       fun ⟨hb, hus⟩ => ⟨torusMk u, hus, (torusChartFun_props B x₀).2.1 hb⟩⟩
    have hUm : MeasurableSet U := hUe ▸ isOpen_ball.measurableSet.inter (hmk hs)
    have hpart : torusMk (B := B) ⁻¹' s ∩ F = ⋃ z, (· + B (intVec z)) '' U ∩ F := Set.ext fun y =>
      ⟨fun ⟨hys, hyf⟩ => let ⟨z, hz⟩ := Quotient.exact (torusChartFun_spec x₀ (hsub hys)).2.symm
        mem_iUnion.mpr ⟨z, ⟨_, ⟨torusMk y, hys, rfl⟩,
          (add_comm _ _).trans (eq_add_of_sub_eq hz).symm⟩, hyf⟩,
       fun h => let ⟨z, ⟨u, huU, huy⟩, hyf⟩ := mem_iUnion.mp h
        have hmu : torusMk (B := B) y = torusMk u :=
          Quotient.sound ⟨z, by dsimp only at huy; rw [← huy]; abel⟩
        ⟨by change torusMk y ∈ s; rw [hmu]; exact (hUe ▸ huU).2, hyf⟩⟩
    have hdj : Pairwise (Disjoint on fun z => (· + B (intVec z)) '' U ∩ F) := fun z₁ z₂ hne =>
      disjoint_left.mpr fun _ ⟨⟨u₁, h₁, e₁⟩, _⟩ ⟨⟨u₂, h₂, e₂⟩, _⟩ => hne <| by
        dsimp only at e₁ e₂
        have hm : torusMk (B := B) u₁ = torusMk u₂ := Quotient.sound
          ⟨z₂ - z₁, by rw [intVec_sub, map_sub, sub_eq_sub_iff_add_eq_add, e₁, ← e₂, add_comm]⟩
        have hu := ((torusChartFun_props B x₀).2.1 (hUe ▸ h₁).1).symm.trans
          (hm ▸ (torusChartFun_props B x₀).2.1 (hUe ▸ h₂).1)
        exact funext fun i => Int.cast_injective (α := ℝ)
          (congrArg (·.ofLp i) (B.injective (add_left_cancel (hu ▸ e₁.trans e₂.symm))))
    rw [latticeTorusVolume, Measure.map_apply hmk hs, Measure.restrict_apply (hmk hs), hpart,
      measure_iUnion hdj fun _ =>
        ((Homeomorph.addRight _).toMeasurableEquiv.measurableSet_image.mpr hUm).inter hfd,
      htsum hUm, ← setLIntegral_one U]
    refine (setLIntegral_congr_fun hUm fun u _ => ?_).symm
    rw [show (Matrix.of fun i j : Fin k => _) = (1 : Matrix (Fin k) (Fin k) ℝ) by
      ext i j; rw [show mfderiv (𝓡 k) (𝓡 k) (torusBallChart k B x₀).symm u = .id ℝ _ from
        mfderiv_torusMk k B u]; simp only [Matrix.of_apply, Matrix.one_apply]
      change @inner ℝ (EuclideanSpace ℝ (Fin k)) _ (.single i 1) (.single j 1) = _
      simp [EuclideanSpace.inner_single_left, PiLp.single_apply],
      Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  · rw [latticeTorusVolume, Measure.map_apply hmk .univ, preimage_univ, Measure.restrict_apply_univ,
      volume_torusFundDom, ENNReal.toReal_ofReal (latticeCovolume_pos k B).le]
  · let _ : NeZero k := ⟨by omega⟩; have hμ := latticeCoveringRadius_pos k B
    have hle := ((measure_mono (t := ⋃ z, (· + B (intVec z)) ''
        closedBall 0 (latticeCoveringRadius k B) ∩ F) fun w hw => by
      obtain ⟨z, hz⟩ := latticeDist_attained B w
      refine mem_iUnion.mpr ⟨z, ⟨w - B (intVec z), ?_, sub_add_cancel _ _⟩, hw⟩
      rw [mem_closedBall, dist_zero_right, hz]
      exact le_csSup (latticeCoveringRadius_bddAbove B) ⟨w, rfl⟩).trans
      (measure_iUnion_le _)).trans_eq (htsum isClosed_closedBall.measurableSet)
    rw [volume_torusFundDom, euclidean_volume_closedBall_eq k hk1 0 hμ.le] at hle
    exact (one_le_div (latticeCovolume_pos k B)).mpr ((ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (unitBallVolume_pos k).le (pow_nonneg hμ.le k))).mp hle)

/-! #### Orthogonal lattice `L ℤ^k` and permutohedral dual root lattice `c A_k^*` -/

/-- Orthogonal cubic lattice automorphism `u ↦ L • u` on `ℝ^k` (`L > 0`). -/
noncomputable def orthoLattice (k : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (Units.mk0 L (ne_of_gt hL.out)) • ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))

/-- Exact covolume `L^k` and covering radius `√k L / 2` of the orthogonal lattice `L ℤ^k`. -/
theorem orthoLattice_invariants (k : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    latticeCovolume k (orthoLattice k L) = L ^ k ∧
      latticeCoveringRadius k (orthoLattice k L) = Real.sqrt k * L / 2 := by
  have hL0 : 0 < L := hL.out
  have hrhs : (√k * L / 2) ^ 2 = ∑ _ : Fin k, (L / 2) ^ 2 := by
    simp [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  refine ⟨?_, le_antisymm (csSup_le ⟨_, 0, rfl⟩ ?_) ?_⟩
  · rw [latticeCovolume, show (orthoLattice k L).toLinearMap = L • .id by ext; rfl,
      LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one,
      abs_of_pos (pow_pos hL0 k)]
  · rintro _ ⟨x, rfl⟩
    refine (latticeDist_le (orthoLattice k L) x fun i => ⌊x.ofLp i / L + 1 / 2⌋).trans
      (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [← euc_sum_sq, hrhs]; refine Finset.sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x.ofLp i / L + 1 / 2)) hL0.le
    have h2 := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x.ofLp i / L + 1 / 2)).le hL0.le
    rw [add_mul, div_mul_cancel₀ _ hL0.ne'] at h1 h2
    change (x.ofLp i - L * ⌊x.ofLp i / L + 1 / 2⌋) ^ 2 ≤ (L / 2) ^ 2; nlinarith
  · let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun _ => L / 2
    obtain ⟨z, hz⟩ := latticeDist_attained (orthoLattice k L) x
    refine le_trans (show _ ≤ latticeDist k (orthoLattice k L) x from hz ▸
      (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2)
      (le_csSup (latticeCoveringRadius_bddAbove (orthoLattice k L)) ⟨x, rfl⟩)
    rw [← euc_sum_sq, hrhs]; refine Finset.sum_le_sum fun i _ => ?_
    have hr : (1 : ℝ) ≤ |1 - 2 * (z i : ℝ)| := by
      exact_mod_cast (Int.one_le_abs (by omega) : 1 ≤ |1 - 2 * z i|)
    change (L / 2) ^ 2 ≤ (L / 2 - L * z i) ^ 2
    rw [show L / 2 - L * z i = L / 2 * (1 - 2 * z i) by ring, mul_pow, ← sq_abs (1 - 2 * _)]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)

/-! #### Permutohedral dual root lattice `A_k^*` via Helmert isometry -/

/-- Helmert orthonormal basis vector in `{w ∈ ℝ^{k+1} : ∑ w_i = 0}`. -/
noncomputable def helmertVec (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  let d := Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
  WithLp.toLp 2 fun i =>
    if i.1 ≤ j.1 then 1 / d else if i.1 = j.1 + 1 then -((j.1 : ℝ) + 1) / d else 0

open Finset in
private lemma helmert_sum_map {k : ℕ} (f : ℝ → ℝ) (hf0 : f 0 = 0) (j : Fin k) :
    ∑ i, f ((helmertVec k j).ofLp i) =
      (j.1 + 1) * f (1 / √((j.1 + 1) * (j.1 + 2))) + f (-(j.1 + 1) / √((j.1 + 1) * (j.1 + 2))) := by
  let d := √(((j.1 : ℝ) + 1) * (j.1 + 2))
  rw [← sum_filter_add_sum_filter_not univ (· ≤ j.castSucc),
    sum_congr rfl (g := fun _ => f (1 / d)) fun i hi => by
      have h1 : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp (mem_filter.mp hi).2
      simp [helmertVec, h1, d],
    sum_const, show univ.filter (· ≤ j.castSucc) = Finset.Iic j.castSucc by ext; simp, Fin.card_Iic,
    Fin.val_castSucc, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    sum_eq_single (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (k + 1)) (fun i hi hne => by
      have h1 : ¬i.1 ≤ j.1 := Fin.le_iff_val_le_val.not.mp (mem_filter.mp hi).2
      simp [helmertVec, h1, show i.1 ≠ j.1 + 1 from fun h => hne (Fin.ext h), hf0])
      fun h => (h (by simp [Fin.le_iff_val_le_val])).elim]
  simp [helmertVec, show ¬j.1 + 1 ≤ j.1 by omega, d]

private lemma helmertVec_sum {k : ℕ} (j : Fin k) : ∑ i, (helmertVec k j).ofLp i = 0 := by
  simpa using (helmert_sum_map id rfl j).trans (by dsimp; ring)

private lemma helmertVec_orthonormal {k : ℕ} (j₁ j₂ : Fin k) :
    @inner ℝ _ _ (helmertVec k j₁) (helmertVec k j₂) = if j₁ = j₂ then 1 else 0 := by
  have hlt : ∀ {a b : Fin k}, a.1 < b.1 → @inner ℝ _ _ (helmertVec k a) (helmertVec k b) = 0 :=
    fun {a b} _ => by
      rw [show @inner ℝ _ _ (helmertVec k a) (helmertVec k b) = ∑ i, (helmertVec k a).ofLp i *
          (1 / √(((b.1 : ℝ) + 1) * (b.1 + 2))) from Finset.sum_congr rfl fun i _ => by
        by_cases h : i.1 ≤ a.1 + 1
        · simp [helmertVec, show i.1 ≤ b.1 by omega, mul_comm]
        · simp [helmertVec, show ¬i.1 ≤ a.1 by omega, show i.1 ≠ a.1 + 1 by omega],
        ← Finset.sum_mul, helmertVec_sum, zero_mul]
  rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
  · exact if_neg (Fin.ne_of_val_ne h.ne) ▸ hlt h
  · obtain rfl := Fin.ext h
    have hd : √(((j₁.1 : ℝ) + 1) * (j₁.1 + 2)) ^ 2 = (j₁.1 + 1) * (j₁.1 + 2) :=
      Real.sq_sqrt (by positivity)
    have : √(((j₁.1 : ℝ) + 1) * (j₁.1 + 2)) ^ 2 ≠ 0 := hd ▸ by positivity
    simp only [if_true, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← sq]
    rw [helmert_sum_map (· ^ 2) (by norm_num) j₁, div_pow, div_pow]; field_simp; rw [hd]; ring
  · rw [if_neg (Fin.ne_of_val_ne h.ne'), real_inner_comm]; exact hlt h

/-- Helmert linear isometric embedding `ℝ^k →ₗ[ℝ] ℝ^{k+1}` onto `{w : ∑ w_i = 0}`. -/
noncomputable def helmertEmb (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  ∑ j : Fin k, (EuclideanSpace.proj j).toLinearMap.smulRight (helmertVec k j)

/-- Orthogonal projection `ℝ^{k+1} →ₗ[ℝ] ℝ^k` adjoint to `helmertEmb`. -/
noncomputable def helmertPrj (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (innerSL ℝ (helmertVec k j)).toLinearMap)

private lemma helmertEmb_inner {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    @inner ℝ _ _ (helmertEmb k u) (helmertEmb k v) = @inner ℝ _ _ u v := by
  simp only [helmertEmb, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial]
  simp_rw [helmertVec_orthonormal]; simp [PiLp.inner_apply]

private lemma helmertEmb_sum {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    ∑ i, (helmertEmb k u).ofLp i = 0 := by
  simp_rw [show ∀ i, (helmertEmb k u).ofLp i = ∑ j, u.ofLp j * (helmertVec k j).ofLp i from
    fun i => by change EuclideanSpace.proj i _ = _; simp [helmertEmb, map_sum]]
  rw [Finset.sum_comm]; simp [← Finset.mul_sum, helmertVec_sum]

open Finset in
private lemma helmertEmb_prj {k : ℕ} {w : EuclideanSpace ℝ (Fin (k + 1))}
    (hw : ∑ i, w.ofLp i = 0) : helmertEmb k (helmertPrj k w) = w := by
  let ones : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun _ => (√((k : ℝ) + 1))⁻¹
  let b : Fin (k + 1) → _ := Fin.lastCases ones (helmertVec k)
  have ho : ∀ u : EuclideanSpace ℝ (Fin (k + 1)), ∑ i, u.ofLp i = 0 → @inner ℝ _ _ ones u = 0 :=
    fun u hu => by simp [ones, PiLp.inner_apply, ← sum_mul, hu]
  have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr fun a c => by
    refine Fin.lastCases ?_ (fun j₁ => ?_) a <;> refine Fin.lastCases ?_ (fun j₂ => ?_) c
    · have hkp : (0 : ℝ) < k + 1 := by positivity
      simp only [if_true, b, Fin.lastCases_last, ones, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [← mul_inv, Real.mul_self_sqrt hkp.le, mul_inv_cancel₀ hkp.ne']
    · simpa [b, (Fin.castSucc_ne_last j₂).symm] using ho _ (helmertVec_sum j₂)
    · simpa [b, Fin.castSucc_ne_last j₁, real_inner_comm] using ho _ (helmertVec_sum j₁)
    · simp [b, Fin.castSucc_inj, helmertVec_orthonormal]
  have hs := (OrthonormalBasis.mk hon (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]).ge).sum_repr' w
  rw [Fin.sum_univ_castSucc] at hs
  simpa [OrthonormalBasis.coe_mk, b, Fin.lastCases_last, ho w hw, helmertEmb, helmertPrj] using hs

/-- Orthogonal projection of `ℝ^{k+1}` onto `{w : ∑ w_i = 0}`. -/
noncomputable def permProjH (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun i => v.ofLp i - (∑ l, v.ofLp l) / ((k : ℝ) + 1)

/-- Generator of `A_k^*` in `{w ∈ ℝ^{k+1} : ∑ w_i = 0}`. -/
noncomputable def permGen (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  permProjH k (.single j.castSucc 1)

private lemma permGen_apply {k : ℕ} (j : Fin k) (i : Fin (k + 1)) :
    (permGen k j).ofLp i = (if i = j.castSucc then (1 : ℝ) else 0) - 1 / (k + 1) := by
  simp [permGen, permProjH, PiLp.single_apply]

/-- Forward linear map of `permutohedralLattice k c`. -/
noncomputable def permFwdLM (k : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  c • (helmertPrj k).comp (∑ j, (EuclideanSpace.proj j).toLinearMap.smulRight (permGen k j))

/-- Simple root vector `e_j - e_k` in `{w ∈ ℝ^{k+1} : ∑ w_i = 0}`. -/
noncomputable def permDual (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  .single j.castSucc 1 - .single (Fin.last k) 1

/-- Inverse linear map of `permutohedralLattice k c`. -/
noncomputable def permInvLM (k : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  c⁻¹ • (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (innerSL ℝ (permDual k j)).toLinearMap.comp (helmertEmb k))

open Finset in
private lemma permFwd_emb {k : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    helmertEmb k (permFwdLM k c u) = c • ∑ j, u.ofLp j • permGen k j := by
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [permFwdLM, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, map_smul]
  refine congrArg (c • ·) (helmertEmb_prj ?_)
  simp_rw [show ∀ i, (∑ j : Fin k, (EuclideanSpace.proj j u) • permGen k j).ofLp i =
    ∑ j, u.ofLp j * (permGen k j).ofLp i from fun i => by
      change EuclideanSpace.proj i (∑ j, _) = _; rw [map_sum]; rfl]
  rw [sum_comm]; refine sum_eq_zero fun _ _ => by
    rw [← mul_sum]; refine mul_eq_zero_of_right _ ?_
    simp only [permGen_apply, sum_sub_distrib, sum_ite_eq', Finset.mem_univ, if_true, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp; ring

lemma permInv_cancel {k : ℕ} {c : ℝ} (hc : 0 < c) :
    (permFwdLM k c).comp (permInvLM k c) = .id ∧ (permInvLM k c).comp (permFwdLM k c) = .id := by
  have hl : (permInvLM k c).comp (permFwdLM k c) = .id := LinearMap.ext fun u => by
    have hd : ∀ a b, @inner ℝ _ _ (permDual k a) (permGen k b) = if a = b then 1 else 0 :=
      fun a b => by
        simp only [permDual, inner_sub_left, EuclideanSpace.inner_single_left, permGen_apply,
          Fin.castSucc_inj, if_neg (Fin.castSucc_ne_last b).symm]
        by_cases h : a = b <;> simp [h]
    ext j; simp [permInvLM, permFwd_emb, inner_smul_right, inner_sum, hd, hc.ne']
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  exact ⟨(LinearMap.toMatrix b b).injective <| by
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_id, mul_eq_one_comm,
      ← LinearMap.toMatrix_comp b b b, hl, LinearMap.toMatrix_id], hl⟩

/-- Scaled permutohedral dual root lattice `c A_k^*` on `ℝ^k` (`c > 0`) via Helmert isometry. -/
noncomputable def permutohedralLattice (k : ℕ) (c : ℝ) [hc : Fact (0 < c)] :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap (permFwdLM k c) (permInvLM k c)
    (permInv_cancel hc.out).1 (permInv_cancel hc.out).2)

private noncomputable def sawtooth (s : ℝ) : ℝ := s - (⌊s + 1 / 2⌋ : ℝ)

open Finset intervalIntegral in
/-- Exact covolume `c^k / √(k + 1)` and covering radius `c √(k(k + 2)/(12(k + 1)))` of `c A_k^*`. -/
theorem permutohedralLattice_invariants (k : ℕ) [hk : NeZero k] (c : ℝ) [hc : Fact (0 < c)] :
    latticeCovolume k (permutohedralLattice k c) = c ^ k / Real.sqrt ((k : ℝ) + 1) ∧
      latticeCoveringRadius k (permutohedralLattice k c) =
        c * Real.sqrt ((k : ℝ) * ((k : ℝ) + 2) / (12 * ((k : ℝ) + 1))) := by
  have hc0 : 0 < c := hc.out; let K : ℝ := k + 1
  have hkp : 0 < K := by have := hk.out; positivity
  have hnorm : ∀ u, ‖helmertEmb k u‖ = ‖u‖ := fun u => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner u, helmertEmb_inner]
  have hpj_lat : ∀ m : Fin (k + 1) → ℤ, helmertEmb k (permutohedralLattice k c
      (intVec fun j => m j.castSucc - m (Fin.last k))) = c • permProjH k (intVec m) := fun m => by
    change helmertEmb k (permFwdLM k c _) = _; rw [permFwd_emb]; refine congrArg (c • ·) ?_
    have hs : ∑ j : Fin k, ((m j.castSucc : ℝ) - m (Fin.last k)) =
        (∑ l, (m l : ℝ)) - K * m (Fin.last k) := by
      rw [Fin.sum_univ_castSucc, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp [K]; ring
    ext i; change EuclideanSpace.proj i _ = _; simp only [map_sum, map_smul, smul_eq_mul]
    change ∑ j : Fin k, ((m j.castSucc - m (Fin.last k) : ℤ) : ℝ) * (permGen k j).ofLp i = _
    simp_rw [Int.cast_sub, permGen_apply, mul_sub, sum_sub_distrib, ← sum_mul, hs]
    dsimp only [permProjH, intVec, K]; refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [if_neg (Fin.castSucc_ne_last _).symm, mul_zero, sum_const_zero]; field_simp; ring
    · simp only [Fin.castSucc_inj, mul_ite, mul_one, mul_zero, sum_ite_eq, Finset.mem_univ, if_true]
      field_simp; ring
  refine ⟨?_, le_antisymm (csSup_le ⟨_, 0, rfl⟩ ?_) ?_⟩
  · unfold latticeCovolume; let b := EuclideanSpace.basisFun (Fin k) ℝ
    let M := LinearMap.toMatrix b.toBasis b.toBasis (permFwdLM k 1)
    have hb : ∀ a, ∑ l, (b a).ofLp l • permGen k l = permGen k a := fun a => by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    have hgram : M.transpose * M = .of fun i j => (if i = j then (1 : ℝ) else 0) - 1 / K := by
      ext i j
      rw [show (M.transpose * M) i j = @inner ℝ _ _ (permFwdLM k 1 (b i)) (permFwdLM k 1 (b j)) by
          simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm, show ∀ a l,
            M l a = (permFwdLM k 1 (b a)).ofLp l from fun a l => by
              simpa [M, b, EuclideanSpace.basisFun_repr] using
                LinearMap.toMatrix_apply b.toBasis b.toBasis (permFwdLM k 1) l a],
        ← helmertEmb_inner, permFwd_emb, permFwd_emb, one_smul, one_smul, hb, hb]
      simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        permGen_apply]; rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_inj, if_neg (Fin.castSucc_ne_last _).symm, sub_mul, mul_sub,
        sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq',
        Finset.mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [K]
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> field_simp <;> ring
    let A : Matrix (Fin k) (Fin k) ℝ := .of fun i j => (if i = j then 1 else 0) + 1
    have hprod : M.transpose * M * A = 1 := by
      rw [hgram]; ext i j
      simp only [A, K, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_add,
        sum_add_distrib, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, sum_ite_eq',
        Finset.mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    have hdA : A.det = K := by
      let u : Matrix (Fin 1) (Fin k) ℝ := .of fun _ _ => 1
      let v : Matrix (Fin k) (Fin 1) ℝ := .of fun _ _ => 1
      have h1 := Matrix.det_mul (.fromBlocks 1 0 (-v) 1) (.fromBlocks 1 (-u) v 1)
      have h2 := Matrix.det_mul (.fromBlocks 1 u 0 1) (.fromBlocks 1 (-u) v 1)
      simp only [Matrix.fromBlocks_multiply, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.mul_one, Matrix.one_mul,
        Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add,
        neg_add_cancel, Matrix.one_apply_eq, one_mul, mul_one, Matrix.det_unique] at h1 h2
      rw [show A = v * u + 1 by ext; simp [A, Matrix.one_apply, Matrix.mul_apply, u, v, add_comm],
        h1, ← h2]; simp [K, Matrix.mul_apply, u, v, add_comm]
    have hd := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← sq, hdA, Matrix.det_one] at hd
    rw [show (permutohedralLattice k c).toLinearMap = c • permFwdLM k 1 by
        ext; simp [permutohedralLattice, permFwdLM], LinearMap.det_smul, finrank_euclideanSpace_fin,
      ← LinearMap.det_toMatrix b.toBasis, abs_mul, abs_of_pos (pow_pos hc0 k),
      ← Real.sqrt_sq_eq_abs, (eq_div_iff hkp.ne').mpr hd, Real.sqrt_div zero_le_one, Real.sqrt_one,
      mul_one_div]
  · rintro _ ⟨x, rfl⟩
    have hsint : ∀ {f : ℝ → ℝ}, Measurable f → ∀ a b,
        IntervalIntegrable (fun t => sawtooth (f t) ^ 2) volume a b := fun {f} hf a b =>
      have hm : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable' fun _ => by
        simpa only [Int.preimage_floor_singleton] using measurableSet_Ico
      (intervalIntegrable_const (c := (1 / 4 : ℝ))).mono_fun' ((hf.sub (measurable_from_top.comp
        (hm.comp (hf.add_const _)))).pow_const 2).aestronglyMeasurable <| Eventually.of_forall
        fun t => by dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _), sawtooth]; nlinarith
          [Int.floor_le (f t + 1 / 2), Int.lt_floor_add_one (f t + 1 / 2)]
    have hper : Periodic (fun t => sawtooth t ^ 2) 1 := fun s => by
      simp only [sawtooth, show s + 1 + 1 / 2 = s + 1 / 2 + 1 by ring, Int.floor_add_one,
        Int.cast_add, Int.cast_one]; ring
    have hsh : ∀ a : ℝ, ∫ t in (0 : ℝ)..1, sawtooth (t + a) ^ 2 = 1 / 12 := fun a => by
      rw [integral_comp_add_right (fun t => sawtooth t ^ 2) a, zero_add, add_comm 1 a,
        hper.intervalIntegral_add_eq a (-1 / 2), show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        integral_congr_ae (g := (· ^ 2)) (ae_of_all _ fun t ht => by
          rw [uIoc_of_le (by norm_num)] at ht; rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · norm_num [sawtooth, Int.floor_one]
          · rw [sawtooth, (Int.floor_eq_iff.mpr ⟨by simp; linarith [ht.1], by simp; linarith⟩ :
              ⌊t + 1 / 2⌋ = 0)]; simp),
        integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t ^ 3 / 3)
          (fun t _ => by simpa using (hasDerivAt_pow 3 t).div_const 3)
          ((continuous_pow 2).intervalIntegrable _ _)]; norm_num
    have hnat : ∫ t in (0 : ℝ)..1, sawtooth (((k + 1 : ℕ) : ℝ) * t) ^ 2 = 1 / 12 := by
      rw [integral_comp_mul_left (fun t => sawtooth t ^ 2) (by positivity), mul_zero, mul_one,
        smul_eq_mul, ← Nat.cast_zero, ← sum_integral_adjacent_intervals fun j _ =>
          hsint (f := fun t => t) measurable_id j (j + 1 : ℕ)]
      have hj : ∀ j : ℕ, ∫ t in (j : ℝ)..(j : ℝ) + 1, sawtooth t ^ 2 = 1 / 12 := fun j => by
        simpa [hper.intervalIntegral_add_eq (j : ℝ) 0] using hsh 0
      simp only [Nat.cast_add, Nat.cast_one, hj, sum_const, card_range, nsmul_eq_mul]; field_simp
    let w := c⁻¹ • helmertEmb k x
    have hws : ∑ i, w.ofLp i = 0 := by simp [w, ← mul_sum, helmertEmb_sum]
    let C := (k : ℝ) * (k + 2) / (12 * K)
    let Φ : ℝ → ℝ := fun t => (∑ i, sawtooth (t + w.ofLp i) ^ 2) -
      sawtooth (((k + 1 : ℕ) : ℝ) * t) ^ 2 / K
    have hΦ1 : IntervalIntegrable (fun t => ∑ i, sawtooth (t + w.ofLp i) ^ 2) volume 0 1 :=
      univ.induction_on (by simp) fun a s ha ih => by
        simpa only [sum_insert ha] using
          (hsint (f := (· + w.ofLp a)) (measurable_id.add_const _) 0 1).add ih
    have hΦ2 : IntervalIntegrable (fun t => sawtooth (((k + 1 : ℕ) : ℝ) * t) ^ 2 / K) volume 0 1 :=
      (hsint (measurable_const.mul measurable_id) 0 1).div_const _
    have hΦv : ∫ t in (0 : ℝ)..1, Φ t = C := by
      simp only [Φ, C, K, integral_sub hΦ1 hΦ2, integral_finsetSum fun i _ =>
        hsint (f := (· + w.ofLp i)) (measurable_id.add_const _) 0 1,
        intervalIntegral.integral_div, hsh, hnat, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]; push_cast; field_simp; ring
    have ⟨t₀, ht₀⟩ : ∃ t₀, Φ t₀ ≤ C := by
      by_contra h; have hlt : ∀ t, 0 < Φ t - C := fun t => sub_pos.mpr (not_le.mp fun p => h ⟨t, p⟩)
      have hae := (ae_restrict_iff' measurableSet_Ioc).mp <| (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun t => (hlt t).le) ((hΦ1.sub hΦ2).sub intervalIntegrable_const).1).mp <| by
          rw [← integral_of_le zero_le_one, integral_sub (hΦ1.sub hΦ2) intervalIntegrable_const,
            hΦv]; simp
      have hf : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioc (0 : ℝ) 1 :=
        hae.mono fun t h0 ht => (hlt t).ne' (h0 ht)
      have h0 := ae_iff.mp hf; simp only [Classical.not_not] at h0
      change volume (Ioc (0 : ℝ) 1) = 0 at h0; rw [Real.volume_Ioc] at h0; norm_num at h0
    let m : Fin (k + 1) → ℤ := fun i => ⌊t₀ + w.ofLp i + 1 / 2⌋
    refine (latticeDist_le (permutohedralLattice k c) x
      (fun j => m j.castSucc - m (Fin.last k))).trans ?_
    rw [← hnorm, map_sub, hpj_lat m, show helmertEmb k x - c • permProjH k (intVec m) =
        c • (w - permProjH k (intVec m)) by simp [w, smul_sub, smul_smul, hc0.ne'],
      norm_smul, Real.norm_of_nonneg hc0.le]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt (le_trans ?_ ht₀)
    let u : Fin (k + 1) → ℝ := fun i => sawtooth (t₀ + w.ofLp i); let S := ∑ i, u i
    have hS : S = ((k + 1 : ℕ) : ℝ) * t₀ - ((∑ l, m l : ℤ) : ℝ) := by
      simp [S, u, sawtooth, m, sum_sub_distrib, sum_add_distrib, hws]
    have hpyth : ‖w - permProjH k (intVec m)‖ ^ 2 = (∑ i, u i ^ 2) - S ^ 2 / K := by
      rw [← euc_sum_sq]; simp_rw [show ∀ i, (w - permProjH k (intVec m)).ofLp i = u i - S / K from
        fun i => by simp only [PiLp.sub_apply, permProjH, intVec, u, sawtooth, m, hS, K,
          Nat.cast_add, Nat.cast_one, Int.cast_sum]; field_simp; ring, sub_sq,
        mul_right_comm (2 : ℝ) (u _)]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, S, K]; push_cast; field_simp; ring
    rw [hpyth]; refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hkp.le) _
    set s := ((k + 1 : ℕ) : ℝ) * t₀; set n : ℤ := ∑ l, m l; set q := ⌊s + 1 / 2⌋
    rw [hS]; change (s - q) ^ 2 ≤ (s - n) ^ 2
    rcases eq_or_ne n q with he | hne; · rw [he]
    have hd : (1 : ℝ) ≤ |(n : ℝ) - q| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have ha : |s - q| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith [Int.floor_le (s + 1 / 2)], by linarith [Int.lt_floor_add_one (s + 1 / 2)]⟩
    nlinarith [sq_abs ((n : ℝ) - q), abs_mul (s - q) ((n : ℝ) - q),
      le_abs_self ((s - q) * ((n : ℝ) - q)), abs_nonneg ((n : ℝ) - q),
      mul_le_mul_of_nonneg_right ha (abs_nonneg ((n : ℝ) - q))]
  · have ⟨hsi, hsq⟩ : (∑ i : Fin (k + 1), (i.1 : ℝ) = k * K / 2) ∧
        ∑ i : Fin (k + 1), (i.1 : ℝ) ^ 2 = k * K * (2 * k + 1) / 6 := by
      simp only [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)),
        Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) ^ 2), K]; clear * -
      induction k with
      | zero => simp
      | succ d ih => simp only [sum_range_succ, ih.1, ih.2]; push_cast; constructor <;> ring
    let h : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun i => (2 * (i.1 : ℝ) - k) / (2 * K)
    have hhs : ∑ i, h.ofLp i = 0 := by
      simp only [h, ← sum_div, sum_sub_distrib, ← mul_sum, hsi, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, K]; push_cast; field_simp; ring
    have hhn : ‖h‖ ^ 2 = (k : ℝ) * (k + 2) / (12 * K) := by
      rw [← euc_sum_sq]; simp_rw [show ∀ i, h.ofLp i ^ 2 =
        (4 * (i.1 : ℝ) ^ 2 - 4 * k * i.1 + (k : ℝ) ^ 2) / (4 * K ^ 2) from fun _ => by
          dsimp [h]; rw [div_pow]; ring, ← sum_div, sum_add_distrib, sum_sub_distrib,
        mul_assoc (4 : ℝ) k, ← mul_sum, hsq, hsi, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]; dsimp only [K]; push_cast; field_simp; ring
    let x₀ := c • helmertPrj k h
    obtain ⟨z, hz⟩ := latticeDist_attained (permutohedralLattice k c) x₀
    refine le_trans (show _ ≤ latticeDist k (permutohedralLattice k c) x₀ from ?_)
      (le_csSup (latticeCoveringRadius_bddAbove (permutohedralLattice k c)) ⟨x₀, rfl⟩)
    let m : Fin (k + 1) → ℤ := Fin.lastCases 0 z
    rw [← hz, ← hnorm, map_sub, map_smul, helmertEmb_prj hhs,
      show helmertEmb k (permutohedralLattice k c (intVec z)) = c • permProjH k (intVec m) by
        simpa [m] using hpj_lat m, ← smul_sub, norm_smul, Real.norm_of_nonneg hc0.le, ← hhn,
      Real.sqrt_sq (norm_nonneg h)]
    refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 hc0.le
    let q : ℤ := (∑ i, m i) / (k + 1); let r := ((∑ i, m i) % ((k : ℤ) + 1)).toNat
    have hr : r ≤ k := by have := Int.emod_lt_of_pos (∑ i, m i) (by omega : (0 : ℤ) < k + 1); omega
    let n : Fin (k + 1) → ℤ := fun i => m i - q
    have hpj : ∀ i, (permProjH k (intVec m)).ofLp i = n i - r / K := fun i => by
      have hqr : (∑ l, m l : ℤ) = (k + 1) * q + r := by
        linarith [Int.mul_ediv_add_emod (∑ l, m l) (k + 1),
          Int.toNat_of_nonneg (Int.emod_nonneg (∑ l, m l) (by omega : ((k : ℤ) + 1) ≠ 0))]
      have hSm : ∑ l, (m l : ℝ) = K * q + r := by dsimp [K]; exact_mod_cast hqr
      simp only [permProjH, intVec, hSm, n, Int.cast_sub]; change _ - _ / K = _; field_simp; ring
    let g : Fin (k + 1) → ℝ := fun i => K * ((n i : ℝ) ^ 2 - n i) + 2 * (k - r + 1 / 2 - i.1) * n i
    have hexp : K * (‖h - permProjH k (intVec m)‖ ^ 2 - ‖h‖ ^ 2) = (∑ i, g i) + r ^ 2 := by
      rw [← euc_sum_sq, ← euc_sum_sq, ← sum_sub_distrib, mul_sum]
      simp_rw [PiLp.sub_apply, hpj, show ∀ i, K * ((h.ofLp i - (n i - r / K)) ^ 2 - h.ofLp i ^ 2) =
        g i + r ^ 2 / K + 2 * r * h.ofLp i from fun i => by
          rw [show (h.ofLp i - (n i - r / K)) ^ 2 - h.ofLp i ^ 2 = (n i - r / K) ^ 2 -
            2 * h.ofLp i * n i + 2 * r / K * h.ofLp i by ring, show 2 * h.ofLp i =
            (2 * i.1 - k) / K by dsimp [h]; field_simp]; dsimp only [g]; field_simp; ring]
      simp only [sum_add_distrib, ← mul_sum, hhs, mul_zero, add_zero, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]; change _ + ((k + 1 : ℕ) : ℝ) * _ = _
      rw [show ((k + 1 : ℕ) : ℝ) = K by simp [K]]; field_simp
    have hpt : ∀ i : Fin (k + 1),
        (if k + 1 - r ≤ i.1 then 2 * ((k : ℝ) - r + 1 / 2 - i.1) else 0) ≤ g i := fun i => by
      let ci := 2 * ((k : ℝ) - r + 1 / 2 - i.1)
      have ⟨hlo, hhi⟩ : -(2 * (k : ℝ) + 1) ≤ ci ∧ ci ≤ 2 * k + 1 :=
        ⟨by dsimp [ci]; linarith [show (i.1 : ℝ) ≤ k by exact_mod_cast Nat.lt_succ_iff.mp i.2,
          show (r : ℝ) ≤ k by exact_mod_cast hr],
         by dsimp [ci]; linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) r]⟩
      have hm : min 0 ci ≤ g i := by
        by_cases h0 : n i = 0; · simp [g, h0]
        by_cases h1 : n i = 1; · simp [g, ci, h1]
        rcases lt_or_gt_of_ne h0 with _ | _
        · have hni : (n i : ℝ) ≤ -1 := by exact_mod_cast (by omega : n i ≤ -1)
          refine (min_le_left _ _).trans ?_; change 0 ≤ ((k : ℝ) + 1) * _ + ci * _
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hneg : ((k : ℝ) + 1) * (n i - 1) + ci ≤ 0 := by nlinarith only [hni, hhi, hk0]
          have := mul_nonneg_of_nonpos_of_nonpos (by linarith : (n i : ℝ) ≤ 0) hneg
          linarith only [this]
        · have hni : (2 : ℝ) ≤ n i := by exact_mod_cast (by omega : 2 ≤ n i)
          refine (min_le_right _ _).trans ?_; change ci ≤ ((k : ℝ) + 1) * _ + ci * _
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hpos : 0 ≤ ((k : ℝ) + 1) * n i + ci := by nlinarith only [hni, hlo, hk0]
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ n i - 1) hpos
          linarith only [this]
      split_ifs with hi
      · have : (k : ℝ) + 1 - r ≤ i.1 := by exact_mod_cast (by omega : (k : ℤ) + 1 - r ≤ i.1)
        rwa [min_eq_right (by dsimp [ci]; linarith)] at hm
      · have : (i.1 : ℝ) ≤ k - r := by exact_mod_cast (by omega : (i.1 : ℤ) ≤ k - r)
        rwa [min_eq_left (by dsimp [ci]; linarith)] at hm
    have htail : ∑ i : Fin (k + 1),
        (if k + 1 - r ≤ i.1 then 2 * ((k : ℝ) - r + 1 / 2 - i.1) else 0) = -(r : ℝ) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          if k + 1 - r ≤ i then 2 * ((k : ℝ) - r + 1 / 2 - i) else 0),
        ← sum_range_add_sum_Ico _ (Nat.sub_le (k + 1) r),
        sum_eq_zero fun j hj => if_neg (not_le.mpr (mem_range.mp hj)), zero_add,
        sum_Ico_eq_sum_range, show k + 1 - (k + 1 - r) = r by omega,
        sum_congr rfl (g := fun x : ℕ => -(2 * (x : ℝ) + 1)) fun x _ => by
          rw [if_pos (Nat.le_add_right _ _), Nat.cast_add, Nat.cast_sub (by omega : r ≤ k + 1),
            Nat.cast_add, Nat.cast_one]; ring]
      clear * -; induction r with
      | zero => simp
      | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
    exact le_of_sub_nonneg <| nonneg_of_mul_nonneg_right
      (by linarith [hexp, htail ▸ sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i]) hkp

/-! ### Section 4: Riemannian products `RiemProd M₁ M₂` -/

/-- Direct-sum map on Euclidean spaces. -/
noncomputable def eucJoin (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    EuclideanSpace ℝ (Fin (a + b)) := WithLp.toLp 2 (Fin.addCases u.1.ofLp u.2.ofLp)

/-- First Euclidean block projection. -/
noncomputable def eucFst (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    EuclideanSpace ℝ (Fin a) := WithLp.toLp 2 fun i => w.ofLp (Fin.castAdd b i)

/-- Second Euclidean block projection. -/
noncomputable def eucSnd (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 fun j => w.ofLp (Fin.natAdd a j)

lemma eucJoin_split (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    eucJoin a b (eucFst a b w, eucSnd a b w) = w := by
  ext k; cases k using Fin.addCases <;> simp [eucJoin, eucFst, eucSnd]

lemma eucFst_join (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucFst a b (eucJoin a b u) = u.1 := by ext; simp [eucFst, eucJoin]

lemma eucSnd_join (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucSnd a b (eucJoin a b u) = u.2 := by ext; simp [eucSnd, eucJoin]

lemma eucJoin_add (a b : ℕ) (u v : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucJoin a b (u + v) = eucJoin a b u + eucJoin a b v := by
  ext k; cases k using Fin.addCases <;> simp [eucJoin]

lemma eucJoin_smul (a b : ℕ) (c : ℝ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucJoin a b (c • u) = c • eucJoin a b u := by
  ext k; cases k using Fin.addCases <;> simp [eucJoin]

/-- Direct-sum continuous linear equivalence. -/
noncomputable def eucJoinCLE (a b : ℕ) :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b)) :=
  LinearEquiv.toContinuousLinearEquiv
    ⟨⟨⟨eucJoin a b, eucJoin_add a b⟩, eucJoin_smul a b⟩, fun w => (eucFst a b w, eucSnd a b w),
      fun u => Prod.ext (eucFst_join a b u) (eucSnd_join a b u), eucJoin_split a b⟩

/-- First Euclidean projection CLM. -/
noncomputable def eucFstCLM (a b : ℕ) : EuclideanSpace ℝ (Fin (a + b)) →L[ℝ]
    EuclideanSpace ℝ (Fin a) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (eucJoinCLE a b).symm.toContinuousLinearMap

/-- Second Euclidean projection CLM. -/
noncomputable def eucSndCLM (a b : ℕ) : EuclideanSpace ℝ (Fin (a + b)) →L[ℝ]
    EuclideanSpace ℝ (Fin b) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (eucJoinCLE a b).symm.toContinuousLinearMap

private abbrev rp_E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev rp_T (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :=
  TangentSpace (𝓡 n) x
private noncomputable abbrev rp_tr (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (p : M) :=
  trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p
private noncomputable abbrev rp_e {k : ℕ} (i : Fin k) : rp_E k := EuclideanSpace.single i 1
private noncomputable abbrev rp_D (a b : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (rp_E a) X] [ChartedSpace (rp_E b) Y] (f : X → Y) (x : X) (v : rp_T a x) :
    rp_E b := mfderiv (𝓡 a) (𝓡 b) f x v
private abbrev rp_ONB {k : ℕ} {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : Fin k → V) : Prop := ∀ i j, @inner ℝ V _ (f i) (f j) = if i = j then 1 else 0
private abbrev rp_SF (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (rp_E n) M]
    [IsManifold (𝓡 n) ∞ M] (Y : (q : M) → rp_T n q) : Prop := IsSmoothVectorField n Y
private abbrev rp_MVF (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (Y : (q : M) → rp_T n q) (p : M) : Prop :=
  MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, rp_E n)) (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 n) M)) p

private noncomputable def rp_eSw (a b : ℕ) : rp_E (a + b) ≃L[ℝ] rp_E (b + a) :=
  (eucJoinCLE a b).symm.trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (eucJoinCLE b a))

private lemma rp_fSw (a b : ℕ) (w : rp_E (a + b)) :
    eucFst b a (rp_eSw a b w) = eucSnd a b w := eucFst_join b a _

private lemma rp_sSw (a b : ℕ) (w : rp_E (a + b)) :
    eucSnd b a (rp_eSw a b w) = eucFst a b w := eucSnd_join b a _

private lemma rp_jIn (a b : ℕ) (u v : rp_E a × rp_E b) :
    inner ℝ (eucJoin a b u) (eucJoin a b v) = inner ℝ u.1 v.1 + inner ℝ u.2 v.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eucJoin, Fin.sum_univ_add,
    Fin.addCases_left, Fin.addCases_right]

private lemma rp_jVol (a b : ℕ) : MeasurePreserving (eucJoin a b) (volume.prod volume) volume := by
  have he (k : ℕ) := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  refine (show _ = eucJoin a b from ?_) ▸ (he (a + b)).symm.comp
    (((volume_measurePreserving_piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b => ℝ))).comp
      ((he a).prod (he b)))
  ext _ k; refine Fin.addCases (fun _ => ?_) (fun _ => ?_) k <;>
    simp [eucJoin, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Riemannian product `WithLp 2 (M₁ × M₂)`. -/
def RiemProd (M₁ M₂ : Type*) : Type _ := WithLp 2 (M₁ × M₂)

private def rp_mk {X Y : Type*} (x : X) (y : Y) : RiemProd X Y := WithLp.toLp 2 (x, y)

/-- First factor projection. -/
def riemFst {X Y : Type*} (p : RiemProd X Y) : X := p.ofLp.1

/-- Second factor projection. -/
def riemSnd {X Y : Type*} (p : RiemProd X Y) : Y := p.ofLp.2

private def rp_sw {X Y : Type*} (p : RiemProd X Y) : RiemProd Y X := rp_mk (riemSnd p) (riemFst p)

/-- Product topology on `RiemProd`. -/
instance instTopologicalSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂] :
    TopologicalSpace (RiemProd M₁ M₂) := inferInstanceAs (TopologicalSpace (WithLp 2 (M₁ × M₂)))

/-- Pythagorean metric on `RiemProd`. -/
noncomputable instance instMetricSpaceRiemProd (M₁ M₂ : Type*) [MetricSpace M₁] [MetricSpace M₂] :
    MetricSpace (RiemProd M₁ M₂) := inferInstanceAs (MetricSpace (WithLp 2 (M₁ × M₂)))

/-- Homeomorphism to the Cartesian product. -/
def riemProdHomeo (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : RiemProd X Y ≃ₜ X × Y :=
  ⟨⟨WithLp.ofLp, WithLp.toLp 2, fun _ => rfl, fun _ => rfl⟩,
    WithLp.prod_continuous_ofLp 2 X Y, WithLp.prod_continuous_toLp 2 X Y⟩

/-- Product Hausdorff instance. -/
instance instT2SpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [T2Space M₁] [T2Space M₂] : T2Space (RiemProd M₁ M₂) :=
  Topology.IsEmbedding.t2Space (riemProdHomeo M₁ M₂).isEmbedding

/-- Product compactness instance. -/
instance instCompactSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [CompactSpace M₁] [CompactSpace M₂] : CompactSpace (RiemProd M₁ M₂) :=
  (riemProdHomeo M₁ M₂).symm.compactSpace

/-- Product connectedness instance. -/
instance instConnectedSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ConnectedSpace M₁] [ConnectedSpace M₂] : ConnectedSpace (RiemProd M₁ M₂) :=
  (riemProdHomeo M₁ M₂).symm.surjective.connectedSpace (riemProdHomeo M₁ M₂).symm.continuous

/-- Product second-countability. -/
instance instSecondCountableRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂] :
    SecondCountableTopology (RiemProd M₁ M₂) := (riemProdHomeo M₁ M₂).secondCountableTopology

lemma riemProd_simplyConnected (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SimplyConnectedSpace M₁] [SimplyConnectedSpace M₂] :
    SimplyConnectedSpace (RiemProd M₁ M₂) := by
  let _ : SimplyConnectedSpace (M₁ × M₂) := simply_connected_iff_paths_homotopic.mpr
    ⟨inferInstance, fun _ _ => ⟨Quotient.ind₂ fun a b => Quotient.sound <|
      let ⟨H1⟩ := SimplyConnectedSpace.paths_homotopic (a.map continuous_fst) (b.map continuous_fst)
      let ⟨H2⟩ := SimplyConnectedSpace.paths_homotopic (a.map continuous_snd) (b.map continuous_snd)
      ⟨⟨⟨⟨fun q => (H1 q, H2 q), H1.continuous.prodMk H2.continuous⟩,
        fun s => Prod.ext (H1.map_zero_left s) (H2.map_zero_left s),
        fun s => Prod.ext (H1.map_one_left s) (H2.map_one_left s)⟩,
        fun t s h => Prod.ext (H1.prop' t s h) (H2.prop' t s h)⟩⟩⟩⟩
  exact ContinuousMap.HomotopyEquiv.simplyConnectedSpace (riemProdHomeo M₁ M₂).toHomotopyEquiv

/-- Product simple connectedness. -/
instance instSimplyConnectedRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SimplyConnectedSpace M₁] [SimplyConnectedSpace M₂] :
    SimplyConnectedSpace (RiemProd M₁ M₂) := riemProd_simplyConnected M₁ M₂

/-- Product measurable space. -/
instance instMeasurableSpaceRiemProd (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] :
    MeasurableSpace (RiemProd M₁ M₂) :=
  MeasurableSpace.comap (WithLp.ofLp : RiemProd M₁ M₂ → M₁ × M₂) inferInstance

lemma riemProd_borel_eq (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂] :
    instMeasurableSpaceRiemProd M₁ M₂ = borel (RiemProd M₁ M₂) := by
  change MeasurableSpace.comap (riemProdHomeo M₁ M₂) _ = _
  rw [Prod.borelSpace.measurable_eq, ← borel_comap]
  exact congrArg (@borel (RiemProd M₁ M₂)) (riemProdHomeo M₁ M₂).isInducing.eq_induced.symm

/-- Product Borel space instance. -/
instance instBorelSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂] :
    BorelSpace (RiemProd M₁ M₂) := ⟨riemProd_borel_eq M₁ M₂⟩

/-- Direct-sum product chart on `RiemProd M₁ M₂`. -/
noncomputable def prodChart {n₁ n₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin n₁)))
    (e₂ : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin n₂))) :
    OpenPartialHomeomorph (RiemProd M₁ M₂) (EuclideanSpace ℝ (Fin (n₁ + n₂))) :=
  (riemProdHomeo M₁ M₂).toOpenPartialHomeomorph.trans
    ((e₁.prod e₂).trans (eucJoinCLE n₁ n₂).toHomeomorph.toOpenPartialHomeomorph)

private lemma rp_nh (k : ℕ) {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N] (p : N) :
    (chartAt (rp_E k) p).source ∈ 𝓝 p := (chartAt _ p).open_source.mem_nhds (mem_chart_source _ p)

private lemma rp_tn (k : ℕ) {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N] (p : N) :
    (chartAt (rp_E k) p).target ∈ 𝓝 (extChartAt (𝓡 k) p p) :=
  (chartAt _ p).open_target.mem_nhds ((chartAt _ p).map_source (mem_chart_source _ p))

private lemma rp_yS {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [IsManifold (𝓡 k) ∞ N] {e : OpenPartialHomeomorph N (rp_E k)} (he : e ∈ atlas (rp_E k) N)
    {u : rp_E k} (hu : u ∈ e.target) : ContMDiffAt (𝓡 k) (𝓡 k) ∞ e.symm u :=
  (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) u hu).contMDiffAt
    (e.open_target.mem_nhds hu)

private lemma rp_ts {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [IsManifold (𝓡 k) ∞ N] {e e' : OpenPartialHomeomorph N (rp_E k)} (he : e ∈ atlas (rp_E k) N)
    (he' : e' ∈ atlas (rp_E k) N) {u : rp_E k} (hu : u ∈ e.target) (hu' : e.symm u ∈ e'.source) :
    ContDiffAt ℝ ∞ (e' ∘ e.symm) u :=
  contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    he') _ hu').contMDiffAt (e'.open_source.mem_nhds hu')).comp u (rp_yS he hu))

private lemma rp_tr0 {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [IsManifold (𝓡 k) ∞ N] (x : N) (v : rp_T k x) : (rp_tr k x ⟨x, v⟩).2 = v :=
  (triv_tangent_snd (mem_chart_source _ x) v).trans
    (tangentCoordChange_self (I := 𝓡 k) (x := x) (z := x) (mem_extChartAt_source (I := 𝓡 k) x))

private lemma rp_mfc {a b c : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ChartedSpace (rp_E a) X] [ChartedSpace (rp_E b) Y]
    [ChartedSpace (rp_E c) Z] {g : Y → Z} {f : X → Y} {x : X}
    (hg : ContMDiffAt (𝓡 b) (𝓡 c) ∞ g (f x)) (hf : ContMDiffAt (𝓡 a) (𝓡 b) ∞ f x) (v : rp_T a x) :
    mfderiv (𝓡 a) (𝓡 c) (g ∘ f) x v = mfderiv (𝓡 b) (𝓡 c) g (f x) (mfderiv (𝓡 a) (𝓡 b) f x v) :=
  DFunLike.congr_fun (mfderiv_comp x (hg.mdifferentiableAt inf_ne)
    (hf.mdifferentiableAt inf_ne)) v

private lemma rp_cD {n j k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (rp_E n) M]
    (L : rp_E j →L[ℝ] rp_E k) {f : M → rp_E j} {p : M} (hf : ContMDiffAt (𝓡 n) (𝓡 j) ∞ f p)
    (v : rp_T n p) : mfderiv (𝓡 n) (𝓡 k) (L ∘ f) p v = L (mfderiv (𝓡 n) (𝓡 j) f p v) :=
  (rp_mfc L.contMDiff.contMDiffAt hf v).trans <| by
    change (mfderiv (𝓡 j) (𝓡 k) L (f p) : _ →L[ℝ] _) _ = _; rw [mfderiv_eq_fderiv, L.fderiv]; rfl

private lemma rp_aff {a b : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (rp_E a) X] [ChartedSpace (rp_E b) Y] {f : X → Y} (L : rp_E a →L[ℝ] rp_E b)
    (c : rp_E b) {p : X} (hc : ContinuousAt f p)
    (he : writtenInExtChartAt (𝓡 a) (𝓡 b) p f =ᶠ[𝓝 (extChartAt (𝓡 a) p p)] fun u => L u + c) :
    ContMDiffAt (𝓡 a) (𝓡 b) ∞ f p ∧ mfderiv (𝓡 a) (𝓡 b) f p = L :=
  ⟨contMDiffAt_iff.mpr ⟨hc,
    (L.contDiff.add contDiff_const).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds he) he.self_of_nhds⟩,
   HasMFDerivAt.mfderiv (I := 𝓡 a) (I' := 𝓡 b)
    ⟨hc, ((L.hasFDerivAt.add_const c).congr_of_eventuallyEq he).hasFDerivWithinAt⟩⟩

private lemma rp_lD {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (rp_E n) M]
    [IsManifold (𝓡 n) ∞ M] {X Y : (q : M) → rp_T n q} (hX : rp_SF n X)
    (hY : rp_SF n Y) (p : M) : (VectorField.mlieBracket (𝓡 n) X Y p : rp_E n) =
      rp_D n n (fun q => (rp_tr n p ⟨q, Y q⟩).2) p (X p) -
      rp_D n n (fun q => (rp_tr n p ⟨q, X q⟩).2) p (Y p) := by
  have hp := mem_chart_source (rp_E n) p; let e := chartAt (rp_E n) p
  have hf {V : (q : M) → rp_T n q} (hV : rp_SF n V) (u : rp_T n p) :
      fderiv ℝ ((fun q => (rp_tr n p ⟨q, V q⟩).2) ∘ e.symm) (e p) u =
        rp_D n n (fun q => (rp_tr n p ⟨q, V q⟩).2) p u := by
    rw [← mfderiv_eq_fderiv]
    refine (rp_mfc (g := fun q => (rp_tr n p ⟨q, V q⟩).2)
      ((e.left_inv hp).symm ▸ (contMDiffAt_section p).mp (hV p))
      (rp_yS (chart_mem_atlas _ p) (e.map_source hp)) u).trans ?_
    have hi := (chart_symm_triv_and_mlieBracket p).1 p hp u; rw [rp_tr0] at hi
    rw [hi, e.left_inv hp]
  exact ((chart_symm_triv_and_mlieBracket p).2.2 X Y).trans
    (congrArg₂ (· - ·) (hf hY (X p)) (hf hX (Y p)))

section RiemProdGeometry

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]

/-- Direct-sum product charted space. -/
noncomputable instance instChartedSpaceRiemProd :
    ChartedSpace (EuclideanSpace ℝ (Fin (n₁ + n₂))) (RiemProd M₁ M₂) where
  atlas := {e | ∃ e₁ ∈ atlas (EuclideanSpace ℝ (Fin n₁)) M₁,
      ∃ e₂ ∈ atlas (EuclideanSpace ℝ (Fin n₂)) M₂, e = prodChart e₁ e₂}
  chartAt p := prodChart (chartAt (EuclideanSpace ℝ (Fin n₁)) (riemFst p))
    (chartAt (EuclideanSpace ℝ (Fin n₂)) (riemSnd p))
  mem_chart_source _ := ⟨trivial, ⟨mem_chart_source _ _, mem_chart_source _ _⟩, trivial⟩
  chart_mem_atlas _ := ⟨_, chart_mem_atlas _ _, _, chart_mem_atlas _ _, rfl⟩

lemma riemProd_isManifold [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂] :
    IsManifold (𝓡 (n₁ + n₂)) ∞ (RiemProd M₁ M₂) := by
  refine isManifold_of_contDiffOn (𝓡 (n₁ + n₂)) ∞ (RiemProd M₁ M₂) ?_
  rintro _ _ ⟨e₁, he1, e₂, he2, rfl⟩ ⟨e1', he1', e2', he2', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, comp_id, id_comp, range_id,
    inter_univ, preimage_id_eq, id_eq]
  exact fun w hw => ((eucJoinCLE n₁ n₂).contDiff.contDiffAt.comp w
    (((rp_ts he1 he1' hw.1.1.2.1 hw.2.2.1.1).comp w
      (eucFstCLM n₁ n₂).contDiff.contDiffAt).prodMk ((rp_ts he2 he2' hw.1.1.2.2
        hw.2.2.1.2).comp w (eucSndCLM n₁ n₂).contDiff.contDiffAt))).contDiffWithinAt

/-- Product smooth manifold instance. -/
instance instIsManifoldRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂] :
    IsManifold (𝓡 (n₁ + n₂)) ∞ (RiemProd M₁ M₂) := riemProd_isManifold

private lemma rp_tf {k m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [IsManifold (𝓡 k) ∞ N] {x y z : N} (hxz : z ∈ (chartAt (rp_E k) x).source)
    (hyz : z ∈ (chartAt (rp_E k) y).source) (pr : rp_E m →L[ℝ] rp_E k) {w : rp_E m}
    (hw : pr w = chartAt (rp_E k) x z) :
    HasFDerivAt ((chartAt (rp_E k) y ∘ (chartAt (rp_E k) x).symm) ∘ pr)
      ((tangentCoordChange (𝓡 k) x y z).comp pr) w := by
  have hd := (rp_ts (chart_mem_atlas _ x) (chart_mem_atlas _ y) ((chartAt _ x).map_source hxz)
    (by rw [(chartAt _ x).left_inv hxz]; exact hyz)).differentiableAt (by simp)
  rw [show tangentCoordChange (𝓡 k) x y z = fderiv ℝ (chartAt _ y ∘ (chartAt _ x).symm) (pr w) by
    simp [tangentCoordChange, hw]]
  exact (hw.symm ▸ hd.hasFDerivAt).comp w pr.hasFDerivAt

section RiemProdAux

variable {a b : ℕ} {X1 X2 : Type*} [TopologicalSpace X1] [TopologicalSpace X2]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) X1] [ChartedSpace (EuclideanSpace ℝ (Fin b)) X2]

private lemma rp_tcc [IsManifold (𝓡 a) ∞ X1] [IsManifold (𝓡 b) ∞ X2]
    {p q s : RiemProd X1 X2} (hsp : s ∈ (chartAt (rp_E (a + b)) p).source)
    (hsq : s ∈ (chartAt (rp_E (a + b)) q).source) (v : rp_E (a + b)) :
    tangentCoordChange (𝓡 (a + b)) p q s v = eucJoin a b
      (tangentCoordChange (𝓡 a) (riemFst p) (riemFst q) (riemFst s) (eucFst a b v),
       tangentCoordChange (𝓡 b) (riemSnd p) (riemSnd q) (riemSnd s) (eucSnd a b v)) := by
  let w0 := eucJoin a b (chartAt _ (riemFst p) (riemFst s), chartAt _ (riemSnd p) (riemSnd s))
  change fderivWithin ℝ _ (range (𝓡 (a + b))) w0 v = _
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact DFunLike.congr_fun (((eucJoinCLE a b).toContinuousLinearMap.hasFDerivAt.comp w0
    ((rp_tf hsp.2.1.1 hsq.2.1.1 (eucFstCLM a b) (eucFst_join a b _)).prodMk
      (rp_tf hsp.2.1.2 hsq.2.1.2 (eucSndCLM a b) (eucSnd_join a b _)))).fderiv) v

private lemma rp_wD (p : RiemProd X1 X2) :
    ContMDiffAt (𝓡 (a + b)) (𝓡 (b + a)) ∞ (rp_sw : RiemProd X1 X2 → RiemProd X2 X1) p ∧
      mfderiv (𝓡 (a + b)) (𝓡 (b + a)) (rp_sw : RiemProd X1 X2 → RiemProd X2 X1) p =
        (rp_eSw a b).toContinuousLinearMap :=
  rp_aff _ 0 (((WithLp.prod_continuous_toLp 2 X2 X1).comp ((continuous_snd.prodMk
    continuous_fst).comp (WithLp.prod_continuous_ofLp 2 X1 X2))).continuousAt) <| by
    filter_upwards [rp_tn (a + b) p] with _ hw
    exact (congrArg (eucJoin b a) (Prod.ext ((chartAt _ (riemSnd p)).right_inv hw.1.2.2)
      ((chartAt _ (riemFst p)).right_inv hw.1.2.1))).trans (add_zero _).symm

private lemma rp_wS :
    ContMDiff (𝓡 (a + b)) (𝓡 (b + a)) ∞ (rp_sw : RiemProd X1 X2 → RiemProd X2 X1) :=
  fun p => (rp_wD p).1

private lemma rp_fD (p : RiemProd X1 X2) :
    ContMDiffAt (𝓡 (a + b)) (𝓡 a) ∞ (riemFst : RiemProd X1 X2 → X1) p ∧
      mfderiv (𝓡 (a + b)) (𝓡 a) (riemFst : RiemProd X1 X2 → X1) p = eucFstCLM a b :=
  rp_aff _ 0 (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X1 X2)).continuousAt <| by
    filter_upwards [rp_tn (a + b) p] with _ hw
    exact ((chartAt _ (riemFst p)).right_inv hw.1.2.1).trans (add_zero _).symm

private lemma rp_fS : ContMDiff (𝓡 (a + b)) (𝓡 a) ∞ (riemFst : RiemProd X1 X2 → X1) :=
  fun p => (rp_fD p).1

private lemma rp_sS : ContMDiff (𝓡 (a + b)) (𝓡 b) ∞ (riemSnd : RiemProd X1 X2 → X2) :=
  rp_fS.comp rp_wS

private lemma rp_sD (p : RiemProd X1 X2) :
    mfderiv (𝓡 (a + b)) (𝓡 b) (riemSnd : RiemProd X1 X2 → X2) p = eucSndCLM a b :=
  ContinuousLinearMap.ext fun v => (rp_mfc (rp_fS _) (rp_wS p) v).trans <| by
    rw [(rp_fD _).2, (rp_wD p).2]; exact rp_fSw a b v

private lemma rp_pL (p2 : X2) : ContMDiff (𝓡 a) (𝓡 (a + b)) ∞ (fun x : X1 => rp_mk x p2) ∧
    ∀ (p1 : X1) (u : rp_T a p1),
      mfderiv (𝓡 a) (𝓡 (a + b)) (fun x => rp_mk x p2) p1 u = eucJoin a b (u, 0) := by
  have h (p1 : X1) := rp_aff (f := fun x : X1 => rp_mk x p2)
    ((eucJoinCLE a b).toContinuousLinearMap.comp (.inl ℝ _ _))
    (eucJoin a b (0, chartAt (rp_E b) p2 p2)) (((WithLp.prod_continuous_toLp 2 X1 X2).comp
      (continuous_id.prodMk continuous_const)).continuousAt) (by
      filter_upwards [rp_tn a p1] with _ hu
      refine (congrArg (fun x => eucJoin a b (x, _)) ((chartAt _ p1).right_inv hu)).trans ?_
      change _ = eucJoin a b (_, 0) + _
      rw [← eucJoin_add, Prod.mk_add_mk, add_zero, zero_add]; rfl)
  exact ⟨fun p1 => (h p1).1, fun p1 u => DFunLike.congr_fun (h p1).2 u⟩

private lemma rp_pR (p1 : X1) : ContMDiff (𝓡 b) (𝓡 (a + b)) ∞ (fun x : X2 => rp_mk p1 x) :=
  rp_wS.comp (rp_pL p1).1

private lemma rp_part {k : ℕ} {G : RiemProd X1 X2 → rp_E k} {p : RiemProd X1 X2}
    (hG : ContMDiffAt (𝓡 (a + b)) (𝓡 k) ∞ G p) (v : rp_T (a + b) p) : rp_D (a + b) k G p v =
      rp_D a k (fun x1 => G (rp_mk x1 (riemSnd p))) (riemFst p) (eucFst a b v) +
      rp_D b k (G ∘ rp_mk (riemFst p)) (riemSnd p) (eucSnd a b v) := by
  have hL := rp_pL (a := a) (b := b) (X1 := X1) (riemSnd p)
  have hL' := rp_pL (a := b) (b := a) (X1 := X2) (riemFst p)
  have hR : mfderiv (𝓡 b) (𝓡 (a + b)) (rp_mk (riemFst p)) (riemSnd p) (eucSnd a b v) =
      eucJoin a b (0, eucSnd a b v) :=
    (rp_mfc (rp_wS (a := b) (b := a) (X1 := X2) (X2 := X1) _) (hL'.1 _) _).trans <| by
      rw [(rp_wD (a := b) (b := a) _).2]
      exact (congrArg (rp_eSw b a) (hL'.2 (riemSnd p) (eucSnd a b v))).trans
        (congrArg (eucJoin a b) (Prod.ext (eucSnd_join b a _) (eucFst_join b a _)))
  have hv : (v : rp_E (a + b)) = eucJoin a b (eucFst a b v, 0) + eucJoin a b (0, eucSnd a b v) := by
    rw [← eucJoin_add, Prod.mk_add_mk, add_zero, zero_add]; exact (eucJoin_split a b v).symm
  exact (congrArg (rp_D _ k G p) hv).trans (((mfderiv _ _ G p).map_add _ _).trans (congrArg₂ (· + ·)
    (hL.2 _ _ ▸ (rp_mfc hG (hL.1 _) _).symm)
    (hR ▸ (rp_mfc hG (rp_pR (a := a) (b := b) (riemFst p) _) _).symm)))

private lemma rp_trSp [IsManifold (𝓡 a) ∞ X1] [IsManifold (𝓡 b) ∞ X2]
    (p q : RiemProd X1 X2) (hq : q ∈ (chartAt (rp_E (a + b)) p).source) (v : rp_T (a + b) q) :
    eucFst a b (rp_tr (a + b) p ⟨q, v⟩).2 = (rp_tr a (riemFst p) ⟨riemFst q, eucFst a b v⟩).2 ∧
    eucSnd a b (rp_tr (a + b) p ⟨q, v⟩).2 = (rp_tr b (riemSnd p) ⟨riemSnd q, eucSnd a b v⟩).2 := by
  rw [triv_tangent_snd hq v, rp_tcc (mem_chart_source _ q) hq v, eucFst_join, eucSnd_join]
  exact ⟨(triv_tangent_snd hq.2.1.1 _).symm, (triv_tangent_snd hq.2.1.2 _).symm⟩

end RiemProdAux

/-- Product tangent inner product CLM. -/
noncomputable def prodInnerCLM [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)] (p : RiemProd M₁ M₂) :
    TangentSpace (𝓡 (n₁ + n₂)) p →L[ℝ] TangentSpace (𝓡 (n₁ + n₂)) p →L[ℝ] ℝ :=
  (((innerSL ℝ : TangentSpace (𝓡 n₁) (riemFst p) →L[ℝ] TangentSpace (𝓡 n₁) (riemFst p) →L[ℝ] ℝ).comp
      (eucFstCLM n₁ n₂)).flip.comp (eucFstCLM n₁ n₂)).flip +
  (((innerSL ℝ : TangentSpace (𝓡 n₂) (riemSnd p) →L[ℝ] TangentSpace (𝓡 n₂) (riemSnd p) →L[ℝ] ℝ).comp
      (eucSndCLM n₁ n₂)).flip.comp (eucSndCLM n₁ n₂)).flip

lemma prodMetric_symm [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    (p : RiemProd M₁ M₂) (v w : TangentSpace (𝓡 (n₁ + n₂)) p) :
    prodInnerCLM p v w = prodInnerCLM p w v := by
  change @inner ℝ (rp_T n₁ (riemFst p)) _ _ _ + @inner ℝ (rp_T n₂ (riemSnd p)) _ _ _ = _
  exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)

lemma prodMetric_pos [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    (p : RiemProd M₁ M₂) (v : TangentSpace (𝓡 (n₁ + n₂)) p) (hv : v ≠ 0) :
    0 < prodInnerCLM p v v := by
  change 0 < @inner ℝ (rp_T n₁ (riemFst p)) _ (eucFst n₁ n₂ v) _ +
    @inner ℝ (rp_T n₂ (riemSnd p)) _ (eucSnd n₁ n₂ v) _
  by_cases h1 : (eucFst n₁ n₂ v : rp_T n₁ (riemFst p)) = 0
  · refine add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.mpr fun h2 => hv ?_)
    rw [← eucJoin_split n₁ n₂ v, h1, h2]; exact (eucJoinCLE n₁ n₂).map_zero
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr h1) real_inner_self_nonneg

private noncomputable def rp_pB {k m : ℕ} (pr : rp_E m →L[ℝ] rp_E k) :
    (rp_E k →L[ℝ] rp_E k →L[ℝ] ℝ) →L[ℝ] (rp_E m →L[ℝ] rp_E m →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun A => A.bilinearComp pr pr, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩

lemma prodMetric_smooth [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [h1 : IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [h2 : IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂)) (TangentSpace (𝓡 n₂) : M₂
      → Type _)] : ContMDiff (𝓡 (n₁ + n₂)) ((𝓡 (n₁ + n₂)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n₁ + n₂))
      →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] ℝ)) ∞ fun p : RiemProd M₁ M₂ => TotalSpace.mk'
      (EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] ℝ) p
        (prodInnerCLM (n₁ := n₁) (n₂ := n₂) p) := fun p => by
  obtain ⟨g1, hg1, he1⟩ := h1; obtain ⟨g2, hg2, he2⟩ := h2; rw [contMDiffAt_section p]
  refine (((rp_pB (eucFstCLM n₁ n₂)).contMDiff.contMDiffAt.comp p (((contMDiffAt_section _).mp
      (hg1 _)).comp p (rp_fS p))).add ((rp_pB (eucSndCLM n₁ n₂)).contMDiff.contMDiffAt.comp p
      (((contMDiffAt_section _).mp (hg2 _)).comp p (rp_sS p)))).congr_of_eventuallyEq ?_
  filter_upwards [rp_nh (n₁ + n₂) p] with q hq
  have hs (ζ : rp_E (n₁ + n₂)) : eucFst n₁ n₂ ((rp_tr (n₁ + n₂) p).symmL ℝ q ζ) =
        (rp_tr n₁ (riemFst p)).symmL ℝ (riemFst q) (eucFst n₁ n₂ ζ) ∧
      eucSnd n₁ n₂ ((rp_tr (n₁ + n₂) p).symmL ℝ q ζ) =
        (rp_tr n₂ (riemSnd p)).symmL ℝ (riemSnd q) (eucSnd n₁ n₂ ζ) := by
    have h := (DFunLike.congr_fun ((tangentBundleCore (𝓡 (n₁ + n₂)) _).trivializationAt_symmL hq)
      ζ).trans (rp_tcc hq (mem_chart_source _ q) ζ)
    exact ⟨(congrArg (eucFst n₁ n₂) h).trans ((eucFst_join n₁ n₂ _).trans (DFunLike.congr_fun
        ((tangentBundleCore (𝓡 n₁) M₁).trivializationAt_symmL hq.2.1.1) _).symm),
      (congrArg (eucSnd n₁ n₂) h).trans ((eucSnd_join n₁ n₂ _).trans (DFunLike.congr_fun
        ((tangentBundleCore (𝓡 n₂) M₂).trivializationAt_symmL hq.2.1.2) _).symm)⟩
  ext ξ η; rw [bilin_triv_apply p hq _ ξ η]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (bilin_triv_apply (riemFst p) hq.2.1.1 (g1 _) (eucFst n₁ n₂ ξ) (eucFst n₁ n₂ η)).symm
    (bilin_triv_apply (riemSnd p) hq.2.1.2 (g2 _) (eucSnd n₁ n₂ ξ) (eucSnd n₁ n₂ η)).symm)
  change @inner ℝ (rp_T n₁ (riemFst q)) _ _ _ + @inner ℝ (rp_T n₂ (riemSnd q)) _ _ _ = _
  rw [he1, he2]
  exact congrArg₂ (· + ·) (congrArg₂ (g1 _ · ·) (hs ξ).1 (hs η).1)
    (congrArg₂ (g2 _ · ·) (hs ξ).2 (hs η).2)

/-- Product Riemannian metric on `RiemProd M₁ M₂`. -/
noncomputable def riemProdMetric [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    ContMDiffRiemannianMetric (𝓡 (n₁ + n₂)) ∞ (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) where
  inner := prodInnerCLM
  symm := prodMetric_symm
  pos := prodMetric_pos
  isVonNBounded p := posDef_isVonNBounded (prodMetric_pos p)
  contMDiff := prodMetric_smooth

/-- Product Riemannian bundle. -/
noncomputable instance instRiemannianBundleRiemProd
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    RiemannianBundle (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).toRiemannianMetric⟩

/-- Smooth product Riemannian bundle. -/
instance instIsContMDiffRiemannianRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    IsContMDiffRiemannianBundle (𝓡 (n₁ + n₂)) ∞ (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).inner,
   (riemProdMetric (M₁ := M₁) (M₂ := M₂)).contMDiff, fun _ _ _ => rfl⟩

/-- Continuous product Riemannian bundle. -/
instance instIsContinuousRiemannianRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).inner,
   (riemProdMetric (M₁ := M₁) (M₂ := M₂)).contMDiff.continuous, fun _ _ _ => rfl⟩

end RiemProdGeometry

/-- Constant-speed minimizing geodesic property. -/
def HasMinGeodesics (n : ℕ) (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  ∀ p q : M, ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
    ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)‖ = dist p q

private lemma rp_leD {X : Type*} [MetricSpace X] [CompactSpace X] (x y : X) :
    dist x y ≤ Metric.diam (univ : Set X) :=
  Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial

private lemma rp_dAtt (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ x y : X, Metric.diam (univ : Set X) = dist x y :=
  let ⟨⟨x, y⟩, _, hm⟩ := (isCompact_univ (X := X × X)).exists_isMaxOn univ_nonempty
    continuous_dist.continuousOn
  ⟨x, y, le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg fun a _ b _ =>
    hm (a := (a, b)) trivial) (rp_leD x y)⟩

private lemma rp_pN {k m : ℕ} {P N : Type*} [TopologicalSpace P] [ChartedSpace (rp_E m) P]
    [MetricSpace N] [ChartedSpace (rp_E k) N] [IsManifold (𝓡 k) ∞ N]
    [RiemannianBundle (TangentSpace (𝓡 k) : N → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (rp_E k) (TangentSpace (𝓡 k) : N → Type _)]
    [IsRiemannianManifold (𝓡 k) N] {pr : P → N} (hpr : ContMDiff (𝓡 m) (𝓡 k) ∞ pr)
    {γ : ℝ → P} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 γ (Icc 0 1)) :
    ENNReal.ofReal (dist (pr (γ 0)) (pr (γ 1))) ≤ pathELength (𝓡 k) (pr ∘ γ) 0 1 ∧
    AEMeasurable (fun t => ENNReal.ofReal ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) (pr ∘ γ) (Icc 0 1) t 1‖)
      (volume.restrict (Icc 0 1)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 k) (pr ∘ γ) (Icc 0 1) t 1‖ =
      ‖mfderiv (𝓡 m) (𝓡 k) pr (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 m) γ (Icc 0 1) t 1)‖ := by
  have hc := (hpr.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hγ
  refine ⟨by rw [← edist_dist, IsRiemannianManifold.out (I := 𝓡 k)]
             exact riemannianEDist_le_pathELength hc rfl rfl zero_le_one,
    (ENNReal.continuous_ofReal.comp_continuousOn (speed_continuousOn_Icc hc)).aemeasurable
      measurableSet_Icc, fun t ht => by
      rw [← mfderivWithin_univ (f := pr), ← ContinuousLinearMap.comp_apply, ← mfderivWithin_comp t
        ((hpr _).mdifferentiableAt inf_ne) ((hγ t ht).mdifferentiableWithinAt one_ne_zero)
        (mapsTo_univ _ _) ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]⟩

/-- Product Riemannian distance, geodesics, and diameter. -/
theorem riemProd_metric_and_diam {n₁ n₂ : ℕ} (M₁ M₂ : Type*)
    [MetricSpace M₁] [MetricSpace M₂] [CompactSpace M₁] [CompactSpace M₂] [Nonempty M₁]
    [Nonempty M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂] [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsRiemannianManifold (𝓡 n₁) M₁] [IsRiemannianManifold (𝓡 n₂) M₂]
    (hg₁ : HasMinGeodesics n₁ M₁) (hg₂ : HasMinGeodesics n₂ M₂) :
    IsRiemannianManifold (𝓡 (n₁ + n₂)) (RiemProd M₁ M₂) ∧
      HasMinGeodesics (n₁ + n₂) (RiemProd M₁ M₂) ∧ Metric.diam (univ : Set (RiemProd M₁ M₂)) =
        Real.sqrt (Metric.diam (univ : Set M₁) ^ 2 + Metric.diam (univ : Set M₂) ^ 2) := by
  have hdq (p q : RiemProd M₁ M₂) :
      dist p q ^ 2 = dist (riemFst p) (riemFst q) ^ 2 + dist (riemSnd p) (riemSnd q) ^ 2 := by
    have hd := WithLp.prod_dist_eq_add (p := 2) (by norm_num) (p : WithLp 2 (M₁ × M₂)) q
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div] at hd
    exact (congrArg (· ^ 2) hd).trans <| by
      rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; rfl
  have hnq (q : RiemProd M₁ M₂) (v : rp_T (n₁ + n₂) q) :
      ‖v‖ ^ 2 = ‖mfderiv (𝓡 (n₁ + n₂)) (𝓡 n₁) riemFst q v‖ ^ 2 +
        ‖mfderiv (𝓡 (n₁ + n₂)) (𝓡 n₂) riemSnd q v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, (rp_fD q).2, rp_sD]; rfl
  have hge : HasMinGeodesics (n₁ + n₂) (RiemProd M₁ M₂) := fun p q => by
    obtain ⟨y1, hg1, h01, h11, hs1⟩ := hg₁ (riemFst p) (riemFst q)
    obtain ⟨y2, hg2, h02, h12, hs2⟩ := hg₂ (riemSnd p) (riemSnd q)
    let γ (t : ℝ) := rp_mk (y1 t) (y2 t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (n₁ + n₂)) ∞ γ := fun t =>
      let c1 := contMDiffAt_iff.mp (hg1 t); let c2 := contMDiffAt_iff.mp (hg2 t)
      contMDiffAt_iff.mpr ⟨(WithLp.prod_continuous_toLp 2 M₁ M₂).continuousAt.comp (c1.1.prodMk
        c2.1), (eucJoinCLE n₁ n₂).contDiff.contDiffAt.contDiffWithinAt.comp _ (c1.2.prodMk c2.2)
        (mapsTo_univ _ _)⟩
    refine ⟨γ, hγ, by change rp_mk _ _ = p; rw [h01, h02]; rfl,
      by change rp_mk _ _ = q; rw [h11, h12]; rfl, fun t =>
      (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp ((hnq (γ t) _).trans ?_)⟩
    refine (congrArg₂ (‖·‖ ^ 2 + ‖·‖ ^ 2)
      (DFunLike.congr_fun (mfderiv_comp t ((rp_fS _).mdifferentiableAt inf_ne)
        ((hγ t).mdifferentiableAt inf_ne)) (1 : ℝ)).symm
      (DFunLike.congr_fun (mfderiv_comp t ((rp_sS _).mdifferentiableAt inf_ne)
        ((hγ t).mdifferentiableAt inf_ne)) (1 : ℝ)).symm).trans
      ((congrArg₂ (· ^ 2 + · ^ 2) (hs1 t) (hs2 t)).trans (hdq p q).symm)
  refine ⟨⟨fun p q => le_antisymm ?_ ?_⟩, hge, le_antisymm ?_ ?_⟩
  · refine le_of_forall_gt fun ρ hρ => ?_
    obtain ⟨γ, h0, h1, hγ, hlt⟩ := exists_lt_of_riemannianEDist_lt hρ; refine lt_of_le_of_lt ?_ hlt
    by_cases hpq : dist p q = 0
    · simp [edist_dist, hpq]
    have hD : 0 < dist p q := lt_of_le_of_ne dist_nonneg (Ne.symm hpq)
    let c1 := dist (riemFst p) (riemFst q) / dist p q
    let c2 := dist (riemSnd p) (riemSnd q) / dist p q
    have hc1 : c1 * dist (riemFst p) (riemFst q) + c2 * dist (riemSnd p) (riemSnd q) =
        dist p q := by have := hdq p q; dsimp [c1, c2]; field_simp [hD.ne']; linarith
    have hof {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
        ENNReal.ofReal c1 * .ofReal a + .ofReal c2 * .ofReal b = .ofReal (c1 * a + c2 * b) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    obtain ⟨hl1, hm1, hd1⟩ := rp_pN rp_fS hγ
    obtain ⟨hl2, hm2, hd2⟩ := rp_pN rp_sS hγ; rw [h0, h1] at hl1 hl2
    refine ((edist_dist p q).trans (hc1 ▸ (hof dist_nonneg dist_nonneg).symm)).le.trans
      ((add_le_add (mul_le_mul_right hl1 _) (mul_le_mul_right hl2 _)).trans ?_)
    simp only [pathELength_eq_lintegral_mfderivWithin_Icc, ← ofReal_norm]
    rw [← lintegral_const_mul'' _ hm1, ← lintegral_const_mul'' _ hm2,
      ← lintegral_add_left' (hm1.const_mul _)]
    refine setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ fun t ht => ?_)
    let v := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 (n₁ + n₂)) γ (Icc 0 1) t 1
    rw [hof (norm_nonneg _) (norm_nonneg _), hd1 t ht, hd2 t ht]
    exact ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' (by
      have hc2 : c1 ^ 2 + c2 ^ 2 = 1 := by
        rw [← div_self hD.ne']; convert congrArg (· / dist p q) hc1 using 1; ring
      nlinarith [hc2, hnq (γ t) v, sq_nonneg (c1 * ‖mfderiv (𝓡 (n₁ + n₂)) (𝓡 n₂) riemSnd (γ t) v‖
        - c2 * ‖mfderiv (𝓡 (n₁ + n₂)) (𝓡 n₁) riemFst (γ t) v‖)]) (norm_nonneg _)).2
  · obtain ⟨γ, hγ, h0, h1, hs⟩ := hge p q
    refine (riemannianEDist_le_pathELength (hγ.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn
      h0 h1 zero_le_one).trans (le_of_eq ?_)
    rw [pathELength_eq_lintegral_mfderiv_Icc, setLIntegral_congr_fun measurableSet_Icc fun t _ =>
      (ofReal_norm (mfderiv 𝓘(ℝ, ℝ) (𝓡 (n₁ + n₂)) γ t 1)).symm.trans
        (congrArg ENNReal.ofReal (hs t)), setLIntegral_const]
    simp [Real.volume_Icc, edist_dist]
  · exact Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun p _ q _ =>
      (Real.sqrt_sq dist_nonneg).symm.trans_le (Real.sqrt_le_sqrt ((hdq p q).trans_le (add_le_add
        (pow_le_pow_left₀ dist_nonneg (rp_leD _ _) 2)
        (pow_le_pow_left₀ dist_nonneg (rp_leD _ _) 2))))
  · obtain ⟨x1, z1, hd1⟩ := rp_dAtt M₁; obtain ⟨x2, z2, hd2⟩ := rp_dAtt M₂
    exact (hd1 ▸ hd2 ▸ congrArg Real.sqrt (hdq (rp_mk x1 x2) (rp_mk z1 z2)).symm).le.trans
      ((Real.sqrt_sq dist_nonneg).le.trans (rp_leD _ _))

/-! #### Ambient Gauss stability -/

private noncomputable def rp_gC {N : ℕ} {K : Type*} [SeminormedAddCommGroup K] [NormedSpace ℝ K]
    (B : K →L[ℝ] K →L[ℝ] rp_E N) (u v : K) : ℝ := inner ℝ (B u u) (B v v) - inner ℝ (B v u) (B u v)

private lemma rp_gTr {k m N : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {B : K →L[ℝ] K →L[ℝ] rp_E N} (hs : ∀ x y, B x y = B y x) {e : Fin k → K}
    (he : ∀ x y, ∑ c, inner ℝ x (e c) * inner ℝ (e c) y = inner ℝ x y) {g : Fin m → K}
    (hg : ∀ c d, ∑ i, inner ℝ (g i) (e c) * inner ℝ (g i) (e d) = if c = d then 1 else 0) :
    (∀ u, ∑ i, rp_gC B u (g i) = ∑ c, rp_gC B u (e c)) ∧
      ∑ j, ∑ i, rp_gC B (g j) (g i) = ∑ d, ∑ c, rp_gC B (e d) (e c) := by
  have h1 (u : K) : ∑ i, rp_gC B u (g i) = ∑ c, rp_gC B u (e c) := by
    let Q (x y : K) := inner ℝ (B u u) (B x y) - inner ℝ (B x u) (B u y)
    have hQy (x y) : Q x y = Q y x := by
      simp only [Q, hs x y, hs u y, hs x u, real_inner_comm (B u x)]
    have hQl (w y) : Q w y = ∑ c, inner ℝ w (e c) * Q (e c) y := by
      conv_lhs => rw [show w = ∑ c, inner ℝ w (e c) • e c from ext_inner_right ℝ fun z => by
        simpa [sum_inner, inner_smul_left] using (he w z).symm]
      simp only [Q, map_sum, map_smul, FunLike.coe_sum, smul_apply, Finset.sum_apply, inner_sum,
        sum_inner, inner_smul_right, inner_smul_left, conj_trivial, ← Finset.sum_sub_distrib,
        mul_sub]
    change ∑ i, Q _ _ = ∑ c, Q _ _
    simp_rw [show ∀ i, Q (g i) (g i) = ∑ c, ∑ d, (inner ℝ (g i) (e c) * inner ℝ (g i) (e d)) *
      Q (e d) (e c) from fun _ => (hQl _ _).trans (Finset.sum_congr rfl fun c _ => by
        rw [hQy (e c), hQl, Finset.mul_sum]; simp_rw [mul_assoc])]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hg c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  refine ⟨h1, ?_⟩; simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun _ _ => ?_).trans (h1 (e c))
  simp only [rp_gC, hs _ (e c)]; rw [real_inner_comm (B _ _), real_inner_comm (B (e c) _)]

section AmbientGaussProd

variable {n1 n2 : ℕ} {M1 M2 : Type*} [TopologicalSpace M1] [TopologicalSpace M2]
  [ChartedSpace (EuclideanSpace ℝ (Fin n1)) M1] [ChartedSpace (EuclideanSpace ℝ (Fin n2)) M2]

private abbrev rp_pVF (n1 n2 : ℕ) (M1 M2 : Type*) [TopologicalSpace M1] [TopologicalSpace M2]
    [ChartedSpace (EuclideanSpace ℝ (Fin n1)) M1] [ChartedSpace (EuclideanSpace ℝ (Fin n2)) M2] :=
  (p : RiemProd M1 M2) → rp_T (n1 + n2) p

private noncomputable abbrev rp_sV (Y : rp_pVF n1 n2 M1 M2) (q : RiemProd M2 M1) :
    rp_T (n2 + n1) q := rp_eSw n1 n2 (Y (rp_sw q))
private noncomputable abbrev rp_sl1 (Y : rp_pVF n1 n2 M1 M2) (p : RiemProd M1 M2) (x1 : M1) :
    rp_T n1 x1 := eucFst n1 n2 (Y (rp_mk x1 (riemSnd p)))
private noncomputable abbrev rp_sl2 (Y : rp_pVF n1 n2 M1 M2) (p : RiemProd M1 M2) (x2 : M2) :
    rp_E n1 := eucFst n1 n2 (Y (rp_mk (riemFst p) x2))
private noncomputable abbrev rp_lE {N : ℕ} (emb : (x : M1) → rp_T n1 x →L[ℝ] rp_E N)
    (Y : rp_pVF n1 n2 M1 M2) (q : RiemProd M1 M2) : rp_E N := emb (riemFst q) (eucFst n1 n2 (Y q))

variable [IsManifold (𝓡 n1) ∞ M1] [IsManifold (𝓡 n2) ∞ M2]

private lemma rp_wT (p : RiemProd M2 M1) (Y : rp_pVF n1 n2 M1 M2) :
    (fun q => (rp_tr (n2 + n1) p ⟨q, rp_sV Y q⟩).2) =ᶠ[𝓝 p] (rp_eSw n1 n2).toContinuousLinearMap ∘
      fun q => (rp_tr (n1 + n2) (rp_sw p) ⟨rp_sw q, Y (rp_sw q)⟩).2 := by
  filter_upwards [rp_nh (n2 + n1) p] with q hq
  obtain ⟨ha, hb⟩ := rp_trSp p q hq (rp_sV Y q)
  obtain ⟨hc, hd⟩ := rp_trSp (rp_sw p) (rp_sw q) ⟨trivial, ⟨hq.2.1.2, hq.2.1.1⟩, trivial⟩ _
  rw [← eucJoin_split n2 n1 (rp_tr (n2 + n1) p _).2, ha, hb]
  exact congrArg (eucJoin n2 n1) (Prod.ext
    ((congrArg (fun u => (rp_tr n2 (riemFst p) ⟨riemFst q, u⟩).2) (rp_fSw n1 n2 _)).trans hd.symm)
    ((congrArg (fun u => (rp_tr n1 (riemSnd p) ⟨riemSnd q, u⟩).2) (rp_sSw n1 n2 _)).trans hc.symm))

private lemma rp_wV {Y : rp_pVF n1 n2 M1 M2}
    (hY : rp_SF (n1 + n2) Y) : rp_SF (n2 + n1) (rp_sV Y) := fun q =>
  (contMDiffAt_section q).mpr <| ((rp_eSw n1 n2).contDiff.contMDiff.contMDiffAt.comp q
    (((contMDiffAt_section _).mp (hY _)).comp q (rp_wS q))).congr_of_eventuallyEq (rp_wT q Y)

private lemma rp_wM {Y : rp_pVF n1 n2 M1 M2} {p}
    (hY : rp_MVF (n1 + n2) Y p) : rp_MVF (n2 + n1) (rp_sV Y) (rp_sw p) :=
  (mdifferentiableAt_section (𝓡 (n2 + n1)) _).mpr <| ((rp_eSw n1
    n2).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp _ (((mdifferentiableAt_section
    (𝓡 (n1 + n2)) Y).mp hY).comp _
        ((rp_wS _).mdifferentiableAt inf_ne))).congr_of_eventuallyEq (rp_wT _ Y)

private lemma rp_wL {X Y : rp_pVF n1 n2 M1 M2}
    (hX : rp_SF (n1 + n2) X) (hY : rp_SF (n1 + n2) Y) (p) :
    VectorField.mlieBracket (𝓡 (n2 + n1)) (rp_sV X) (rp_sV Y) (rp_sw p) =
      rp_eSw n1 n2 (VectorField.mlieBracket (𝓡 (n1 + n2)) X Y p) := by
  have ht (U : rp_pVF n1 n2 M1 M2) {V} (hV : rp_SF (n1 + n2) V) :
      rp_D (n2 + n1) (n2 + n1) (fun r => (rp_tr (n2 + n1) (rp_sw p) ⟨r, rp_sV V r⟩).2)
        (rp_sw p) (rp_sV U (rp_sw p)) = rp_eSw n1 n2
        (rp_D (n1 + n2) (n1 + n2) (fun q => (rp_tr (n1 + n2) p ⟨q, V q⟩).2) p (U p)) := by
    let g (q : RiemProd M1 M2) := (rp_tr (n1 + n2) p ⟨q, V q⟩).2
    let u := rp_sV U (rp_sw p)
    have hs : ContMDiffAt (𝓡 (n1 + n2)) (𝓡 (n1 + n2)) ∞ g p := (contMDiffAt_section p).mp (hV p)
    have hsw := rp_wS (a := n2) (b := n1) (X1 := M2) (X2 := M1) (rp_sw p)
    have he : (fun r => (rp_tr (n2 + n1) (rp_sw p) ⟨r, rp_sV V r⟩).2) =ᶠ[𝓝 (rp_sw p)]
        (rp_eSw n1 n2).toContinuousLinearMap ∘ (g ∘ rp_sw) := rp_wT (rp_sw p) V
    have hm := rp_mfc hs hsw u; rw [(rp_wD (a := n2) (b := n1) (rp_sw p)).2] at hm
    exact (DFunLike.congr_fun he.mfderiv_eq u).trans
      ((rp_cD (rp_eSw n1 n2).toContinuousLinearMap (hs.comp (rp_sw p) hsw) u).trans
        (congrArg (rp_eSw n1 n2) (hm.trans (congrArg (mfderiv (𝓡 (n1 + n2)) (𝓡 (n1 + n2)) g p)
          ((congrArg (eucJoin n1 n2) (Prod.ext (rp_sSw n1 n2 (U p)) (rp_fSw n1 n2 (U p)))).trans
            (eucJoin_split n1 n2 (U p)))))))
  change (_ : rp_E (n2 + n1)) = _
  rw [rp_lD (rp_wV hX) (rp_wV hY), rp_lD hX hY, ht X hY, ht Y hX, map_sub]

private lemma rp_sl {Y : rp_pVF n1 n2 M1 M2} (hY : rp_SF (n1 + n2) Y) (p) :
    rp_SF n1 (rp_sl1 Y p) ∧ ContMDiff (𝓡 n2) (𝓡 n1) ∞ (rp_sl2 Y p) :=
  ⟨fun x1 => let q := rp_mk x1 (riemSnd p); let hf := (rp_pL (a := n1) (b := n2) _).1 x1
    (contMDiffAt_section x1).mpr <| ((eucFstCLM n1 n2).contMDiff.contMDiffAt.comp x1
      (((contMDiffAt_section q).mp (hY q)).comp x1 hf)).congr_of_eventuallyEq (by
      filter_upwards [hf.continuousAt.eventually (rp_nh (n1 + n2) q)] with _ hy
      exact (rp_trSp q _ hy _).1.symm),
   fun x2 => let q := rp_mk (riemFst p) x2; let hf := rp_pR (a := n1) (b := n2) _ x2
    ((eucFstCLM n1 n2).contMDiff.contMDiffAt.comp x2
      (((contMDiffAt_section q).mp (hY q)).comp x2 hf)).congr_of_eventuallyEq (by
      filter_upwards [hf.continuousAt.eventually (rp_nh (n1 + n2) q)] with _ hy
      exact (rp_tr0 (riemFst p) _).symm.trans (rp_trSp q _ hy _).1.symm)⟩

private lemma rp_lie1 {X Y : rp_pVF n1 n2 M1 M2}
    (hX : rp_SF (n1 + n2) X) (hY : rp_SF (n1 + n2) Y) (p) :
    eucFst n1 n2 (VectorField.mlieBracket (𝓡 (n1 + n2)) X Y p) =
      id (α := rp_E n1) (VectorField.mlieBracket (𝓡 n1) (rp_sl1 X p) (rp_sl1 Y p) (riemFst p)) +
      rp_D n2 n1 (rp_sl2 Y p) (riemSnd p) (eucSnd n1 n2 (X p)) -
      rp_D n2 n1 (rp_sl2 X p) (riemSnd p) (eucSnd n1 n2 (Y p)) := by
  have hfd (U : rp_pVF n1 n2 M1 M2) {V} (hV : rp_SF (n1 + n2) V) :
      eucFstCLM n1 n2 (rp_D (n1 + n2) (n1 + n2) (fun q => (rp_tr (n1 + n2) p ⟨q, V q⟩).2) p (U p)) =
      rp_D n1 n1 (fun x1 => (rp_tr n1 (riemFst p) ⟨x1, rp_sl1 V p x1⟩).2)
        (riemFst p) (eucFst n1 n2 (U p)) +
      rp_D n2 n1 (rp_sl2 V p) (riemSnd p) (eucSnd n1 n2 (U p)) := by
    have hs := (contMDiffAt_section p).mp (hV p)
    have hev : (eucFstCLM n1 n2 ∘ fun q => (rp_tr (n1 + n2) p ⟨q, V q⟩).2) =ᶠ[𝓝 p]
        fun q => (rp_tr n1 (riemFst p) ⟨riemFst q, eucFst n1 n2 (V q)⟩).2 := by
      filter_upwards [rp_nh (n1 + n2) p] with q hq; exact (rp_trSp p q hq (V q)).1
    refine (rp_cD (eucFstCLM n1 n2) hs (U p)).symm.trans ?_; rw [hev.mfderiv_eq]
    exact (rp_part (((eucFstCLM n1 n2).contMDiff.contMDiffAt.comp p
      hs).congr_of_eventuallyEq hev.symm) (U p)).trans (congrArg₂ (· + ·) rfl (by
      dsimp only [rp_D]; rw [show ((fun q => (rp_tr n1 (riemFst p)
        ⟨riemFst q, eucFst n1 n2 (V q)⟩).2) ∘ rp_mk (riemFst p)) = rp_sl2 V p from
        funext fun _ => rp_tr0 (riemFst p) _]))
  refine ((congrArg (eucFstCLM n1 n2) (rp_lD hX hY p)).trans (map_sub _ _ _)).trans ?_
  rw [hfd X hY, hfd Y hX]; dsimp only [id]
  rw [rp_lD (rp_sl hX p).1 (rp_sl hY p).1]
  change _ = rp_D n1 n1 _ _ (eucFst n1 n2 (X p)) - rp_D n1 n1 _ _ (eucFst n1 n2 (Y p)) + _ - _; abel

private lemma rp_ag1 [T2Space M1] [RiemannianBundle (TangentSpace (𝓡 n1) : M1 → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n2) : M2 → Type _)]
    [hR : IsContMDiffRiemannianBundle (𝓡 n1) ∞ (EuclideanSpace ℝ (Fin n1))
      (TangentSpace (𝓡 n1) : M1 → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n2) ∞ (EuclideanSpace ℝ (Fin n2))
      (TangentSpace (𝓡 n2) : M2 → Type _)]
    {N1 : ℕ} {a b s : ℝ} (h : HasAmbientGauss n1 N1 M1 a b s) :
    ∃ (emb : (x : M1) → rp_T n1 x →L[ℝ] rp_E N1) (prj : (x : M1) → rp_E N1 →L[ℝ] rp_T n1 x) (II : (x
      : M1) → rp_T n1 x →L[ℝ] rp_T n1 x →L[ℝ] rp_E N1), (∀ x u v, inner ℝ (emb x u) (emb x v) =
      @inner ℝ (rp_T n1 x) _ u v) ∧ (∀ x w u, @inner ℝ (rp_T n1 x) _ (prj x w) u = inner ℝ w (emb x
      u)) ∧ (∀ x u v, II x u v = II x v u) ∧ (∀ x u v, prj x (II x u v) = 0) ∧
      (∀ x u v, 0 ≤ rp_gC (II x) v u) ∧ (∀ {Y : rp_pVF n1 n2 M1 M2} {p},
        rp_MVF (n1 + n2) Y p → MDifferentiableAt (𝓡 (n1 + n2)) (𝓡 N1) (rp_lE emb Y) p) ∧
      (∀ {W : RiemProd M1 M2 → rp_E N1} {p}, ContMDiffAt (𝓡 (n1 + n2)) (𝓡 N1) ∞ W p →
        ContMDiffAt (𝓡 (n1 + n2)) (𝓡 n1) ∞
          (fun q => (rp_tr n1 (riemFst p) ⟨riemFst q, prj (riemFst q) (W q)⟩).2) p) ∧
      (∀ {Y : rp_pVF n1 n2 M1 M2}, rp_SF (n1 + n2) Y →
        ContMDiff (𝓡 (n1 + n2)) (𝓡 N1) ∞ (rp_lE emb Y) ∧
        ∀ p v, emb (riemFst p) (prj (riemFst p) (rp_D (n1 + n2) N1 (rp_lE emb Y) p v)) +
          II (riemFst p) (eucFst n1 n2 v) (eucFst n1 n2 (Y p)) =
          rp_D (n1 + n2) N1 (rp_lE emb Y) p v) ∧ (∀ {X Y : rp_pVF n1 n2 M1 M2},
        rp_SF (n1 + n2) X → rp_SF (n1 + n2) Y → ∀ p,
        emb (riemFst p) (eucFst n1 n2 (VectorField.mlieBracket (𝓡 (n1 + n2)) X Y p)) =
          rp_D (n1 + n2) N1 (rp_lE emb Y) p (X p) - rp_D (n1 + n2) N1 (rp_lE emb X) p (Y p)) ∧
      (∀ {p : RiemProd M1 M2} {f : Fin (n1 + n2) → rp_T (n1 + n2) p}, rp_ONB f →
        (∀ u, a * inner ℝ u u ≤ ∑ i, rp_gC (II (riemFst p)) u (eucFst n1 n2 (f i)) ∧
          ∑ i, rp_gC (II (riemFst p)) u (eucFst n1 n2 (f i)) ≤ b * inner ℝ u u) ∧
        s ≤ ∑ j, ∑ i, rp_gC (II (riemFst p)) (eucFst n1 n2 (f j)) (eucFst n1 n2 (f i))) := by
  obtain ⟨_, emb, prj, II, hiso, hadj, _, hprj, hsym, hnrm, hgs, hlie, hsec, hric, hscal⟩ := h
  obtain ⟨g, hg, hge⟩ := id hR; let tr (p : RiemProd M1 M2) := rp_tr n1 (riemFst p)
  have htF (p) (A : Fin N1) : ContMDiffAt (𝓡 (n1 + n2)) (𝓡 n1) ∞
      (fun q => (tr p ⟨riemFst q, prj (riemFst q) (rp_e A)⟩).2) p :=
    ((contMDiffAt_section _).mp (hprj _ contMDiff_const _)).comp p (rp_fS p)
  let L (p : RiemProd M1 M2) (A : Fin N1) (q : RiemProd M1 M2) : rp_E n1 →L[ℝ] ℝ :=
    (trivializationAt (rp_E n1 →L[ℝ] rp_E n1 →L[ℝ] ℝ) (fun x => rp_T n1 x →L[ℝ] rp_T n1 x →L[ℝ] ℝ)
      (riemFst p) ⟨riemFst q, g (riemFst q)⟩).2 (tr p ⟨riemFst q, prj (riemFst q) (rp_e A)⟩).2
  have hL (p) (A) : ContMDiffAt (𝓡 (n1 + n2)) 𝓘(ℝ, rp_E n1 →L[ℝ] ℝ) ∞ (L p A) p :=
    (((contMDiffAt_section _).mp (hg _)).comp p (rp_fS p)).clm_apply (htF p A)
  have hev (Y : rp_pVF n1 n2 M1 M2) (p) : rp_lE emb Y =ᶠ[𝓝 p] fun q =>
      ∑ A, L p A q (eucFstCLM n1 n2 (rp_tr (n1 + n2) p ⟨q, Y q⟩).2) • rp_e A := by
    filter_upwards [rp_nh (n1 + n2) p] with q hq
    have hq1 : riemFst q ∈ (chartAt (rp_E n1) (riemFst p)).source := hq.2.1.1
    have hb : riemFst q ∈ (tr p).baseSet := hq1
    ext A; have hr (x : rp_T n1 (riemFst q)) :
        (rp_tr n1 (riemFst p)).symmL ℝ (riemFst q) (rp_tr n1 (riemFst p) ⟨riemFst q, x⟩).2 = x :=
      ((tr p).symmL_apply hb _).trans ((tr p).symm_apply_apply_mk hb x)
    have h0 : L p A q (eucFstCLM n1 n2 (rp_tr (n1 + n2) p ⟨q, Y q⟩).2) =
        (emb (riemFst q) (eucFst n1 n2 (Y q))).ofLp A := by
      rw [show eucFstCLM n1 n2 (rp_tr (n1 + n2) p ⟨q, Y q⟩).2 = _ from (rp_trSp p q hq (Y q)).1]
      exact (bilin_triv_apply (riemFst p) hq1 (g (riemFst q)) _ _).trans
        ((congrArg₂ (g (riemFst q) · ·) (hr _) (hr _)).trans ((hge _ _ _).symm.trans
          ((hadj _ _ _).trans (by simp [EuclideanSpace.inner_single_left]))))
    exact h0.symm.trans (by simp [Pi.single_apply])
  have hsm {Y} (hY : rp_SF (n1 + n2) Y) :
      ContMDiff (𝓡 (n1 + n2)) (𝓡 N1) ∞ (rp_lE emb Y) := fun p =>
    (ContMDiffAt.sum fun A _ => ((hL p A).clm_apply ((eucFstCLM n1 n2).contMDiff.contMDiffAt.comp p
      ((contMDiffAt_section p).mp (hY p)))).smul
      (contMDiffAt_const (c := rp_e A))).congr_of_eventuallyEq (hev Y p)
  have hdm {Y} (hY : rp_SF (n1 + n2) Y) (p : RiemProd M1 M2) v := (rp_part (hsm hY p) v).trans
    (congrArg _ (rp_cD (emb (riemFst p)) ((rp_sl hY p).2 _) (eucSnd n1 n2 v)))
  refine ⟨emb, prj, II, hiso, hadj, hsym, hnrm, hsec, fun {Y p} hY => ?_, fun {W p} hW => ?_,
    fun {Y} hY => ⟨hsm hY, fun p v => ?_⟩, fun {X Y} hX hY p => ?_, fun {p f} hf => ?_⟩
  · exact (MDifferentiableAt.sum (t := Finset.univ) fun A _ =>
      (((hL p A).mdifferentiableAt inf_ne).clm_apply
        ((eucFstCLM n1 n2).differentiableAt.mdifferentiableAt.comp p
          ((mdifferentiableAt_section (𝓡 (n1 + n2)) Y).mp hY))).smul
      (mdifferentiableAt_const (c := rp_e A))).congr_of_eventuallyEq
      ((hev Y p).trans (Eventually.of_forall fun _ => by simp [Finset.sum_apply]))
  · refine (ContMDiffAt.sum (t := Finset.univ) fun A _ =>
      (((EuclideanSpace.proj A).contMDiff.contMDiffAt.comp p hW).smul
        (htF p A))).congr_of_eventuallyEq ?_
    filter_upwards [rp_nh (n1 + n2) p] with q hq
    have hq1 : riemFst q ∈ (rp_tr n1 (riemFst p)).baseSet := hq.2.1.1
    have hl := congrFun ((rp_tr n1 (riemFst p)).coe_linearMapAt_of_mem (R := ℝ) hq1)
    rw [← hl, show W q = ∑ A, W q A • rp_e A by ext; simp [Pi.single_apply], map_sum, map_sum]
    exact Finset.sum_congr rfl fun A _ => by rw [map_smul, map_smul, hl]; rfl
  · have key {c1 c2 : rp_T n1 (riemFst p)} {w : rp_E N1} (hw : prj (riemFst p) w = 0) :
        emb (riemFst p) (prj (riemFst p) (emb (riemFst p) c1 + w + emb (riemFst p) c2)) + w =
          emb (riemFst p) c1 + w + emb (riemFst p) c2 := by
      rw [add_right_comm, ← map_add, map_add (prj _), hw, add_zero, show prj _ (emb _ (c1 + c2)) =
        c1 + c2 from ext_inner_right ℝ fun _ => by rw [hadj, hiso]]
    have hd := (hdm hY p v).trans (congrArg (· + _)
      (hgs (rp_sl1 Y p) (rp_sl hY p).1 (riemFst p) (eucFst n1 n2 v)))
    exact (congrArg (fun u => emb (riemFst p) (prj (riemFst p) u) + _) hd).trans
      ((key (hnrm _ _ _)).trans hd.symm)
  · have hm (a b c : rp_T n1 (riemFst p)) :
        emb (riemFst p) ((a : rp_E n1) + (b : rp_E n1) - (c : rp_E n1)) =
          emb (riemFst p) a + emb (riemFst p) b - emb (riemFst p) c :=
      ((emb (riemFst p)).map_sub (a + b) c).trans (congrArg (· - _) ((emb _).map_add a b))
    refine ((congrArg (emb (riemFst p)) (rp_lie1 hX hY p)).trans (hm _ _ _)).trans
      ((congrArg (fun z => z + _ - _) (hlie _ _ (rp_sl hX p).1 (rp_sl hY p).1 _)).trans ?_)
    rw [hdm hY p (X p), hdm hX p (Y p)]
    exact (add_sub_assoc _ _ _).trans (sub_add_sub_comm _ _ _ _)
  · obtain ⟨E, _, ho⟩ := (exists_smoothFrame_and_extension n1 (riemFst p)).2
    let e (c : Fin n1) : rp_T n1 (riemFst p) := E c (riemFst p)
    let j1 (w : rp_T n1 (riemFst p)) : rp_T (n1 + n2) p := eucJoin n1 n2 (w, 0)
    have had (z : rp_T (n1 + n2) p) (w : rp_T n1 (riemFst p)) :
        @inner ℝ (rp_T n1 (riemFst p)) _ (eucFst n1 n2 z) w =
          @inner ℝ (rp_T (n1 + n2) p) _ z (j1 w) :=
      ((congrArg₂ (· + ·)
        (congrArg (@inner ℝ (rp_T n1 (riemFst p)) _ (eucFst n1 n2 z)) (eucFst_join n1 n2 (w, 0)))
        ((congrArg (@inner ℝ (rp_T n2 (riemSnd p)) _ (eucSnd n1 n2 z))
          (eucSnd_join n1 n2 (w, 0))).trans
          (@inner_zero_right ℝ (rp_T n2 (riemSnd p)) _ _ _ (eucSnd n1 n2 z)))).trans
        (add_zero _)).symm
    obtain ⟨h1, h2⟩ := rp_gTr (K := rp_T n1 (riemFst p)) (B := II (riemFst p)) (hsym _)
      (tangent_parseval n1 _ e ho) (g := fun i => eucFst n1 n2 (f i)) fun c d =>
        (Finset.sum_congr rfl fun i _ => (congrArg₂ (· * ·) ((had (f i) (e c)).trans
          (@real_inner_comm (rp_T (n1 + n2) p) _ _ (j1 (e c)) (f i))) (had (f i) (e d)))).trans
          ((tangent_parseval _ p f hf (j1 (e c)) (j1 (e d))).trans
            ((had (j1 (e c)) (e d)).symm.trans ((congrArg (@inner ℝ (rp_T n1 _) _ · (e d))
              (eucFst_join n1 n2 (e c, 0))).trans (ho c d))))
    exact ⟨fun u => ⟨(hric _ e ho u).1.trans_eq (h1 u).symm, (h1 u).trans_le (hric _ e ho u).2⟩,
      (hscal _ e ho).trans_eq h2.symm⟩

end AmbientGaussProd

private noncomputable def rp_mC {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (rp_E n) M] [IsManifold (𝓡 n) ∞ M]
    (emb : (p : M) → rp_T n p →L[ℝ] rp_E N) (prj : (p : M) → rp_E N →L[ℝ] rp_T n p)
    (hpe : ∀ p u, prj p (emb p u) = u)
    (hmd : ∀ {Y p}, rp_MVF n Y p → MDifferentiableAt (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p) :
    CovariantDerivative (𝓡 n) (rp_E n) (TangentSpace (𝓡 n) : M → Type _) :=
  ⟨fun Y p => (prj p).comp (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p),
    { add := fun {σ τ p} hσ hτ _ => ContinuousLinearMap.ext fun v =>
        (congrArg (prj p) ((congrArg (fun f => rp_D n N f p v)
          (funext fun q => map_add (emb q) (σ q) (τ q))).trans
          (DFunLike.congr_fun (mfderiv_add (hmd hσ) (hmd hτ)) v))).trans (map_add _ _ _)
      leibniz := fun {σ g p} hσ hg _ => ContinuousLinearMap.ext fun v => by
        have hd : rp_D n N (fun q => g q • emb q (σ q)) p v =
            g p • rp_D n N (fun q => emb q (σ q)) p v +
            id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g p v) • emb p (σ p) := DFunLike.congr_fun
          (((hasFDerivAt_fst (𝕜 := ℝ) (p := (g p, emb p (σ p)))).smul
            hasFDerivAt_snd).hasMFDerivAt.comp p
            (hg.hasMFDerivAt.prodMk (hmd hσ).hasMFDerivAt)).mfderiv v
        refine (congrArg (prj p) ((congrArg (fun f => rp_D n N f p v)
          (funext fun q => map_smul (emb q) (g q) (σ q))).trans hd)).trans ?_
        rw [map_add, map_smul, map_smul, hpe]; rfl }⟩

/-- Product stability of `HasAmbientGauss` on `RiemProd M₁ M₂`. -/
theorem riemProd_ambientGauss {n₁ n₂ N₁ N₂ : ℕ} (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₁] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] {a₁ b₁ s₁ a₂ b₂ s₂ : ℝ}
    (h₁ : HasAmbientGauss n₁ N₁ M₁ a₁ b₁ s₁) (h₂ : HasAmbientGauss n₂ N₂ M₂ a₂ b₂ s₂) :
    HasAmbientGauss (n₁ + n₂) (N₁ + N₂) (RiemProd M₁ M₂) (min a₁ a₂) (max b₁ b₂) (s₁ + s₂) := by
  obtain ⟨e1, p1, I1, hi1, ha1, hy1, ho1, hc1, hm1, hr1, hg1, hl1, ht1⟩ :=
    rp_ag1 (n2 := n₂) (M2 := M₂) h₁
  obtain ⟨e2, p2, I2, hi2, ha2, hy2, ho2, hc2, hm2, hr2, hg2, hl2, ht2⟩ :=
    rp_ag1 (n2 := n₁) (M2 := M₁) h₂
  let jN := (eucJoinCLE N₁ N₂).toContinuousLinearMap
  let jn := (eucJoinCLE n₁ n₂).toContinuousLinearMap
  let pF (p : RiemProd M₁ M₂) : rp_T (n₁ + n₂) p →L[ℝ] rp_T n₁ (riemFst p) := eucFstCLM n₁ n₂
  let pS (p : RiemProd M₁ M₂) : rp_T (n₁ + n₂) p →L[ℝ] rp_T n₂ (riemSnd p) := eucSndCLM n₁ n₂
  let emb (p) := jN.comp (((e1 (riemFst p)).comp (pF p)).prod ((e2 (riemSnd p)).comp (pS p)))
  let prj (p) : rp_E (N₁ + N₂) →L[ℝ] rp_T (n₁ + n₂) p := jn.comp
    (((p1 (riemFst p)).comp (eucFstCLM N₁ N₂)).prod ((p2 (riemSnd p)).comp (eucSndCLM N₁ N₂)))
  let II (p) := (((jN.comp (.inl ℝ _ _)).postcomp _).comp (I1 _)).bilinearComp (pF p) (pF p) +
    (((jN.comp (.inr ℝ _ _)).postcomp _).comp (I2 _)).bilinearComp (pS p) (pS p)
  have hII (p) (u v : rp_T (n₁ + n₂) p) : II p u v = eucJoin N₁ N₂
      (I1 (riemFst p) (pF p u) (pF p v), I2 (riemSnd p) (pS p u) (pS p v)) := by
    change eucJoin N₁ N₂ (_, 0) + eucJoin N₁ N₂ (0, _) = _
    rw [← eucJoin_add, Prod.mk_add_mk, add_zero, zero_add]; rfl
  have hiso (p) (u v : rp_T (n₁ + n₂) p) : inner ℝ (emb p u) (emb p v) = inner ℝ u v :=
    (rp_jIn N₁ N₂ _ _).trans (congrArg₂ (· + ·) (hi1 _ _ _) (hi2 _ _ _))
  have hadj (p) (w) (u : rp_T (n₁ + n₂) p) : inner ℝ (prj p w) u = inner ℝ w (emb p u) :=
    (congrArg₂ (· + ·)
      ((congrArg (@inner ℝ (rp_T n₁ _) _ · (pF p u)) (eucFst_join n₁ n₂ _)).trans (ha1 _ _ _))
      ((congrArg (@inner ℝ (rp_T n₂ _) _ · (pS p u)) (eucSnd_join n₁ n₂ _)).trans
        (ha2 _ _ _))).trans ((rp_jIn N₁ N₂ (eucFst N₁ N₂ w, eucSnd N₁ N₂ w) _).symm.trans
          (congrArg (inner ℝ · (emb p u)) (eucJoin_split N₁ N₂ w)))
  have hY2 (Y : rp_pVF n₁ n₂ M₁ M₂) :
      (fun q => e2 (riemSnd q) (eucSnd n₁ n₂ (Y q))) = rp_lE e2 (rp_sV Y) ∘ rp_sw :=
    funext fun q => congrArg (e2 _) (rp_fSw n₁ n₂ (Y q)).symm
  have hmd {Y p} (hY : rp_MVF (n₁ + n₂) Y p) :
      MDifferentiableAt (𝓡 (n₁ + n₂)) (𝓡 (N₁ + N₂)) (fun q => emb q (Y q)) p :=
    jN.differentiableAt.mdifferentiableAt.comp p ((hm1 hY).prodMk_space <|
      (hY2 Y).symm ▸ (hm2 (rp_wM hY)).comp p ((rp_wS p).mdifferentiableAt inf_ne))
  have hsm (Y) (hY : rp_SF (n₁ + n₂) Y) :
      ContMDiff (𝓡 (n₁ + n₂)) (𝓡 (N₁ + N₂)) ∞ fun q => emb q (Y q) := fun p =>
    jN.contMDiff.contMDiffAt.comp p (((hg1 hY).1 p).prodMk_space <|
      (hY2 Y).symm ▸ ((hg2 (rp_wV hY)).1 _).comp p (rp_wS p))
  have hdp {Y} (hY : rp_SF (n₁ + n₂) Y) (p : RiemProd M₁ M₂) v :
      eucFst N₁ N₂ (rp_D (n₁ + n₂) (N₁ + N₂) (fun q => emb q (Y q)) p v) =
        rp_D (n₁ + n₂) N₁ (rp_lE e1 Y) p v ∧
      eucSnd N₁ N₂ (rp_D (n₁ + n₂) (N₁ + N₂) (fun q => emb q (Y q)) p v) =
        rp_D (n₂ + n₁) N₂ (rp_lE e2 (rp_sV Y)) (rp_sw p) (rp_eSw n₁ n₂ v) :=
    ⟨(rp_cD (eucFstCLM N₁ N₂) (hsm Y hY p) v).symm.trans
      (by rw [show (eucFstCLM N₁ N₂ ∘ fun q => emb q (Y q)) = _ from
        funext fun _ => eucFst_join N₁ N₂ _]; rfl),
     (rp_cD (eucSndCLM N₁ N₂) (hsm Y hY p) v).symm.trans <| by
      rw [show (eucSndCLM N₁ N₂ ∘ fun q => emb q (Y q)) = _ from
          (funext fun _ => eucSnd_join N₁ N₂ _).trans (hY2 Y),
        rp_mfc ((hg2 (rp_wV hY)).1 _) (rp_wS p), (rp_wD p).2]; rfl⟩
  have hcv (p) (u v : rp_T (n₁ + n₂) p) : rp_gC (II p) u v =
      rp_gC (I1 (riemFst p)) (pF p u) (pF p v) + rp_gC (I2 (riemSnd p)) (pS p u) (pS p v) := by
    simp only [rp_gC, hII, rp_jIn]; ring
  let σ := finCongr (add_comm n₂ n₁)
  have hfSw {p : RiemProd M₁ M₂} {f : Fin (n₁ + n₂) → rp_T (n₁ + n₂) p} (hf : rp_ONB f) :
      rp_ONB (V := rp_T (n₂ + n₁) (rp_sw p)) fun i => rp_eSw n₁ n₂ (f (σ i)) := fun i j =>
    (congrArg₂ (· + ·)
      (congrArg₂ (@inner ℝ (rp_T n₂ (riemSnd p)) _) (rp_fSw n₁ n₂ (f (σ i)))
        (rp_fSw n₁ n₂ (f (σ j))))
      (congrArg₂ (@inner ℝ (rp_T n₁ (riemFst p)) _) (rp_sSw n₁ n₂ (f (σ i)))
        (rp_sSw n₁ n₂ (f (σ j))))).trans ((add_comm _ _).trans
          ((hf (σ i) (σ j)).trans (if_congr σ.injective.eq_iff rfl rfl)))
  refine ⟨rp_mC emb prj (fun p u => ext_inner_right ℝ fun _ => by rw [hadj, hiso]) hmd,
    emb, prj, II, hiso, hadj, hsm, fun F hF p => ?_,
    fun p u v => by simp only [hII, hy1, hy2], fun p u v => ?_, fun Y hY p v => ?_,
    fun X Y hX hY p => ?_, fun p u v => by
      change 0 ≤ rp_gC (II p) v u; rw [hcv]; exact add_nonneg (hc1 _ _ _) (hc2 _ _ _),
    fun p f hf u => ?_, fun p f hf => ?_⟩
  · refine (contMDiffAt_section p).mpr ((jn.contMDiff.contMDiffAt.comp p
      ((hr1 ((eucFstCLM N₁ N₂).contMDiff.contMDiffAt.comp p (hF p))).prodMk_space
        ((hr2 ((eucSndCLM N₁ N₂).contMDiff.contMDiffAt.comp (rp_sw p)
          ((hF p).comp (rp_sw p) (rp_wS _)))).comp p (rp_wS p)))).congr_of_eventuallyEq ?_)
    filter_upwards [rp_nh (n₁ + n₂) p] with q hq
    obtain ⟨ha, hb⟩ := rp_trSp p q hq (prj q (F q))
    rw [← eucJoin_split n₁ n₂ (rp_tr (n₁ + n₂) p _).2, ha, hb]
    exact congrArg (eucJoin n₁ n₂) (Prod.ext
      (congrArg (fun u => (rp_tr n₁ (riemFst p) ⟨riemFst q, u⟩).2) (eucFst_join n₁ n₂ _))
      (congrArg (fun u => (rp_tr n₂ (riemSnd p) ⟨riemSnd q, u⟩).2) (eucSnd_join n₁ n₂ _)))
  · rw [hII]; change eucJoin n₁ n₂ (p1 _ (eucFst N₁ N₂ _), p2 _ (eucSnd N₁ N₂ _)) = 0
    rw [eucFst_join, eucSnd_join, ho1, ho2]; exact (eucJoinCLE n₁ n₂).map_zero
  · obtain ⟨hw1, hw2⟩ := hdp hY p v
    have hp1 := (hg1 hY).2 p v; rw [← hw1] at hp1
    have hp2 := (hg2 (rp_wV hY)).2 (rp_sw p) (rp_eSw n₁ n₂ v)
    rw [← hw2, show eucFst n₂ n₁ (rp_eSw n₁ n₂ v) = _ from rp_fSw n₁ n₂ v,
      show eucFst n₂ n₁ (rp_sV Y (rp_sw p)) = _ from rp_fSw n₁ n₂ (Y p)] at hp2
    exact (eucJoin_split N₁ N₂ _).symm.trans
      ((congrArg₂ (eucJoin N₁ N₂ <| Prod.mk · ·) hp1.symm hp2.symm).trans
        ((eucJoin_add N₁ N₂ (_, _) (_, _)).trans (congrArg₂ (· + ·)
          (congrArg₂ (fun a b => eucJoin N₁ N₂ (e1 _ a, e2 _ b))
            (eucFst_join n₁ n₂ (_, _)).symm (eucSnd_join n₁ n₂ (_, _)).symm) (hII p v (Y p)).symm)))
  · refine (eucJoinCLE N₁ N₂).symm.injective (Prod.ext ?_ ?_)
    · exact (eucFst_join N₁ N₂ _).trans ((hl1 hX hY p).trans
        ((congrArg₂ (· - ·) (hdp hY p (X p)).1 (hdp hX p (Y p)).1).symm.trans
          ((eucFstCLM N₁ N₂).map_sub _ _).symm))
    · exact (eucSnd_join N₁ N₂ _).trans (((congrArg (e2 _) (rp_fSw n₁ n₂ _).symm).trans
        ((congrArg (fun v => e2 _ (eucFst n₂ n₁ v)) (rp_wL hX hY p).symm).trans
          (hl2 (rp_wV hX) (rp_wV hY) (rp_sw p)))).trans ((congrArg₂ (· - ·)
            (hdp hY p (X p)).2 (hdp hX p (Y p)).2).symm.trans ((eucSndCLM N₁ N₂).map_sub _ _).symm))
  · obtain ⟨l1, u1⟩ := (ht1 hf).1 (pF p u); obtain ⟨l2, u2⟩ := (ht2 (hfSw hf)).1 (pS p u)
    have h2 : ∑ i, rp_gC (I2 (riemSnd p)) (pS p u) (pS p (f i)) = _ := (σ.sum_comp _).symm.trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (rp_fSw n₁ n₂ (f (σ i))).symm)
    have hq (c : ℝ) : c * inner ℝ u u =
        c * inner ℝ (pF p u) (pF p u) + c * inner ℝ (pS p u) (pS p u) := mul_add c _ _
    change min a₁ a₂ * inner ℝ u u ≤ ∑ i, rp_gC (II p) u (f i) ∧
      ∑ i, rp_gC (II p) u (f i) ≤ max b₁ b₂ * inner ℝ u u
    simp_rw [hq, hcv, Finset.sum_add_distrib]
    exact ⟨add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) real_inner_self_nonneg).trans
        l1) ((mul_le_mul_of_nonneg_right (min_le_right _ _) real_inner_self_nonneg).trans
          (l2.trans_eq h2.symm)),
      add_le_add (u1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) real_inner_self_nonneg))
        ((h2.trans_le u2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          real_inner_self_nonneg))⟩
  · change s₁ + s₂ ≤ ∑ j, ∑ i, rp_gC (II p) (f j) (f i); simp_rw [hcv, Finset.sum_add_distrib]
    exact add_le_add (ht1 hf).2 ((ht2 (hfSw hf)).2.trans_eq ((Finset.sum_congr rfl fun j _ =>
      (Finset.sum_congr rfl fun i _ => congrArg₂ (rp_gC (I2 (riemSnd p))) (rp_fSw n₁ n₂ (f (σ j)))
        (rp_fSw n₁ n₂ (f (σ i)))).trans (σ.sum_comp fun i => rp_gC (I2 _) (pS p (f (σ j)))
          (pS p (f i)))).trans (σ.sum_comp fun j => ∑ i, rp_gC (I2 _) (pS p (f j)) (pS p (f i)))))

/-! #### Product Riemannian volume -/

private noncomputable def rp_dn {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [RiemannianBundle (TangentSpace (𝓡 k) : N → Type _)]
    (ec : OpenPartialHomeomorph N (rp_E k)) (u : rp_E k) : ℝ≥0∞ :=
  .ofReal (Real.sqrt ((Matrix.of fun i j : Fin k => @inner ℝ (rp_T k (ec.symm u)) _
    (mfderiv (𝓡 k) (𝓡 k) ec.symm u (rp_e i)) (mfderiv (𝓡 k) (𝓡 k) ec.symm u (rp_e j))).det))

private lemma rp_dC {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (rp_E k) N]
    [IsManifold (𝓡 k) ∞ N] [RiemannianBundle (TangentSpace (𝓡 k) : N → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (rp_E k) (TangentSpace (𝓡 k) : N → Type _)]
    {ec : OpenPartialHomeomorph N (rp_E k)} (hec : ec ∈ atlas (rp_E k) N) :
    ContinuousOn (rp_dn ec) ec.target := by
  have hsc : ContMDiffOn (𝓡 k) (𝓡 k) ∞ ec.symm ec.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hec)
  have htm := hsc.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ec.open_target.uniqueMDiffOn
  have hv {u : rp_E k} (hu : u ∈ ec.target) (a : Fin k) :
      ContMDiffAt (𝓡 k) ((𝓡 k).prod 𝓘(ℝ, rp_E k)) ∞
        (fun v => (⟨ec.symm v, rp_D k k ec.symm v (rp_e a)⟩ : TangentBundle (𝓡 k) N)) u :=
    (((htm.comp (f := fun v => (⟨v, rp_e a⟩ : TangentBundle (𝓡 k) (rp_E k)))
      (fun _ _ => (contMDiffAt_totalSpace.mpr ⟨contMDiffAt_id,
        by simpa using contMDiffAt_const (c := rp_e a)⟩).contMDiffWithinAt)
      fun _ h => h) u hu).contMDiffAt (ec.open_target.mem_nhds hu)).congr_of_eventuallyEq (by
      filter_upwards [ec.open_target.mem_nhds hu] with v h
      exact congrArg (fun L => (⟨ec.symm v, L (rp_e a)⟩ : TangentBundle (𝓡 k) N))
        (mfderivWithin_eq_mfderiv (ec.open_target.uniqueMDiffOn v h)
          ((rp_yS hec h).mdifferentiableAt inf_ne)).symm)
  refine ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn ?_)
  rw [continuousOn_iff_continuous_domRestrict]
  exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    continuousOn_iff_continuous_domRestrict.mp fun _ hu =>
      ((hv hu i).inner_bundle (hv hu j)).continuousAt.continuousWithinAt)

private lemma rp_gNN {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hk : Module.finrank ℝ V = k) (f : Fin k → V) :
    0 ≤ (Matrix.of fun i j : Fin k => @inner ℝ V _ (f i) (f j)).det := by
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hk)
  let B := Matrix.of fun a i : Fin k => @inner ℝ V _ (f i) (b a)
  rw [show (Matrix.of fun i j => @inner ℝ V _ (f i) (f j)) = B.transpose * B from
    Matrix.ext fun i j => by
      simpa [Matrix.mul_apply, B, real_inner_comm (b _)] using
        (b.sum_inner_mul_inner (f i) (f j)).symm, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_nonneg B.det

private lemma rp_mInd {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Zero Z]
    {U : Set X} (hU : IsOpen U) {f : X → Z} (hf : ContinuousOn f U) : Measurable (U.indicator f) :=
  measurable_of_isOpen fun V hV => by
    classical
    rw [show U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ if (0 : Z) ∈ V then Uᶜ else ∅ by
      ext x; by_cases hx : x ∈ U <;> simp [hx]]
    refine (hf.isOpen_inter_preimage hU hV).measurableSet.union ?_
    split_ifs <;> [exact hU.isClosed_compl.measurableSet; exact .empty]

private lemma rp_cM {k : ℕ} {N : Type*} [TopologicalSpace N] [MeasurableSpace N]
    [BorelSpace N] [ChartedSpace (rp_E k) N] [IsManifold (𝓡 k) ∞ N]
    [RiemannianBundle (TangentSpace (𝓡 k) : N → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 k) ∞ (rp_E k) (TangentSpace (𝓡 k) : N → Type _)] {μ : Measure N}
    (hμ : IsRiemannianVolume k N μ) {ec : OpenPartialHomeomorph N (rp_E k)}
    (hec : ec ∈ atlas (rp_E k) N) :
    Measurable (ec.source.indicator ec) ∧ Measurable (ec.target.indicator (rp_dn ec)) ∧
    (μ.restrict ec.source).map (ec.source.indicator ec) =
      volume.withDensity (ec.target.indicator (rp_dn ec)) := by
  have hf : Measurable (ec.source.indicator (ec : N → rp_E k)) :=
    rp_mInd ec.open_source ec.continuousOn
  refine ⟨hf, rp_mInd ec.open_target (rp_dC hec), Measure.ext fun A hA => ?_⟩
  have hp : ec.source.indicator (ec : N → rp_E k) ⁻¹' A ∩ ec.source = ec ⁻¹' A ∩ ec.source := by
    ext x; by_cases hx : x ∈ ec.source <;> simp [hx]
  rw [Measure.map_apply hf hA, Measure.restrict_apply' ec.open_source.measurableSet, hp, hμ ec hec _
    (hp ▸ (hf hA).inter ec.open_source.measurableSet) inter_subset_right, show ec '' (ec ⁻¹' A ∩
    ec.source) = A ∩ ec.target from Set.ext fun u => ⟨fun ⟨_, ⟨ha, hx⟩, he⟩ => ⟨he ▸ ha, he ▸
    ec.map_source hx⟩,
       fun ⟨ha, ht⟩ => ⟨ec.symm u, ⟨by change ec _ ∈ A; rwa [ec.right_inv ht], ec.map_target ht⟩,
        ec.right_inv ht⟩⟩,
    withDensity_apply _ hA, setLIntegral_indicator ec.open_target.measurableSet, inter_comm]; rfl

/-- Product Riemannian volume measure on `RiemProd M₁ M₂`. -/
theorem riemProd_volume {n₁ n₂ : ℕ} (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₁] [T2Space M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂] [CompactSpace M₁] [CompactSpace M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    {μ₁ : Measure M₁} {μ₂ : Measure M₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : IsRiemannianVolume n₁ M₁ μ₁) (hμ₂ : IsRiemannianVolume n₂ M₂ μ₂) :
    let μ : Measure (RiemProd M₁ M₂) := (μ₁.prod μ₂).map (riemProdHomeo M₁ M₂).symm
    IsFiniteMeasure μ ∧ IsRiemannianVolume (n₁ + n₂) (RiemProd M₁ M₂) μ ∧
      (μ univ).toReal = (μ₁ univ).toReal * (μ₂ univ).toReal := by
  intro μ; let H := (riemProdHomeo M₁ M₂).toMeasurableEquiv
  have hmq (s : Set (RiemProd M₁ M₂)) : μ s = (μ₁.prod μ₂) (H '' s) :=
    (H.symm.map_apply s).trans (congrArg _ (H.image_eq_preimage_symm s).symm)
  refine ⟨⟨by rw [hmq]; exact measure_lt_top _ _⟩, ?_, by
    rw [hmq, image_univ, H.surjective.range_eq, ← univ_prod_univ, Measure.prod_prod,
      ENNReal.toReal_mul]⟩
  have hd (i : Fin (n₁ + n₂)) := finSumFinEquiv.surjective i
  have hl (a : Fin n₁) : eucFst n₁ n₂ (rp_e (finSumFinEquiv (.inl a))) = rp_e a ∧
      eucSnd n₁ n₂ (rp_e (finSumFinEquiv (.inl a))) = 0 :=
    ⟨by ext; simp [eucFst, PiLp.single_apply, finSumFinEquiv_apply_left],
     by ext; simp [eucSnd, PiLp.single_apply, finSumFinEquiv_apply_left, Fin.ext_iff]; omega⟩
  have hr (b : Fin n₂) : eucFst n₁ n₂ (rp_e (finSumFinEquiv (.inr b))) = 0 ∧
      eucSnd n₁ n₂ (rp_e (finSumFinEquiv (.inr b))) = rp_e b :=
    ⟨by ext; simp [eucFst, PiLp.single_apply, finSumFinEquiv_apply_right, Fin.ext_iff]; omega,
     by ext; simp [eucSnd, PiLp.single_apply, finSumFinEquiv_apply_right]⟩
  rintro _ ⟨e1, he1, e2, he2, rfl⟩ s hs hsub; let e := prodChart e1 e2
  have hrp : ∀ u ∈ e1.target ×ˢ e2.target,
      rp_dn e (eucJoin n₁ n₂ u) = rp_dn e1 u.1 * rp_dn e2 u.2 := fun ⟨u1, u2⟩ ⟨hu1, hu2⟩ => by
    let z := eucJoin n₁ n₂ (u1, u2)
    let d1 : rp_E n₁ →L[ℝ] rp_T n₁ (e1.symm u1) := mfderiv (𝓡 n₁) (𝓡 n₁) e1.symm u1
    let d2 : rp_E n₂ →L[ℝ] rp_T n₂ (e2.symm u2) := mfderiv (𝓡 n₂) (𝓡 n₂) e2.symm u2
    have hz1 : eucFstCLM n₁ n₂ z = u1 := eucFst_join n₁ n₂ (u1, u2)
    have hz2 : eucSndCLM n₁ n₂ z = u2 := eucSnd_join n₁ n₂ (u1, u2)
    have hes := rp_yS (show e ∈ atlas _ _ from ⟨e1, he1, e2, he2, rfl⟩) (u := z) ⟨⟨trivial,
      show eucFstCLM n₁ n₂ z ∈ _ from hz1.symm ▸ hu1,
      show eucSndCLM n₁ n₂ z ∈ _ from hz2.symm ▸ hu2⟩, trivial⟩
    have hgm (v w : rp_E (n₁ + n₂)) : @inner ℝ (rp_T (n₁ + n₂) (e.symm z)) _
        (mfderiv (𝓡 (n₁ + n₂)) (𝓡 (n₁ + n₂)) e.symm z v)
        (mfderiv (𝓡 (n₁ + n₂)) (𝓡 (n₁ + n₂)) e.symm z w) = @inner ℝ (rp_T n₁ _) _
        (d1 (eucFst n₁ n₂ v)) (d1 (eucFst n₁ n₂ w)) + @inner ℝ (rp_T n₂ _) _
        (d2 (eucSnd n₁ n₂ v)) (d2 (eucSnd n₁ n₂ w)) := by
      have h1 (y) : eucFst n₁ n₂ (rp_D _ _ e.symm z y) = d1 (eucFst n₁ n₂ y) := by
        have hc := (rp_mfc (rp_fS _) hes y).symm.trans
          (rp_mfc (rp_yS he1 (hz1.symm ▸ hu1)) (eucFstCLM n₁ n₂).contMDiff.contMDiffAt y)
        rw [(rp_fD _).2, mfderiv_eq_fderiv, (eucFstCLM n₁ n₂).fderiv, hz1] at hc; exact hc
      have h2 (y) : eucSnd n₁ n₂ (rp_D _ _ e.symm z y) = d2 (eucSnd n₁ n₂ y) := by
        have hc := (rp_mfc (rp_sS _) hes y).symm.trans
          (rp_mfc (rp_yS he2 (hz2.symm ▸ hu2)) (eucSndCLM n₁ n₂).contMDiff.contMDiffAt y)
        rw [rp_sD, mfderiv_eq_fderiv, (eucSndCLM n₁ n₂).fderiv, hz2] at hc; exact hc
      change @inner ℝ (rp_T n₁ (riemFst (e.symm z))) _ (eucFst n₁ n₂ _) (eucFst n₁ n₂ _) +
        @inner ℝ (rp_T n₂ (riemSnd (e.symm z))) _ (eucSnd n₁ n₂ _) (eucSnd n₁ n₂ _) = _
      rw [h1 v, h1 w, h2 v, h2 w]
      exact congrArg₂ (· + ·)
        (congrArg (fun x => @inner ℝ (rp_T n₁ x) _ _ _) (congrArg e1.symm hz1))
        (congrArg (fun x => @inner ℝ (rp_T n₂ x) _ _ _) (congrArg e2.symm hz2))
    let G1 := Matrix.of fun i j => @inner ℝ (rp_T n₁ (e1.symm u1)) _ (d1 (rp_e i)) (d1 (rp_e j))
    let G2 := Matrix.of fun i j => @inner ℝ (rp_T n₂ (e2.symm u2)) _ (d2 (rp_e i)) (d2 (rp_e j))
    have hbk : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks G1 0 0 G2) =
        Matrix.of fun i j => @inner ℝ (rp_T (n₁ + n₂) (e.symm z)) _
          (mfderiv (𝓡 (n₁ + n₂)) (𝓡 (n₁ + n₂)) e.symm z (rp_e i))
          (mfderiv (𝓡 (n₁ + n₂)) (𝓡 (n₁ + n₂)) e.symm z (rp_e j)) := by
      ext i j; obtain ⟨a | a, rfl⟩ := hd i <;> obtain ⟨b | b, rfl⟩ := hd j <;>
        simp only [G1, G2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.of_apply, hgm, (hl _).1, (hl _).2, (hr _).1, (hr _).2, map_zero, inner_zero_left,
          inner_zero_right, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply]
    let _ : FiniteDimensional ℝ (rp_T n₁ (e1.symm u1)) :=
      inferInstanceAs (FiniteDimensional ℝ (rp_E n₁))
    have hg1 : 0 ≤ G1.det := rp_gNN (V := rp_T n₁ (e1.symm u1)) ((LinearEquiv.refl ℝ (rp_E n₁) :
      rp_T n₁ (e1.symm u1) ≃ₗ[ℝ] rp_E n₁).finrank_eq.trans finrank_euclideanSpace_fin)
      fun i => d1 (rp_e i)
    dsimp only [rp_dn]; rw [← hbk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Real.sqrt_mul hg1, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; rfl
  let sp := H '' s; let T := (e1.prod e2) '' sp
  have hsp : sp ⊆ e1.source ×ˢ e2.source := by rintro _ ⟨_, hq, rfl⟩; exact (hsub hq).2.1
  have hTs : T ⊆ e1.target ×ˢ e2.target := by
    rintro _ ⟨_, hx, rfl⟩; exact ⟨e1.map_source (hsp hx).1, e2.map_source (hsp hx).2⟩
  have hTm : MeasurableSet T :=
    (show T = (e1.prod e2).source.domRestrict (e1.prod e2) '' ((↑) ⁻¹' sp) from Set.ext fun _ =>
      ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, hsp hx⟩, hx, hy⟩, fun ⟨⟨x, _⟩, hx, hy⟩ => ⟨x, hx, hy⟩⟩) ▸
      (e1.prod e2).isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image.mpr
        (measurable_subtype_coe (H.measurableSet_image.mpr hs))
  obtain ⟨hf1, hr1, hm1⟩ := rp_cM hμ₁ he1; obtain ⟨hf2, hr2, hm2⟩ := rp_cM hμ₂ he2
  have hmp := Measure.map_prod_map (μ₁.restrict e1.source) (μ₂.restrict e2.source) hf1 hf2
  rw [hm1, hm2, prod_withDensity hr1 hr2, Measure.prod_restrict] at hmp
  rw [hmq, show (μ₁.prod μ₂) sp = _ from Eq.trans (by
      rw [Measure.map_apply (hf1.prodMap hf2) hTm,
        Measure.restrict_apply' (e1.open_source.prod e2.open_source).measurableSet]
      refine congrArg _ (Set.ext fun ⟨x1, x2⟩ => ⟨fun hx => ⟨?_, hsp hx⟩, fun ⟨⟨y, hy, he⟩, hx⟩ =>
        (e1.prod e2).injOn (hsp hy) hx (by
          change (e1 y.1, e2 y.2) = (e1.source.indicator e1 x1, e2.source.indicator e2 x2) at he
          rwa [indicator_of_mem hx.1, indicator_of_mem hx.2] at he) ▸ hy⟩)
      change (e1.source.indicator e1 x1, e2.source.indicator e2 x2) ∈ T
      rw [indicator_of_mem (hsp hx).1, indicator_of_mem (hsp hx).2]; exact ⟨_, hx, rfl⟩)
      (congrArg (· T) hmp).symm, withDensity_apply _ hTm,
    show e '' s = eucJoin n₁ n₂ '' T from Set.ext fun _ => ⟨fun ⟨q, hq, hw⟩ => ⟨_, ⟨_, ⟨q, hq, rfl⟩,
      rfl⟩, hw⟩, fun ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hw⟩ => ⟨q, hq, hw⟩⟩,
    ← (rp_jVol n₁ n₂).setLIntegral_comp_emb
      (eucJoinCLE n₁ n₂).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  exact setLIntegral_congr_fun hTm fun u hu => by
    rw [indicator_of_mem (hTs hu).1, indicator_of_mem (hTs hu).2]; exact (hrp u (hTs hu)).symm

/-! #### Closed Riemannian realization package -/

/-- Closed Riemannian `n`-manifold realizing `(n, sc, d, a, b, s₀, V)`. -/
def RealizesClosedRiem (n : ℕ) (sc : Prop) (d a b s₀ V : ℝ) : Prop :=
  ∃ (N : ℕ) (M : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : ConnectedSpace M) (_ :
    SecondCountableTopology M) (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace
    (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle (TangentSpace (𝓡
    n) : M → Type _)) (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)) (_ : IsRiemannianManifold (𝓡 n) M) (μ : Measure M) (_ :
    IsFiniteMeasure μ), (sc → SimplyConnectedSpace M) ∧ HasMinGeodesics n M ∧ Metric.diam (univ :
    Set M) = d ∧ HasAmbientGauss n N M a b s₀ ∧ HasCurvatureRegime n M a b s₀ ∧ IsRiemannianVolume n
    M μ ∧ (μ univ).toReal = V

lemma realizesClosedRiem_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂) {sc : Prop} {d a b s₀ V : ℝ}
    (h : RealizesClosedRiem n₁ sc d a b s₀ V) : RealizesClosedRiem n₂ sc d a b s₀ V := hn ▸ h

private lemma rp_mkRC {n N : ℕ} (M : Type) [i1 : MetricSpace M] [i2 : CompactSpace M]
    [i3 : ConnectedSpace M] [i4 : SecondCountableTopology M] [i5 : MeasurableSpace M]
    [i6 : BorelSpace M] [i7 : ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [i8 : IsManifold (𝓡 n) ∞ M]
    [i9 : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [i10 : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    [i11 : IsRiemannianManifold (𝓡 n) M] (μ : Measure M) {sc d a b s V}
    (hf : IsFiniteMeasure μ) (hsc : sc → SimplyConnectedSpace M) (hg : HasMinGeodesics n M)
    (hd : Metric.diam (univ : Set M) = d) (ha : HasAmbientGauss n N M a b s)
    (hv : IsRiemannianVolume n M μ) (hV : (μ univ).toReal = V) :
    RealizesClosedRiem n sc d a b s V :=
  ⟨N, M, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, μ, hf, hsc, hg, hd, ha,
    hasCurvatureRegime_of_ambientGauss ha, hv, hV⟩

lemma realizesClosedRiem_sphere (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    RealizesClosedRiem m (2 ≤ m) (Real.pi * r)
      (((m : ℝ) - 1) / r ^ 2) (((m : ℝ) - 1) / r ^ 2) ((m : ℝ) * ((m : ℝ) - 1) / r ^ 2)
      (r ^ m * unitSphereVolume m) := by
  let _ : NeZero m := ⟨by omega⟩; let _ : Fact (0 < r) := ⟨hr⟩
  obtain ⟨_, hd, hg⟩ := roundSphere_dist_and_diam m r
  obtain ⟨hv, hm', ht⟩ := roundSphere_isRiemannianVolume_and_total m r
  exact rp_mkRC (RoundSphere m r) _ ⟨hm' ▸ ENNReal.ofReal_lt_top⟩
    (roundSphere_simplyConnected · r) hg hd (roundSphere_ambientGauss_and_riemann m r).1 hv ht

lemma realizesClosedRiem_torus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    RealizesClosedRiem k False (latticeCoveringRadius k B) 0 0 0 (latticeCovolume k B) := by
  obtain ⟨hd, hg⟩ := latticeTorus_diam_and_geodesic k B
  obtain ⟨hv, ht, _⟩ := latticeTorus_volume_and_covering k B
  have htr (p : LatticeTorus k B) (V : (q : LatticeTorus k B) → rp_T k q) :
      (fun q => (rp_tr k p ⟨q, V q⟩).2) =ᶠ[𝓝 p] fun q => (V q : rp_E k) := by
    filter_upwards [rp_nh k p] with q hq
    rw [triv_tangent_snd hq, torus_tangentCoordChange_eq_id B q p q (mem_chart_source _ q) hq]; rfl
  have hemb (Y : (q : LatticeTorus k B) → rp_T k q) (hY : rp_SF k Y) :
      ContMDiff (𝓡 k) (𝓡 k) ∞ fun q => (Y q : rp_E k) := fun p =>
    ((contMDiffAt_section p).mp (hY p)).congr_of_eventuallyEq (htr p Y).symm
  refine rp_mkRC (LatticeTorus k B) _ ⟨by
      rw [latticeTorusVolume, Measure.map_apply (continuous_torusMk k B).measurable .univ,
        preimage_univ, Measure.restrict_apply_univ, volume_torusFundDom]
      exact ENNReal.ofReal_lt_top⟩ False.elim hg hd
    ⟨latticeTorusCov k B, fun p => (.id ℝ (rp_E k) : rp_T k p →L[ℝ] rp_E k),
      fun p => (.id ℝ (rp_E k) : rp_E k →L[ℝ] rp_T k p), 0, fun _ _ _ => rfl, fun _ _ _ => rfl,
      hemb, fun F hF p => (contMDiffAt_section p).mpr ((hF p).congr_of_eventuallyEq (htr p F)),
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun Y hY p v => ?_, fun X Y hX hY p => ?_,
      fun _ _ _ => by simp, fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩ hv ht
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    have hc := rp_mfc (hemb Y hY _) (contMDiff_torusMk k B x) v
    rw [mfderiv_torusMk, mfderiv_eq_fderiv] at hc
    exact (show (mfderiv _ _ _ _ v : rp_E k) = fderiv ℝ _ x v from hc.symm).trans
      ((congrArg (fun L => (L v : rp_E k)) (torusCovOp_mk B Y x)).symm.trans (add_zero _).symm)
  · exact (rp_lD hX hY p).trans (congrArg₂ (· - ·)
      (by rw [rp_D, (htr p Y).mfderiv_eq]; rfl) (by rw [rp_D, (htr p X).mfderiv_eq]; rfl))

lemma realizesClosedRiem_prod {n₁ n₂ : ℕ} {sc₁ sc₂ : Prop}
    {d₁ a₁ b₁ s₁ V₁ d₂ a₂ b₂ s₂ V₂ : ℝ} (h₁ : RealizesClosedRiem n₁ sc₁ d₁ a₁ b₁ s₁ V₁)
    (h₂ : RealizesClosedRiem n₂ sc₂ d₂ a₂ b₂ s₂ V₂) :
    RealizesClosedRiem (n₁ + n₂) (sc₁ ∧ sc₂) (Real.sqrt (d₁ ^ 2 + d₂ ^ 2))
      (min a₁ a₂) (max b₁ b₂) (s₁ + s₂) (V₁ * V₂) := by
  obtain ⟨_, M1, _, _, _, _, _, _, _, _, _, _, _, _, _, hc1, hg1, rfl, ha1, _, hv1, rfl⟩ := h₁
  obtain ⟨_, M2, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, hg2, rfl, ha2, _, hv2, rfl⟩ := h₂
  obtain ⟨hrm, hg, hd⟩ := riemProd_metric_and_diam M1 M2 hg1 hg2; let _ := hrm
  obtain ⟨hf, hv, ht⟩ := riemProd_volume M1 M2 hv1 hv2
  exact rp_mkRC (RiemProd M1 M2) _ hf (fun ⟨s1, s2⟩ =>
    let _ := hc1 s1; let _ := hc2 s2; inferInstance) hg hd (riemProd_ambientGauss M1 M2 ha1 ha2)
    hv ht

/-! ### Section 5: Sphere-lattice-torus resolution of MathOverflow 314701 and sharp rates -/

/-- Exact volume of the diameter-`π`, scalar-curvature-`n(n-1)` orthogonal sphere-torus product. -/
noncomputable def rectSphereTorusVol (n : ℕ) : ℝ :=
  8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
    (2 * Real.pi * Real.sqrt ((1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) / ((n : ℝ) - 2))) ^ (n - 2)

/-- Exact volume of the diameter-`π`, scalar-curvature-`n(n-1)` permutohedral sphere-torus. -/
noncomputable def permSphereTorusVol (n : ℕ) : ℝ :=
  8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
    (Real.pi * Real.sqrt ((1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (12 * ((n : ℝ) - 1)) / (((n : ℝ) - 2) * (n : ℝ)))) ^ (n - 2) /
    Real.sqrt ((n : ℝ) - 1)

private lemma scaleLattice_invariants {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) {s : ℝ} (hs : 0 < s) :
    ∃ Bs : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k),
      latticeCovolume k Bs = s ^ k * latticeCovolume k B ∧
      latticeCoveringRadius k Bs = s * latticeCoveringRadius k B := by
  let Bs := B.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s hs.ne'))
  have hlin : Bs.toLinearMap = s • B.toLinearMap := by ext v i; rfl
  have hcov : latticeCovolume k Bs = s ^ k * latticeCovolume k B := by
    change |LinearMap.det Bs.toLinearMap| = s ^ k * |LinearMap.det B.toLinearMap|
    rw [hlin, LinearMap.det_smul, Module.finrank_eq_card_basis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis, Fintype.card_fin, abs_mul,
      abs_of_pos (pow_pos hs k)]
  have hd : ∀ x, latticeDist k Bs (s • x) = s * latticeDist k B x := fun x => by
    unfold latticeDist; rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hs.le]; congr 1; ext t
    simp only [mem_smul_set, mem_range, smul_eq_mul, show ∀ v, Bs v = s • B v from fun _ => rfl,
      ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
    exact ⟨fun ⟨z, hz⟩ => ⟨_, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hz⟩ => ⟨z, hz⟩⟩
  refine ⟨Bs, hcov, ?_⟩
  change sSup (range (latticeDist k Bs)) = s • sSup (range (latticeDist k B))
  rw [← Real.sSup_smul_of_nonneg hs.le]; congr 1; ext t
  simp only [mem_smul_set, mem_range, smul_eq_mul]
  exact ⟨fun ⟨y, hy⟩ => ⟨_, ⟨s⁻¹ • y, rfl⟩, by
      rw [← hd, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hy]⟩,
    fun ⟨_, ⟨x, rfl⟩, ht⟩ => ⟨s • x, (hd x).trans ht⟩⟩

open Real in
/-- General sphere-lattice-torus volume-covering-density law for `n ≥ 3` and any lattice `B`. -/
theorem sphereLattice_covering_law (n : ℕ) (hn : 3 ≤ n)
    (B : EuclideanSpace ℝ (Fin (n - 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 2))) :
    let r2 : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    let V : ℝ := 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
        (Real.sqrt (1 - r2)) ^ (n - 2) * unitBallVolume (n - 2) * Real.pi ^ (n - 2) /
        latticeCoveringDensity (n - 2) B
    (∀ d : ℝ, Real.pi * Real.sqrt r2 < d →
      RealizesClosedRiem n False d 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1))
        (8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (Real.sqrt (d ^ 2 - Real.pi ^ 2 * r2)) ^ (n - 2) *
          unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B)) ∧
    RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
      ((n : ℝ) * ((n : ℝ) - 1)) V ∧
    V = 4 / (Real.pi ^ 2 * ((n : ℝ) - 1)) * (Real.sqrt (1 - r2)) ^ (n - 2) *
      (unitBallVolume n * Real.pi ^ n) / latticeCoveringDensity (n - 2) B ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      RealizesClosedRiem n False ((1 - η) * Real.pi) 0
        ((n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - η) ^ 2))
        ((n : ℝ) * ((n : ℝ) - 1) / (1 - η) ^ 2)
        ((1 - η) ^ n * V)) := by
  intro r2 V; have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let c : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hc : 0 < c := mul_pos (by linarith) (by linarith)
  let vb := unitBallVolume (n - 2); let θ := latticeCoveringDensity (n - 2) B
  have hr2 : 0 < r2 := div_pos zero_lt_two hc
  have hr2_lt : sqrt r2 < 1 := by
    simpa using sqrt_lt_sqrt hr2.le ((div_lt_one hc).mpr (by dsimp only [c]; nlinarith))
  let _ : NeZero (n - 2) := ⟨by omega⟩; have hμ := latticeCoveringRadius_pos (n - 2) B
  have hgen : ∀ t d : ℝ, 0 < t → Real.pi * (t * sqrt r2) < d →
      RealizesClosedRiem n False d 0 (c / (2 * t ^ 2)) (c / t ^ 2)
        (8 * Real.pi * t ^ 2 / c * sqrt (d ^ 2 - Real.pi ^ 2 * t ^ 2 * r2) ^ (n - 2) * vb / θ) :=
    fun t d ht hd => by
      have hr : 0 < t * sqrt r2 := mul_pos ht (sqrt_pos.mpr hr2)
      have hrsq : (t * sqrt r2) ^ 2 = t ^ 2 * r2 := by rw [mul_pow, sq_sqrt hr2.le]
      have hrem : 0 < d ^ 2 - Real.pi ^ 2 * t ^ 2 * r2 := by
        have := pow_lt_pow_left₀ hd (by positivity) two_ne_zero
        rw [mul_pow, hrsq] at this; linarith
      obtain ⟨Bs, hcs, hrs⟩ := scaleLattice_invariants B (div_pos (sqrt_pos.mpr hrem) hμ)
      have hpr := realizesClosedRiem_cast (by omega : 2 + (n - 2) = n) (realizesClosedRiem_prod
        (realizesClosedRiem_sphere 2 (by omega) hr) (realizesClosedRiem_torus (n - 2) Bs))
      have hric : ((2 : ℝ) - 1) / (t * sqrt r2) ^ 2 = c / (2 * t ^ 2) := by
        rw [hrsq]; dsimp only [r2, c]; field_simp; ring
      have hv : (t * sqrt r2) ^ 2 * unitSphereVolume 2 * latticeCovolume (n - 2) Bs =
          8 * Real.pi * t ^ 2 / c * sqrt (d ^ 2 - Real.pi ^ 2 * t ^ 2 * r2) ^ (n - 2) * vb / θ := by
        rw [hrsq, unitSphereVolume_two, hcs, div_pow]; dsimp only [r2, c, vb]
        unfold θ latticeCoveringDensity
        have := (unitBallVolume_pos (n - 2)).ne'; have := (pow_pos hμ (n - 2)).ne'; field_simp; ring
      simp only [Nat.cast_ofNat] at hpr
      rwa [hrs, div_mul_cancel₀ _ hμ.ne', sq_sqrt hrem.le, hric, hv,
        show (2 : ℝ) * (2 - 1) / (t * sqrt r2) ^ 2 = c / t ^ 2 by
          rw [hrsq]; dsimp only [r2, c]; field_simp; ring,
        mul_pow Real.pi, hrsq,
        show Real.pi ^ 2 * (t ^ 2 * r2) + (d ^ 2 - Real.pi ^ 2 * t ^ 2 * r2) = d ^ 2 by ring,
        sqrt_sq ((mul_pos pi_pos hr).trans hd).le,
        min_eq_right (by positivity), max_eq_left (by positivity), add_zero,
        show (2 ≤ 2 ∧ False) = False from propext ⟨And.right, False.elim⟩] at hpr
  have h1 : ∀ d : ℝ, Real.pi * sqrt r2 < d → _ := fun d hd => by
    simpa only [one_mul, one_pow, mul_one, div_one] using hgen 1 d zero_lt_one (by simpa using hd)
  have hsq : ∀ t : ℝ, 0 ≤ t → sqrt ((t * Real.pi) ^ 2 - Real.pi ^ 2 * t ^ 2 * r2) =
      t * Real.pi * sqrt (1 - r2) := fun t ht => by
    rw [show (t * Real.pi) ^ 2 - Real.pi ^ 2 * t ^ 2 * r2 = (t * Real.pi) ^ 2 * (1 - r2) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (mul_nonneg ht pi_pos.le)]
  refine ⟨h1, ?_, ?_, fun η _ hη1 => ?_⟩
  · convert h1 Real.pi (mul_lt_of_lt_one_right pi_pos hr2_lt) using 1
    have := hsq 1 zero_le_one; simp only [one_mul, one_pow, mul_one] at this
    dsimp only [V, c, vb, θ]; rw [this, mul_pow]; ring
  · have hbn := unitBallVolume_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
      sub_add_cancel] at hbn; dsimp only [V]
    rw [hbn, show Real.pi ^ n = Real.pi ^ 2 * Real.pi ^ (n - 2) by
      rw [← pow_add, show 2 + (n - 2) = n by omega]]
    have := pi_pos.ne'; have : (n : ℝ) ≠ 0 := by linarith
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  · have ht : 0 < 1 - η := sub_pos.mpr hη1
    convert hgen (1 - η) ((1 - η) * Real.pi) ht (mul_comm (1 - η) Real.pi ▸
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht hr2_lt) pi_pos) using 1
    dsimp only [V, c, vb, θ]; rw [hsq (1 - η) ht.le, mul_pow, mul_pow, show (1 - η) ^ n =
      (1 - η) ^ 2 * (1 - η) ^ (n - 2) by rw [← pow_add, show 2 + (n - 2) = n by omega]]; ring

open Real in
private lemma perm_law_vol {n : ℕ} (hn : 3 ≤ n) [NeZero (n - 2)] [Fact ((0 : ℝ) < 1)]
    (c : ℝ) :
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * c ^ (n - 2) * unitBallVolume (n - 2) /
      latticeCoveringDensity (n - 2) (permutohedralLattice (n - 2) 1) =
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
      sqrt (12 * ((n : ℝ) - 1) / (((n : ℝ) - 2) * (n : ℝ))) ^ (n - 2) /
      sqrt ((n : ℝ) - 1) * c ^ (n - 2) := by
  obtain ⟨hcov, hrad⟩ := permutohedralLattice_invariants (n - 2) 1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold latticeCoveringDensity
  rw [hcov, hrad, one_pow, one_div, one_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
    show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring, show (n : ℝ) - 2 + 2 = (n : ℝ) by ring,
    show sqrt (12 * ((n : ℝ) - 1) / (((n : ℝ) - 2) * (n : ℝ))) =
      1 / sqrt (((n : ℝ) - 2) * (n : ℝ) / (12 * ((n : ℝ) - 1))) by
      rw [one_div, ← sqrt_inv, inv_div], div_pow, one_pow]
  have := (unitBallVolume_pos (n - 2)).ne'
  have : sqrt (((n : ℝ) - 2) * (n : ℝ) / (12 * ((n : ℝ) - 1))) ^ (n - 2) ≠ 0 :=
    (pow_pos (sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))) _).ne'
  have := (sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) - 1 by linarith)).ne'
  field_simp

private lemma perm_pi_vol {n : ℕ} (hn : 3 ≤ n) [NeZero (n - 2)] [Fact ((0 : ℝ) < 1)] :
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
      Real.sqrt (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) ^ (n - 2) *
      unitBallVolume (n - 2) * Real.pi ^ (n - 2) /
      latticeCoveringDensity (n - 2) (permutohedralLattice (n - 2) 1) =
    permSphereTorusVol n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ 1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
    sub_nonneg.mpr ((div_le_one (mul_pos (by linarith) (by linarith))).mpr (by
      have h3 : (3 : ℝ) ≤ n := by linarith
      nlinarith only [h3]))
  rw [mul_right_comm _ (unitBallVolume _), mul_assoc _ (_ ^ _) (Real.pi ^ _), ← mul_pow,
    perm_law_vol hn]; unfold permSphereTorusVol
  rw [mul_div_assoc (1 - _), Real.sqrt_mul ha, mul_pow, mul_pow, mul_pow]; ring

open Real in
/-- Explicit `3`-dimensional resolution via `S^2(1/√3) × S^1(√(2/3))` with volume `(8√6/9) π²`. -/
theorem mathoverflow_314701_dim3_explicit :
    RealizesClosedRiem 3 False Real.pi 0 3 6 (8 * Real.sqrt 6 / 9 * Real.pi ^ 2) ∧
    rectSphereTorusVol 3 = 8 * Real.sqrt 6 / 9 * Real.pi ^ 2 ∧
    unitSphereVolume 3 = 2 * Real.pi ^ 2 ∧
    unitSphereVolume 3 < 8 * Real.sqrt 6 / 9 * Real.pi ^ 2 ∧
    (8 * Real.sqrt 6 / 9 * Real.pi ^ 2) / unitSphereVolume 3 = 4 * Real.sqrt 6 / 9 := by
  have hs6 : sqrt (2 / 3 : ℝ) = sqrt 6 / 3 := by
    rw [show (2 / 3 : ℝ) = 6 / 3 ^ 2 by norm_num, sqrt_div (by norm_num), sqrt_sq (by norm_num)]
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; obtain ⟨hcov, hrad⟩ := orthoLattice_invariants 1 1
  have hlaw := (sphereLattice_covering_law 3 le_rfl (orthoLattice 1 1)).2.1
  have hrect : rectSphereTorusVol 3 = 8 * sqrt 6 / 9 * Real.pi ^ 2 := by
    unfold rectSphereTorusVol; rw [show (3 : ℕ) - 2 = 1 from rfl, pow_one]; push_cast
    rw [show (1 - 2 / ((3 : ℝ) * (3 - 1))) / (3 - 2) = 2 / 3 by norm_num, hs6]; ring
  have h6 : (9 / 4 : ℝ) < sqrt 6 := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, hrect, unitSphereVolume_three, ?_, ?_⟩
  · convert hlaw using 1
    · norm_num
    · norm_num
    · unfold latticeCoveringDensity
      rw [hcov, hrad, show (3 : ℕ) - 2 = 1 from rfl]; push_cast
      rw [sqrt_one, pow_one, pow_one, pow_one,
        show 1 - 2 / ((3 : ℝ) * (3 - 1)) = 2 / 3 by norm_num, hs6]
      have := (unitBallVolume_pos 1).ne'; field_simp; ring
  · rw [unitSphereVolume_three]; nlinarith only [h6, sq_pos_of_pos pi_pos]
  · rw [unitSphereVolume_three]; field_simp; ring

open Real in
private lemma tendsto_nthRoot_of_log {a : ℕ → ℝ} {c : ℝ} (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hlog : Tendsto (fun n : ℕ => log (a n) / (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (nhds (exp c)) :=
  (continuous_exp.continuousAt.tendsto.comp hlog).congr' <| hpos.mono fun _ hn => by
    simp only [Function.comp_apply, rpow_def_of_pos hn, div_eq_mul_inv, one_mul]

private lemma tendsto_log_div :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop).congr fun _ => by simp

open Real in
private lemma tendsto_log_sub_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => log ((n : ℝ) - c) / (n : ℝ)) atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c + 1)
  refine squeeze_zero' ((eventually_ge_atTop N).mono fun n hn => ?_)
    ((eventually_ge_atTop N).mono fun n hn => ?_) tendsto_log_div
  · have : c + 1 < n := hN.trans_le (Nat.cast_le.mpr hn)
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  · have : c + 1 < n := hN.trans_le (Nat.cast_le.mpr hn)
    exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith)) (by linarith)

private lemma tendsto_r2 :
    Tendsto (fun n : ℕ => 2 / ((n : ℝ) * ((n : ℝ) - 1))) atTop (nhds 0) :=
  squeeze_zero'
    ((eventually_ge_atTop 3).mono fun n hn =>
      div_nonneg zero_le_two (by nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]))
    ((eventually_ge_atTop 3).mono fun n hn => by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith)
    tendsto_one_div_atTop_nhds_zero_nat

open Real in
private lemma sqrt_step_le_exp {k : ℕ} (hk : 1 ≤ k) :
    sqrt (((k : ℝ) + 2) / (k : ℝ)) ^ k ≤ exp 1 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk; refine (abs_le_of_sq_le_sq' ?_ (exp_pos 1).le).2
  rw [← pow_mul, mul_comm k 2, pow_mul, sq_sqrt (by positivity), ← exp_nat_mul]
  have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (2 / (k : ℝ))) k
  rw [← exp_nat_mul, mul_div_cancel₀ _ hk0.ne',
    show 2 / (k : ℝ) + 1 = ((k : ℝ) + 2) / (k : ℝ) by field_simp; ring] at h
  simpa using h

private lemma tendsto_nat_rat (a b : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + a) / ((n : ℝ) + b)) atTop (nhds 1) := by
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul a)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hi.const_mul b)) (by norm_num)
  simp only [mul_zero, add_zero, div_one] at h
  exact h.congr' ((eventually_ge_atTop 1).mono fun n hn => by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only [Pi.div_apply]; field_simp)

private lemma tendsto_div2 :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 2)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          tendsto_one_div_atTop_nhds_zero_nat) tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn => by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 ≤ 2 * (n / 2))
      rw [Nat.cast_sub hn, Nat.cast_one] at h
      rw [le_div_iff₀ hn0, sub_mul, inv_mul_cancel₀ hn0.ne']; linarith)
    ((eventually_ge_atTop 1).mono fun n hn => by
      have : 2 * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
      rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith)

private lemma log_unitSphereVolume (m : ℕ) : Real.log (unitSphereVolume m) =
    Real.log 2 + ((m : ℝ) + 1) / 2 * Real.log Real.pi - Real.log (Real.Gamma (((m : ℝ) + 1) / 2)) :=
  by unfold unitSphereVolume; rw [Real.log_div (by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).ne', Real.log_mul two_ne_zero (by positivity),
      Real.log_rpow Real.pi_pos]

open Real in
private lemma tendsto_log_unitSphereVolume_div :
    Tendsto (fun n : ℕ => (log (unitSphereVolume n) -
      (n : ℝ) / 2 * (log (2 * Real.pi * exp 1) - log (n : ℝ))) / (n : ℝ)) atTop (nhds 0) := by
  have hs : Tendsto (fun n : ℕ => log (((n : ℝ) + 1) / (n : ℝ))) atTop (nhds 0) :=
    log_one ▸ (continuousAt_log one_ne_zero).tendsto.comp
      (by simpa only [add_zero] using tendsto_nat_rat 1 0)
  let C : ℝ := |log 2| + |log Real.pi| + |log (2 * Real.pi)| + 2
  refine squeeze_zero_norm' (a := fun n : ℕ =>
      C * (1 / (n : ℝ)) + log (((n : ℝ) + 1) / (n : ℝ)) / 2) ?_
    (by simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul C).add (hs.div_const 2))
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  let s := log (((n : ℝ) + 1) / (n : ℝ))
  obtain ⟨hlo, hhi⟩ := log_Gamma_half_bounds (n + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, show log (((n : ℝ) + 1) / 2) = log (n : ℝ) + s - log 2 by
      dsimp only [s]; rw [log_div (by positivity) two_ne_zero, log_div (by positivity) hn0.ne']
      ring, show ((n : ℝ) + 1) / 2 - 1 / 2 = (n : ℝ) / 2 by ring] at hlo hhi
  have hnl : 0 ≤ (n : ℝ) * s := mul_nonneg hn0.le (log_nonneg (by rw [one_le_div hn0]; linarith))
  have hrem : 1 / (6 * ((n : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_le_iff₀ hn0,
    show (C * (1 / (n : ℝ)) + s / 2) * (n : ℝ) = C + (n : ℝ) * s / 2 by field_simp,
    log_unitSphereVolume, log_mul (by positivity) (exp_pos 1).ne',
    log_mul two_ne_zero pi_pos.ne', log_exp,
    show log 2 + ((n : ℝ) + 1) / 2 * log Real.pi - log (Gamma (((n : ℝ) + 1) / 2)) -
        (n : ℝ) / 2 * (log 2 + log Real.pi + 1 - log (n : ℝ)) =
      log 2 + log Real.pi / 2 + 1 / 2 - log (2 * Real.pi) / 2 - (n : ℝ) * s / 2 -
        (log (Gamma (((n : ℝ) + 1) / 2)) - (log (2 * Real.pi) / 2 +
          (n : ℝ) / 2 * (log (n : ℝ) + s - log 2) - ((n : ℝ) + 1) / 2)) by ring, abs_le]
  have h1 := abs_nonneg (log Real.pi); have h2 := abs_nonneg (log (2 * Real.pi))
  exact ⟨by linarith [neg_abs_le (log 2), neg_abs_le (log Real.pi),
      le_abs_self (log (2 * Real.pi))],
    by linarith [le_abs_self (log 2), le_abs_self (log Real.pi), neg_abs_le (log (2 * Real.pi))]⟩

open Real in
private lemma tendsto_vol_ratio {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (ha : Tendsto (fun n : ℕ =>
      (log (a n) - (n : ℝ) / 2 * (log c - log (n : ℝ))) / (n : ℝ))
      atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (a n / unitSphereVolume n) ^ (1 / (n : ℝ))) atTop
      (nhds (sqrt (c / (2 * Real.pi * exp 1)))) := by
  let q := c / (2 * Real.pi * exp 1); have hq : 0 < q := div_pos hc (by positivity)
  rw [show sqrt q = exp (log q / 2) by
    rw [sqrt_eq_rpow, rpow_def_of_pos hq]; congr 1; ring]
  refine tendsto_nthRoot_of_log (hpos.mono fun n hn => div_pos hn (unitSphereVolume_pos n)) ?_
  have hd := (ha.sub tendsto_log_unitSphereVolume_div).add
    (tendsto_const_nhds (x := log q / 2))
  simp only [sub_zero, zero_add] at hd; refine hd.congr' ?_
  filter_upwards [hpos, eventually_ge_atTop 1] with n han hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [log_div han.ne' (unitSphereVolume_pos n).ne',
    show log q = log c - log (2 * Real.pi * exp 1) from
      log_div hc.ne' (by positivity)]
  field_simp; ring

open Real in
/-- Orthogonal sphere-torus realization, strict exceedance for `n ≥ 3`, and rate `√(2π/e)`. -/
theorem orthogonal_sphereTorus_sharp_rate :
    (∀ n : ℕ, 3 ≤ n →
      RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1)) (rectSphereTorusVol n) ∧
      unitSphereVolume n < rectSphereTorusVol n) ∧
    Tendsto (fun n : ℕ => (rectSphereTorusVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (Real.sqrt (2 * Real.pi / Real.exp 1))) := by
  have hpi := pi_gt_d2
  have hstep : ∀ n : ℕ, 3 ≤ n → 2 * Real.pi / ((n : ℝ) + 1) * rectSphereTorusVol n <
      rectSphereTorusVol (n + 2) := fun n hn => by
    rcases eq_or_lt_of_le hn with rfl | hn4
    · unfold rectSphereTorusVol; norm_num
      have hrt : sqrt 2 / sqrt 3 < 12 / 25 * Real.pi * (sqrt 3 / sqrt 10) := (abs_lt_of_sq_lt_sq'
        (by rw [div_pow, mul_pow, div_pow]; norm_num; nlinarith) (by positivity)).2
      rw [mul_pow, pow_succ (_ / _), div_pow, sq_sqrt zero_le_three, sq_sqrt (by norm_num),
        show (2 * Real.pi) ^ 3 = 8 * Real.pi ^ 3 by ring,
        show 2 * Real.pi / 4 * (8 * Real.pi / 6 * (2 * Real.pi * (sqrt 2 / sqrt 3))) =
          4 / 3 * Real.pi ^ 3 * (sqrt 2 / sqrt 3) by ring,
        show 8 * Real.pi / 20 * (8 * Real.pi ^ 3 * (3 / 10 * (sqrt 3 / sqrt 10))) =
          24 / 25 * (Real.pi ^ 4 * (sqrt 3 / sqrt 10)) by ring]
      refine (mul_lt_mul_of_pos_left hrt (by positivity)).trans ?_
      rw [show 4 / 3 * Real.pi ^ 3 * (12 / 25 * Real.pi * (sqrt 3 / sqrt 10)) =
        16 / 25 * (Real.pi ^ 4 * (sqrt 3 / sqrt 10)) by ring]
      linarith [show 0 < Real.pi ^ 4 * (sqrt 3 / sqrt 10) by positivity]
    · rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn5
      · unfold rectSphereTorusVol
        rw [show (4 : ℕ) - 2 = 2 from rfl, show (4 + 2 : ℕ) - 2 = 4 from rfl]; push_cast
        rw [show (1 - 2 / ((4 : ℝ) * (4 - 1))) / (4 - 2) = 5 / 12 by norm_num,
          show (1 - 2 / ((6 : ℝ) * (6 - 1))) / (6 - 2) = 7 / 30 by norm_num, mul_pow,
          sq_sqrt (by norm_num), mul_pow (2 * Real.pi), show sqrt (7 / 30 : ℝ) ^ 4 =
            (sqrt (7 / 30) ^ 2) ^ 2 by ring, sq_sqrt (by norm_num)]
        nlinarith only [hpi, pow_pos Real.pi_pos 4]
      · have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
        let k := n - 2
        have hkn : (k : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
        have hk0 : (0 : ℝ) < k := by linarith
        let a := 1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))
        let b := 1 - 2 / (((n : ℝ) + 2) * ((n : ℝ) + 1))
        have hnn : 2 < (n : ℝ) * ((n : ℝ) - 1) := by
          have : (3 : ℝ) ≤ n := by linarith
          nlinarith only [this]
        have ha : 0 < a := sub_pos.mpr ((div_lt_one (by linarith)).mpr hnn)
        have hab : a < b := sub_lt_sub_left (div_lt_div_of_pos_left zero_lt_two (by linarith)
          (by linarith : (n : ℝ) * (n - 1) < (n + 2) * (n + 1))) 1
        have hb := ha.trans hab
        have hexp : (exp 1)⁻¹ ≤ sqrt ((k : ℝ) / ((k : ℝ) + 2)) ^ k := by
          rw [inv_le_comm₀ (exp_pos 1) (by positivity), ← inv_pow, ← sqrt_inv, inv_div]
          exact sqrt_step_le_exp (by omega)
        have h1 : (4 / 7 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) + 2) :=
          (div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)
        have h2 : (20 / 21 : ℝ) ≤ b := by
          dsimp only [b]; rw [le_sub_comm, show (1 : ℝ) - 20 / 21 = 1 / 21 by norm_num,
            div_le_div_iff₀ (by nlinarith only [hn5r]) (by norm_num)]
          nlinarith only [hn5r]
        have h3 : (2.3 : ℝ) < 2 * Real.pi * (exp 1)⁻¹ := by
          rw [← div_eq_mul_inv, lt_div_iff₀ (exp_pos 1)]; linarith [exp_one_lt_d9]
        have hge : 1 < 2 * Real.pi * (((n : ℝ) - 1) / ((n : ℝ) + 2)) * b *
            (sqrt (b / a) ^ k * sqrt ((k : ℝ) / ((k : ℝ) + 2)) ^ k) :=
          lt_of_lt_of_le (by
            have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
            nlinarith only [h12, h3, show 0 ≤ 2 * Real.pi * (exp 1)⁻¹ by positivity]) <|
            mul_le_mul_of_nonneg_left ((one_mul (exp 1)⁻¹).symm.le.trans (mul_le_mul
              (one_le_pow₀ (one_le_sqrt.mpr ((one_le_div ha).mpr hab.le))) hexp (by positivity)
              (by positivity))) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hb.le)
        have hrv : 0 < rectSphereTorusVol n := by
          unfold rectSphereTorusVol; rw [← hkn]
          exact mul_pos (div_pos (by positivity) (by linarith))
            (pow_pos (mul_pos (by positivity) (sqrt_pos.mpr (div_pos ha (by linarith)))) _)
        refine (lt_mul_of_one_lt_right (mul_pos (by positivity) hrv) hge).trans_eq ?_
        have hba : sqrt (a / (k : ℝ)) ^ k * (sqrt (b / a) ^ k *
            sqrt ((k : ℝ) / ((k : ℝ) + 2)) ^ k) = sqrt (b / (n : ℝ)) ^ k := by
          have : (0 : ℝ) < k := by linarith
          rw [← mul_pow, ← mul_pow, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
          congr 2; rw [show (k : ℝ) + 2 = n by linarith]; field_simp
        unfold rectSphereTorusVol
        rw [show n + 2 - 2 = k + 2 by omega, show n - 2 = k from rfl, Nat.cast_add, Nat.cast_ofNat,
          show (n : ℝ) + 2 - 1 = n + 1 by ring, show (n : ℝ) + 2 - 2 = n by ring, ← hkn]
        change _ * (_ * (2 * Real.pi * sqrt (a / k)) ^ k) * _ =
          _ * (2 * Real.pi * sqrt (b / n)) ^ (k + 2)
        rw [pow_add, mul_pow (2 * Real.pi), mul_pow (2 * Real.pi), mul_pow (2 * Real.pi),
          sq_sqrt (by positivity), ← hba]
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp
  have hgt : ∀ n : ℕ, 3 ≤ n → unitSphereVolume n < rectSphereTorusVol n := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | m
      · obtain ⟨_, h1, _, h2, _⟩ := mathoverflow_314701_dim3_explicit; exact h2.trans_eq h1.symm
      · rw [unitSphereVolume_four]; unfold rectSphereTorusVol
        rw [show (1 + 3 : ℕ) - 2 = 2 from rfl]; push_cast
        rw [show (1 - 2 / ((4 : ℝ) * (4 - 1))) / (4 - 2) = 5 / 12 by norm_num, mul_pow,
          sq_sqrt (by norm_num)]; nlinarith only [hpi, sq_pos_of_pos pi_pos]
      · rw [show m + 2 + 3 = m + 3 + 2 by omega, unitSphereVolume_add_two]
        exact (mul_lt_mul_of_pos_left (ih m (by omega) (by omega)) (by positivity)).trans
          (hstep (m + 3) (by omega))
  refine ⟨fun n hn => ⟨?_, hgt n hn⟩, ?_⟩
  · let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    obtain ⟨hcov, hrad⟩ := orthoLattice_invariants (n - 2) 1
    convert (sphereLattice_covering_law n hn (orthoLattice (n - 2) 1)).2.1 using 1
    unfold rectSphereTorusVol latticeCoveringDensity
    rw [hcov, hrad, one_pow, mul_one, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have := (unitBallVolume_pos (n - 2)).ne'
    have := (pow_pos (sqrt_pos.mpr (show (0 : ℝ) < (n : ℝ) - 2 by linarith)) (n - 2)).ne'
    rw [mul_pow, mul_pow, sqrt_div (sub_nonneg.mpr ((div_le_one (by nlinarith only [hn3])).mpr
      (by nlinarith only [hn3]))), div_pow, div_pow]; field_simp
  · have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ha : Tendsto (fun n : ℕ => log (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)))) atTop (nhds 0) :=
      log_one ▸ (continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_r2)
    have hkn : Tendsto (fun n : ℕ => log (((n : ℝ) - 2) / (n : ℝ))) atTop (nhds 0) :=
      log_one ▸ (continuousAt_log one_ne_zero).tendsto.comp
        (by simpa only [sub_eq_add_neg, add_zero] using tendsto_nat_rat (-2) 0)
    have hm := ((hinv.const_mul (log (8 * Real.pi) - 2 * log (2 * Real.pi))).sub
      (tendsto_log_sub_div zero_le_one)).add
        (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv).mul (ha.sub hkn))
    simp only [mul_zero, sub_zero, add_zero] at hm
    convert tendsto_vol_ratio (c := (2 * Real.pi) ^ 2) (sq_pos_of_pos pi2_pos)
      ((eventually_ge_atTop 3).mono fun n hn => (unitSphereVolume_pos n).trans (hgt n hn))
      (hm.congr' _) using 3
    · field_simp
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have ha0 : 0 < 1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
        sub_pos.mpr ((div_lt_one (mul_pos (by linarith) (by linarith))).mpr (by
          have h3 : (3 : ℝ) ≤ n := by linarith
          nlinarith only [h3]))
      have hf : 0 < (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) / ((n : ℝ) - 2) :=
        div_pos ha0 (by linarith)
      unfold rectSphereTorusVol
      rw [log_mul (div_pos
      pi8_pos (mul_pos (by linarith) (by linarith))).ne'
        (by positivity),
        log_div (by positivity) (mul_pos (by linarith) (by linarith)).ne',
        log_mul (show (n : ℝ) ≠ 0 by linarith) (by linarith), log_pow,
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
        log_mul (by positivity) (sqrt_pos.mpr hf).ne', log_sqrt hf.le,
        log_div ha0.ne' (by linarith), log_pow (2 * Real.pi), Nat.cast_ofNat,
        show log ((n : ℝ) - 2) = log (((n : ℝ) - 2) / (n : ℝ)) + log (n : ℝ) by
          rw [log_div (by linarith) (by linarith)]; ring]; field_simp; ring

open Real in
/-- Permutohedral sphere-torus realization, strict amplification for `n ≥ 4`, and rate `√(6π/e)`. -/
theorem permutohedral_manifold_amplification :
    (∀ n : ℕ, 3 ≤ n →
      RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1)) (permSphereTorusVol n) ∧
      unitSphereVolume n < permSphereTorusVol n) ∧
    permSphereTorusVol 3 = rectSphereTorusVol 3 ∧
    (∀ n : ℕ, 4 ≤ n → rectSphereTorusVol n < permSphereTorusVol n) ∧
    Tendsto (fun n : ℕ => (permSphereTorusVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (Real.sqrt (6 * Real.pi / Real.exp 1))) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g (n : ℕ) : ℝ := sqrt (3 * ((n : ℝ) - 1) / (n : ℝ)) ^ (n - 2) / sqrt ((n : ℝ) - 1)
  have hratio : ∀ n : ℕ, 3 ≤ n → permSphereTorusVol n = rectSphereTorusVol n * g n := fun n hn => by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    let a := 1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (mul_pos (by linarith) (by linarith))).mpr (by
      have h3 : (3 : ℝ) ≤ n := by linarith
      nlinarith only [h3]))
    unfold permSphereTorusVol rectSphereTorusVol
    change _ * (Real.pi * sqrt (a * _ / _)) ^ _ / _ = _ * (2 * Real.pi * sqrt (a / _)) ^ _ * g n
    rw [show a * (12 * ((n : ℝ) - 1)) / (((n : ℝ) - 2) * (n : ℝ)) =
        2 ^ 2 * (a / ((n : ℝ) - 2) * (3 * ((n : ℝ) - 1) / (n : ℝ))) by field_simp; ring,
      sqrt_mul (by norm_num), sqrt_sq zero_le_two, sqrt_mul (div_nonneg ha (by linarith)),
      ← mul_assoc Real.pi, mul_comm Real.pi 2, ← mul_assoc (2 * Real.pi), mul_pow]; dsimp only [g]
    ring
  have h3 : permSphereTorusVol 3 = rectSphereTorusVol 3 := by rw [hratio 3 le_rfl]; norm_num [g]
  have h94 : ∀ j : ℕ, (j : ℝ) + 3 < (9 / 4 : ℝ) ^ (j + 2) := fun j => by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hamp : ∀ n : ℕ, 4 ≤ n → rectSphereTorusVol n < permSphereTorusVol n := fun n hn => by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hratio n (by omega)]; refine lt_mul_of_one_lt_right ((unitSphereVolume_pos n).trans
      (orthogonal_sphereTorus_sharp_rate.1 n (by omega)).2)
      ((one_lt_div (sqrt_pos.mpr (by linarith))).mpr ((abs_lt_of_sq_lt_sq' ?_ (by positivity)).2))
    rw [sq_sqrt (by linarith), ← pow_mul, mul_comm _ 2, pow_mul,
      sq_sqrt (div_nonneg (by linarith) (by linarith))]
    refine (lt_of_eq_of_lt (by rw [Nat.cast_sub hn]; push_cast; ring) (h94 (n - 4))).trans_le ?_
    rw [show n - 4 + 2 = n - 2 by omega]
    exact pow_le_pow_left₀ (by norm_num)
      ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)) _
  refine ⟨fun n hn => ⟨by
      let _ : NeZero (n - 2) := ⟨by omega⟩
      exact perm_pi_vol hn ▸
        (sphereLattice_covering_law n hn (permutohedralLattice (n - 2) 1)).2.1,
    by rcases eq_or_lt_of_le hn with rfl | h
       · exact h3.symm ▸ (orthogonal_sphereTorus_sharp_rate.1 3 le_rfl).2
       · exact (orthogonal_sphereTorus_sharp_rate.1 n hn).2.trans (hamp n h)⟩, h3, hamp, ?_⟩
  have hfac : Tendsto (fun n : ℕ => g n ^ (1 / (n : ℝ))) atTop (nhds (sqrt 3)) := by
    rw [show sqrt 3 = exp (log 3 / 2) by
      rw [sqrt_eq_rpow, rpow_def_of_pos (by norm_num)]; congr 1; ring]
    refine tendsto_nthRoot_of_log ((eventually_ge_atTop 3).mono fun n hn => by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_pos (pow_pos (sqrt_pos.mpr (div_pos (by linarith) (by linarith))) _)
        (sqrt_pos.mpr (by linarith))) ?_
    have h3l : Tendsto (fun n : ℕ => log (3 * ((n : ℝ) - 1) / (n : ℝ))) atTop (nhds (log 3)) :=
      (continuousAt_log (by norm_num)).tendsto.comp
        (by simpa only [mul_one, mul_div_assoc, sub_eq_add_neg, add_zero] using
          (tendsto_nat_rat (-1) 0).const_mul 3)
    have hh := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      tendsto_one_div_atTop_nhds_zero_nat).mul h3l).sub
      ((tendsto_log_sub_div zero_le_one).div_const 2)
    rw [sub_zero, zero_div, sub_zero, mul_comm, ← div_eq_mul_one_div] at hh
    refine hh.congr' ((eventually_ge_atTop 3).mono fun n hn => ?_)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h3n : 0 < 3 * ((n : ℝ) - 1) / (n : ℝ) := div_pos (by linarith) (by linarith)
    dsimp only [g]; rw [log_div (by positivity) (sqrt_pos.mpr (by linarith)).ne', log_pow,
      log_sqrt h3n.le, log_sqrt (by linarith), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    field_simp
  rw [show sqrt (6 * Real.pi / exp 1) = sqrt (2 * Real.pi / exp 1) * sqrt 3 by
    rw [← sqrt_mul (by positivity)]; congr 1; ring]
  refine (orthogonal_sphereTorus_sharp_rate.2.mul hfac).congr'
    ((eventually_ge_atTop 3).mono fun n hn => ?_)
  have hrv := (unitSphereVolume_pos n).trans (orthogonal_sphereTorus_sharp_rate.1 n hn).2
  dsimp only [g]; rw [← mul_rpow (div_nonneg hrv.le (unitSphereVolume_pos n).le)
    (div_nonneg (pow_nonneg (sqrt_nonneg _) _) (sqrt_nonneg _)), div_mul_eq_mul_div, hratio n hn]

private lemma exists_shrink (n : ℕ) {V₀ V b B : ℝ} (hV : V₀ < V) (hb : b < B) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ V₀ < t ^ n * V ∧ b / t ^ 2 < B := by
  have hc1 : ContinuousAt (fun t : ℝ => t ^ n * V) 1 :=
    ((continuous_id.pow n).mul continuous_const).continuousAt
  have hc2 : ContinuousAt (fun t : ℝ => b / t ^ 2) 1 :=
    continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
    ((hc1.eventually (isOpen_Ioi.mem_nhds (by simpa using hV))).and
      (hc2.eventually (isOpen_Iio.mem_nhds (by simpa using hb))))
  have hm : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  have hd : dist (1 - min (δ / 2) (1 / 2)) 1 < δ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hm]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact ⟨1 - min (δ / 2) (1 / 2), by linarith [min_le_right (δ / 2) (1 / 2)],
    sub_lt_self 1 hm, (h hd).1, (h hd).2⟩

/-- Strict-inequality resolution of MathOverflow 314701 (`diam < π`, `scal > n(n-1)`, `Vol > ω`). -/
theorem mathoverflow_314701_strict (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : SecondCountableTopology M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (_ : IsFiniteMeasure μ) (s₁ : ℝ),
      IsRiemannianVolume n M μ ∧
      Metric.diam (Set.univ : Set M) < Real.pi ∧
      (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧
      HasCurvatureRegime n M 0 (s₁ / 2) s₁ ∧
      HasNonnegRicciAndScalarAtLeast n M ((n : ℝ) * ((n : ℝ) - 1)) ∧
      unitSphereVolume n < (μ Set.univ).toReal := by
  let _ : NeZero (n - 2) := ⟨by omega⟩; let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨t, ht0, ht1, hVt, _⟩ := exists_shrink n
    (permutohedral_manifold_amplification.1 n hn).2 zero_lt_one
  have hr := (sphereLattice_covering_law n hn (permutohedralLattice (n - 2) 1)).2.2.2
    (1 - t) (sub_pos.mpr ht1) (sub_lt_self 1 ht0)
  rw [perm_pi_vol hn, sub_sub_cancel] at hr
  obtain ⟨_, M, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, μ, i12, _, _, hd, _, hreg, hv, hV⟩ :=
    hr
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let s₁ := (n : ℝ) * ((n : ℝ) - 1) / t ^ 2
  have hs : (n : ℝ) * ((n : ℝ) - 1) < s₁ :=
    (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr
      (mul_lt_of_lt_one_right (mul_pos (by linarith) (by linarith))
      (by nlinarith only [ht0, ht1]))
  have hreg' : HasCurvatureRegime n M 0 (s₁ / 2) s₁ := by
    rwa [show (n : ℝ) * ((n : ℝ) - 1) / (2 * t ^ 2) = s₁ / 2 by dsimp only [s₁]; ring] at hreg
  exact ⟨M, i1, i7, i8, i2, i3, i4, i9, i10, i11, i5, i6, μ, i12, s₁, hv,
    hd.trans_lt (mul_lt_of_lt_one_left Real.pi_pos ht1), hs, hreg',
    hasNonnegRicciAndScalar_of_regime le_rfl hs.le hreg', hVt.trans_eq hV.symm⟩

/-- Affirmative resolution of MathOverflow 314701 for every dimension `n ≥ 3`. -/
theorem mathoverflow_314701 (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M),
      IsRiemannianVolume n M μ ∧
      Metric.diam (Set.univ : Set M) ≤ Real.pi ∧
      HasNonnegRicciAndScalarAtLeast n M ((n : ℝ) * ((n : ℝ) - 1)) ∧
      unitSphereVolume n < (μ Set.univ).toReal := by
  obtain ⟨M, i1, i2, i3, i4, i5, _, i6, i7, i8, i9, i10, μ, _, _, hv, hd, _, _, hc, hgt⟩ :=
    mathoverflow_314701_strict n hn
  exact ⟨M, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, μ, hv, hd.le, hc, hgt⟩

/-! ### Section 6: Positive Ricci curvature, round-sphere products, and Einstein pinching -/

/-- Optimal first squared-radius `x_+(p, q)` for two-sphere products `S^p(√x_+) × S^q(√y_+)`. -/
noncomputable def twoSphereOptX (p q : ℕ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) + (q : ℝ) - 1) +
    Real.sqrt ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ) - 1))) /
  (((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) - 1))

/-- Complementary optimal second squared-radius `y_+(p, q) = 1 - x_+(p, q)`. -/
noncomputable def twoSphereOptY (p q : ℕ) : ℝ := 1 - twoSphereOptX p q

/-- Normalized volume ratio `Vol(S^p(√x_+) × S^q(√y_+)) / Vol(S^{p+q})`. -/
noncomputable def twoSphereOptRatio (p q : ℕ) : ℝ :=
  (Real.sqrt (twoSphereOptX p q)) ^ p * (Real.sqrt (twoSphereOptY p q)) ^ q *
    unitSphereVolume p * unitSphereVolume q / unitSphereVolume (p + q)

/-- Exact volume of the canonical simply connected multi-sphere tower in dimension `n`. -/
noncomputable def multiSphereTowerVol (n : ℕ) : ℝ :=
  let r2 : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
  let k : ℕ := n / 2
  let u : ℝ := (1 - r2) / ((k : ℝ) - 1)
  if n % 2 = 0 then
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * (4 * Real.pi * u) ^ (k - 1)
  else
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * (4 * Real.pi * u) ^ (k - 2) *
      (2 * Real.pi ^ 2 * (Real.sqrt u) ^ 3)

private lemma realizesClosedRiem_sc {n : ℕ} {sc₁ sc₂ : Prop} {d a b s₀ V : ℝ}
    (h : RealizesClosedRiem n sc₁ d a b s₀ V) (hf : sc₂ → sc₁) :
    RealizesClosedRiem n sc₂ d a b s₀ V := by
  obtain ⟨N, M, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, μ, i12, hsc, hr⟩ := h
  exact ⟨N, M, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, μ, i12, fun x => hsc (hf x), hr⟩

open Real in
private lemma realizesClosedRiem_twoSphere {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y = 1) (ht : 0 < t) :
    RealizesClosedRiem (p + q) True (t * Real.pi)
      (min (((p : ℝ) - 1) / x) (((q : ℝ) - 1) / y) / t ^ 2)
      (max (((p : ℝ) - 1) / x) (((q : ℝ) - 1) / y) / t ^ 2)
      (((p : ℝ) * ((p : ℝ) - 1) / x + (q : ℝ) * ((q : ℝ) - 1) / y) / t ^ 2)
      (t ^ (p + q) * (sqrt x ^ p * sqrt y ^ q * unitSphereVolume p * unitSphereVolume q)) := by
  refine realizesClosedRiem_sc (sc₁ := 2 ≤ p ∧ 2 ≤ q) ?_ fun _ => ⟨hp, hq⟩
  convert realizesClosedRiem_prod
    (realizesClosedRiem_sphere p (by omega) (mul_pos ht (sqrt_pos.mpr hx)))
    (realizesClosedRiem_sphere q (by omega) (mul_pos ht (sqrt_pos.mpr hy))) using 1
  · rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hx.le, sq_sqrt hy.le,
      show Real.pi ^ 2 * (t ^ 2 * x) + Real.pi ^ 2 * (t ^ 2 * y) = (t * Real.pi) ^ 2 * (x + y) by
        ring, hxy, mul_one, sqrt_sq (mul_pos ht pi_pos).le]
  · rw [← min_div_div_right (sq_nonneg t)]
    simp only [mul_pow, sq_sqrt hx.le, sq_sqrt hy.le, div_div, mul_comm (t ^ 2)]
  · rw [← max_div_div_right (sq_nonneg t)]
    simp only [mul_pow, sq_sqrt hx.le, sq_sqrt hy.le, div_div, mul_comm (t ^ 2)]
  · simp only [mul_pow, sq_sqrt hx.le, sq_sqrt hy.le, add_div, div_div, mul_comm (t ^ 2)]
  · rw [mul_pow, mul_pow, pow_add]; ring

open Real in
private lemma realizesClosedRiem_sphereList :
    ∀ L : List (ℕ × ℝ), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) → ∃ a b : ℝ, 0 < a ∧
        RealizesClosedRiem (L.map Prod.fst).sum True
          (Real.pi * sqrt (L.map fun x => x.2 ^ 2).sum) a b
          (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum
          (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod
  | [], hne, _ => absurd rfl hne
  | [(m, r)], _, hL => by
    obtain ⟨hm, hr⟩ := hL (m, r) (List.mem_singleton_self _)
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨((m : ℝ) - 1) / r ^ 2, ((m : ℝ) - 1) / r ^ 2,
      div_pos (by linarith) (sq_pos_of_pos hr), ?_⟩
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.prod_cons, List.prod_nil, mul_one, sqrt_sq hr.le] using
      realizesClosedRiem_sc (realizesClosedRiem_sphere m (by omega) hr) fun _ => hm
  | (m, r) :: y :: rest, _, hL => by
    obtain ⟨hm, hr⟩ := hL (m, r) List.mem_cons_self; have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    obtain ⟨a', b', ha', htail⟩ := realizesClosedRiem_sphereList (y :: rest)
      (List.cons_ne_nil _ _) fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hnn : 0 ≤ ((y :: rest).map fun x => x.2 ^ 2).sum :=
      List.sum_nonneg fun _ ht => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht; positivity
    set tl := y :: rest
    refine ⟨min (((m : ℝ) - 1) / r ^ 2) a', max (((m : ℝ) - 1) / r ^ 2) b',
      lt_min (div_pos (by linarith) (sq_pos_of_pos hr)) ha', ?_⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    convert realizesClosedRiem_sc
      (realizesClosedRiem_prod (realizesClosedRiem_sphere m (by omega) hr) htail)
      (fun _ => ⟨hm, trivial⟩) using 1
    rw [mul_pow, mul_pow, sq_sqrt hnn, ← mul_add, sqrt_mul (sq_nonneg _), sqrt_sq pi_pos.le]

open Real in
/-- Low-dimension (`n ∈ {2, 3, 4}`) rigidity and extremal `S^2 × S^2` equality for sphere lists. -/
theorem roundSphere_product_low_dim_rigidity :
    (∀ (L : List (ℕ × ℝ)), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
      let n := (L.map Prod.fst).sum
      2 ≤ n → n ≤ 4 →
      (L.map fun x => x.2 ^ 2).sum ≤ 1 →
      (n : ℝ) * ((n : ℝ) - 1) ≤ (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum →
      (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤ unitSphereVolume n ∧
      (2 ≤ L.length →
        ((L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod = unitSphereVolume n ↔
          ∃ r₁ r₂ : ℝ, L = [(2, r₁), (2, r₂)] ∧ r₁ ^ 2 + r₂ ^ 2 = 1 ∧
            (r₁ ^ 2 = (3 + Real.sqrt 3) / 6 ∨ r₁ ^ 2 = (3 - Real.sqrt 3) / 6)))) ∧
    RealizesClosedRiem 4 True Real.pi (3 - Real.sqrt 3) (3 + Real.sqrt 3) 12
      (unitSphereVolume 4) := by
  refine ⟨?_, ?_⟩
  · intro L hne hL n _ hn4 hrad hscal
    rcases L with _ | ⟨⟨m₁, r₁⟩, _ | ⟨⟨m₂, r₂⟩, rest⟩⟩
    · exact absurd rfl hne
    · obtain ⟨_, hr₁⟩ := hL (m₁, r₁) List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.prod_cons, List.prod_nil, mul_one, n] at hrad ⊢
      exact ⟨mul_le_of_le_one_left (unitSphereVolume_pos m₁).le (pow_le_one₀ hr₁.le (by nlinarith)),
        fun h => by simp at h⟩
    · have h1 := hL (m₁, r₁) List.mem_cons_self
      have h2 := hL (m₂, r₂) (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases rest with _ | ⟨⟨m₃, r₃⟩, rest'⟩
      · simp only [n, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hn4
        obtain ⟨rfl, rfl⟩ : m₁ = 2 ∧ m₂ = 2 := ⟨by omega, by omega⟩
        simp only [n, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.prod_cons, List.prod_nil, mul_one, unitSphereVolume_two] at hrad hscal ⊢
        rw [show 2 + 2 = 4 from rfl, unitSphereVolume_four]; norm_num at hscal
        have hxy : 12 * (r₁ ^ 2 * r₂ ^ 2) ≤ 2 * (r₁ ^ 2 + r₂ ^ 2) := by
          rwa [div_add_div _ _ (sq_pos_of_pos h1.2).ne' (sq_pos_of_pos h2.2).ne',
            le_div_iff₀ (mul_pos (sq_pos_of_pos h1.2) (sq_pos_of_pos h2.2)),
            show 2 * r₂ ^ 2 + r₁ ^ 2 * 2 = 2 * (r₁ ^ 2 + r₂ ^ 2) by ring] at hscal
        have hpi2 := sq_pos_of_pos pi_pos; have hs3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
        refine ⟨by nlinarith, fun _ => ⟨fun heq => ?_, ?_⟩⟩
        · have h16 : r₁ ^ 2 * r₂ ^ 2 = 1 / 6 := by nlinarith
          have hs1 : r₁ ^ 2 + r₂ ^ 2 = 1 := by linarith
          refine ⟨r₁, r₂, rfl, hs1, ?_⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp
              (show (6 * r₁ ^ 2 - 3) ^ 2 = sqrt 3 ^ 2 by nlinarith) with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · rintro ⟨_, _, h, hsum, hroot⟩
          simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
          rcases h with ⟨rfl, rfl⟩
          have : r₁ ^ 2 * r₂ ^ 2 = 1 / 6 := by rcases hroot with hr | hr <;> nlinarith
          nlinarith
      · have := (hL (m₃, r₃) (by simp)).1
        simp only [n, List.map_cons, List.sum_cons] at hn4; omega
  · have hs3 : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hlt : sqrt 3 < 3 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hx : 0 < (3 + sqrt 3) / 6 := by positivity
    have hy : 0 < (3 - sqrt 3) / 6 := by linarith
    have hr1 : ((2 : ℝ) - 1) / ((3 + sqrt 3) / 6) = 3 - sqrt 3 := by
      rw [div_eq_iff hx.ne']; nlinarith
    have hr2 : ((2 : ℝ) - 1) / ((3 - sqrt 3) / 6) = 3 + sqrt 3 := by
      rw [div_eq_iff hy.ne']; nlinarith
    have hpr := realizesClosedRiem_twoSphere (p := 2) (q := 2) le_rfl le_rfl hx hy (by ring)
      zero_lt_one
    simp only [Nat.cast_ofNat, one_mul, one_pow, div_one, hr1, hr2,
      min_eq_left (show 3 - sqrt 3 ≤ 3 + sqrt 3 by linarith [sqrt_nonneg 3]),
      max_eq_right (show 3 - sqrt 3 ≤ 3 + sqrt 3 by linarith [sqrt_nonneg 3]),
      sq_sqrt hx.le, sq_sqrt hy.le, unitSphereVolume_two] at hpr
    convert hpr using 1
    · rw [show (2 : ℝ) * (2 - 1) / ((3 + sqrt 3) / 6) = 2 * ((2 - 1) / ((3 + sqrt 3) / 6))
          by ring, show (2 : ℝ) * (2 - 1) / ((3 - sqrt 3) / 6) =
          2 * ((2 - 1) / ((3 - sqrt 3) / 6)) by ring, hr1, hr2]; ring
    · rw [unitSphereVolume_four]; linarith [show (3 + sqrt 3) / 6 * ((3 - sqrt 3) / 6) *
        (4 * Real.pi) * (4 * Real.pi) = 8 / 3 * Real.pi ^ 2 by nlinarith only [hs3]]

open Real in
private lemma log_one_add_and_sub_bounds :
    (∀ t : ℝ, 0 ≤ t → t - t ^ 2 / 2 ≤ log (1 + t) ∧ log (1 + t) ≤ t - t ^ 2 / (2 * (1 + t))) ∧
    (∀ b : ℝ, 0 ≤ b → b < 1 → -b - b ^ 2 / 2 - b ^ 3 / (3 * (1 - b)) ≤ log (1 - b) ∧
      log (1 - b) ≤ -b - b ^ 2 / 2) := by
  have hm : ∀ {f f' : ℝ → ℝ} {x : ℝ}, 0 ≤ x → f 0 = 0 →
      (∀ u ∈ Icc 0 x, HasDerivAt f (f' u) u ∧ 0 ≤ f' u) → 0 ≤ f x := fun hx h0 h => h0 ▸
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 _)
      (fun u hu => (h u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (h u (interior_subset hu)).1.hasDerivWithinAt)
      (fun u hu => (h u (interior_subset hu)).2) (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hi : ∀ u : ℝ, HasDerivAt id 1 u := hasDerivAt_id
  refine ⟨fun t ht => ⟨sub_nonneg.mp <| hm (f := fun u => log (1 + u) - (u - u ^ 2 / 2))
        (f' := fun u => u ^ 2 / (1 + u)) ht (by norm_num) fun u hu => ?_,
      sub_nonneg.mp <| hm (f := fun u => u - u ^ 2 / (2 * (1 + u)) - log (1 + u))
        (f' := fun u => u ^ 2 / (2 * (1 + u) ^ 2)) ht (by norm_num) fun u hu => ?_⟩,
    fun b hb hb1 => ⟨(fun h : 0 ≤ log (1 - b) + b + b ^ 2 / 2 + b ^ 3 / (3 * (1 - b)) =>
        by linarith) <| hm (f := fun u => log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / (3 * (1 - u)))
          (f' := fun u => u ^ 3 / (3 * (1 - u) ^ 2)) hb (by norm_num) fun u hu => ?_,
      sub_nonneg.mp <| hm (f := fun u => -u - u ^ 2 / 2 - log (1 - u))
        (f' := fun u => u ^ 2 / (1 - u)) hb (by norm_num) fun u hu => ?_⟩⟩
  · have h1 : 0 < 1 + u := by linarith [hu.1]
    exact ⟨((((hi u).const_add 1).log h1.ne').sub ((hi u).sub
      ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv (by dsimp only [id]; field_simp; ring),
      by positivity⟩
  · have h1 : 0 < 1 + u := by linarith [hu.1]
    exact ⟨(((hi u).sub ((hasDerivAt_pow 2 u).div (((hi u).const_add 1).const_mul 2)
      (by positivity))).sub (((hi u).const_add 1).log h1.ne')).congr_deriv
      (by dsimp only [id]; field_simp; ring), by positivity⟩
  · have h1 : 0 < 1 - u := by linarith [hu.2]
    have hd := (hasDerivAt_const u (1 : ℝ)).sub (hi u)
    exact ⟨((((hd.log h1.ne').add (hi u)).add ((hasDerivAt_pow 2 u).div_const 2)).add
      ((hasDerivAt_pow 3 u).div (hd.const_mul 3) (by positivity))).congr_deriv
      (by dsimp only [id, Pi.sub_apply]; field_simp; ring),
      div_nonneg (pow_nonneg hu.1 3) (by positivity)⟩
  · have h1 : 0 < 1 - u := by linarith [hu.2]
    exact ⟨(((hi u).neg.sub ((hasDerivAt_pow 2 u).div_const 2)).sub
      (((hasDerivAt_const u (1 : ℝ)).sub (hi u)).log h1.ne')).congr_deriv
      (by dsimp only [id, Pi.sub_apply]; field_simp; ring), by positivity⟩

private lemma half_log_add_inv {t : ℝ} (ht : 0 < t) :
    1 / 2 - 1 / (4 * t) ≤ t / 2 * Real.log (1 + 1 / t) ∧
      t / 2 * Real.log (1 + 1 / t) ≤ 1 / 2 - 1 / (4 * (t + 1)) := by
  obtain ⟨h1, h2⟩ := log_one_add_and_sub_bounds.1 (1 / t) (by positivity)
  exact ⟨(by field_simp; ring : 1 / 2 - 1 / (4 * t) = _).le.trans
      (mul_le_mul_of_nonneg_left h1 (by positivity)),
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp; ring)⟩

open Real in
private lemma tendsto_log_o {g : ℕ → ℝ} (hg : Tendsto g atTop (nhds 0))
    (h0 : ∀ᶠ n in atTop, g n ≠ 0) :
    Tendsto (fun n => (log (1 + g n) - g n) / g n ^ 2) atTop (nhds (-1 / 2)) ∧
      Tendsto (fun n => log (1 + g n) / g n) atTop (nhds 1) := by
  have hq : Tendsto (fun n => (log (1 + g n) - g n) / g n ^ 2 + 1 / 2) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n => |g n|) ?_ (by simpa using hg.abs)
    filter_upwards [h0, hg.abs.eventually (isOpen_Iio.mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))]
      with n hn hlt
    have h2 : 0 < g n ^ 2 := sq_pos_of_ne_zero hn
    rw [Real.norm_eq_abs, show (log (1 + g n) - g n) / g n ^ 2 + 1 / 2 =
        (log (1 + g n) - g n + g n ^ 2 / 2) / g n ^ 2 by field_simp,
      abs_div, abs_of_pos h2, div_le_iff₀ h2]
    rcases le_or_gt 0 (g n) with hge | hneg
    · obtain ⟨h1, h3⟩ := log_one_add_and_sub_bounds.1 (g n) hge
      have hd : g n ^ 2 / 2 - g n ^ 2 / (2 * (1 + g n)) ≤ g n ^ 2 * g n := by
        rw [show g n ^ 2 / 2 - g n ^ 2 / (2 * (1 + g n)) = g n ^ 2 * g n / (2 * (1 + g n)) by
          field_simp; ring]
        exact div_le_self (mul_nonneg h2.le (by linarith)) (by linarith)
      rw [abs_of_nonneg hge, abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [abs_lt] at hlt
      obtain ⟨h1, h3⟩ := log_one_add_and_sub_bounds.2 (-g n) (by linarith) (by linarith)
      have hd : (-g n) ^ 3 / (3 * (1 + g n)) ≤ g n ^ 2 * -g n := by
        rw [show (-g n) ^ 3 = g n ^ 2 * -g n by ring]
        exact div_le_self (mul_nonneg h2.le (by linarith)) (by linarith)
      rw [show 1 - -g n = 1 + g n by ring, show (-g n) ^ 2 = g n ^ 2 by ring, neg_neg] at h1 h3
      rw [abs_of_neg hneg, abs_le]; exact ⟨by linarith, by linarith⟩
  have hq' : Tendsto (fun n => (log (1 + g n) - g n) / g n ^ 2) atTop (nhds (-1 / 2)) := by
    simpa only [add_sub_cancel_right, zero_sub, neg_div] using
      hq.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add (hg.mul hq')
  simp only [zero_mul, add_zero] at hl
  exact ⟨hq', hl.congr' (h0.mono fun n hn => by dsimp only []; field_simp; ring)⟩

open Real in
private lemma twoSph_basic (p q : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) :
    let pr : ℝ := p; let qr : ℝ := q; let nr : ℝ := pr + qr
    let a : ℝ := sqrt (qr / (pr * (nr - 1))); let b : ℝ := sqrt (pr / (qr * (nr - 1)))
    0 < twoSphereOptX p q ∧ 0 < twoSphereOptY p q ∧
      twoSphereOptX p q = pr / nr * (1 + a) ∧ twoSphereOptY p q = qr / nr * (1 - b) ∧
      0 < a ∧ a < 1 / sqrt 2 ∧ 0 < b ∧ b < 1 ∧ pr * a = qr * b ∧
      pr * a ^ 2 = qr / (nr - 1) ∧ qr * b ^ 2 = pr / (nr - 1) ∧
      pr * (pr - 1) / twoSphereOptX p q + qr * (qr - 1) / twoSphereOptY p q = nr * (nr - 1) := by
  intro pr qr nr a b
  have hp2 : (2 : ℝ) ≤ pr := Nat.ofNat_le_cast.mpr hp; have hqp : pr ≤ qr := Nat.cast_le.mpr hq
  have hp0 : 0 < pr := by linarith
  have hq0 : 0 < qr := by linarith
  have hn1 : 0 < nr - 1 := by dsimp only [nr]; linarith
  have hnr : 0 < nr := by linarith
  have hs : ∀ {u v : ℝ}, 0 < u → sqrt (u * v * (nr - 1)) =
      u * (nr - 1) * sqrt (v / (u * (nr - 1))) := fun {u v} hu => by
    rw [show u * (nr - 1) * sqrt (v / (u * (nr - 1))) =
        sqrt ((u * (nr - 1)) ^ 2) * sqrt (v / (u * (nr - 1))) by
      rw [sqrt_sq (mul_pos hu hn1).le], ← sqrt_mul (sq_nonneg _)]
    congr 1; rw [sq, mul_assoc (u * (nr - 1)), mul_div_cancel₀ _ (mul_pos hu hn1).ne']; ring
  have hpa : pr * a = qr * b := mul_left_cancel₀ hn1.ne' <| by
    have := hs (v := qr) hp0; have := (mul_comm pr qr ▸ hs (v := pr) hq0); linarith
  have hx_eq : twoSphereOptX p q = pr / nr * (1 + a) := by
    unfold twoSphereOptX
    change (pr * (nr - 1) + sqrt (pr * qr * (nr - 1))) / (nr * (nr - 1)) = _
    rw [hs hp0]; dsimp only [a]; field_simp
  have hy_eq : twoSphereOptY p q = qr / nr * (1 - b) := by
    unfold twoSphereOptY; rw [hx_eq]; have : pr + qr = nr := rfl; field_simp; linarith
  have ha_lt : a < 1 / sqrt 2 := by
    rw [one_div, ← sqrt_inv]; exact sqrt_lt_sqrt (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by
        have hp2 : (2 : ℝ) ≤ p := by linarith
        have hq2 : (2 : ℝ) ≤ q := by linarith
        dsimp only [nr]; nlinarith only [hp2, hq2]))
  have hb_lt : b < 1 := by
    simpa using sqrt_lt_sqrt (by positivity)
      ((div_lt_one (by positivity)).mpr (by
        have hp2 : (2 : ℝ) ≤ p := by linarith
        have hq2 : (2 : ℝ) ≤ q := by linarith
        dsimp only [nr]; nlinarith only [hp2, hq2]))
  have hab : (nr - 1) * (a * b) = 1 := by
    rw [← sqrt_mul (by positivity), show qr / (pr * (nr - 1)) * (pr / (qr * (nr - 1))) =
      (1 / (nr - 1)) ^ 2 by field_simp, sqrt_sq (by positivity), mul_one_div_cancel hn1.ne']
  refine ⟨hx_eq ▸ by positivity, hy_eq ▸ mul_pos (by positivity) (by linarith), hx_eq, hy_eq,
    by positivity, ha_lt, by positivity, hb_lt, hpa,
    by dsimp only [a]; rw [sq_sqrt (by positivity)]; field_simp,
    by dsimp only [b]; rw [sq_sqrt (by positivity)]; field_simp, ?_⟩
  have : 0 < 1 - b := by linarith
  have : 0 < 1 + a := by positivity
  rw [hx_eq, hy_eq, show pr * (pr - 1) / (pr / nr * (1 + a)) + qr * (qr - 1) / (qr / nr * (1 - b)) =
    nr * (((pr - 1) * (1 - b) + (qr - 1) * (1 + a)) / ((1 + a) * (1 - b))) by field_simp]
  congr 1; rw [div_eq_iff (by positivity)]; dsimp only [nr] at hab ⊢; nlinarith

open Real in
private lemma twoSph_logR (p q : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) :
    let pr : ℝ := p; let qr : ℝ := q; let nr : ℝ := pr + qr
    let a : ℝ := sqrt (qr / (pr * (nr - 1))); let b : ℝ := sqrt (pr / (qr * (nr - 1)))
    let core : ℝ := log 2 / 2 + 1 / 2 + nr / 2 * log (1 + 1 / nr) -
      pr / 2 * log (1 + 1 / pr) - qr / 2 * log (1 + 1 / qr) +
      pr / 2 * log (1 + a) + qr / 2 * log (1 - b)
    core - 1 / (6 * (pr + 1)) - 1 / (6 * (qr + 1)) ≤ log (twoSphereOptRatio p q) ∧
      log (twoSphereOptRatio p q) ≤ core + 1 / (6 * (nr + 1)) := by
  intro pr qr nr a b core
  obtain ⟨hx0, hy0, hx_eq, hy_eq, ha0, _, _, hb_lt, _⟩ := twoSph_basic p q hp hq
  have hp0 : 0 < pr := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 < qr := Nat.cast_pos.mpr (by omega); have hn0 : 0 < nr := add_pos hp0 hq0
  obtain ⟨hgn_lo, hgn_hi⟩ := log_Gamma_half_bounds (p + q + 1) (by omega)
  obtain ⟨hgp_lo, hgp_hi⟩ := log_Gamma_half_bounds (p + 1) (by omega)
  obtain ⟨hgq_lo, hgq_hi⟩ := log_Gamma_half_bounds (q + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hgn_lo hgn_hi hgp_lo hgp_hi hgq_lo hgq_hi
  have hexp : log (twoSphereOptRatio p q) =
      log 2 + log Real.pi / 2 + pr / 2 * log (twoSphereOptX p q) +
      qr / 2 * log (twoSphereOptY p q) + log (Gamma ((nr + 1) / 2)) -
      log (Gamma ((pr + 1) / 2)) - log (Gamma ((qr + 1) / 2)) := by
    unfold twoSphereOptRatio
    have hvp := unitSphereVolume_pos p; have hvq := unitSphereVolume_pos q
    rw [log_div (by positivity) (unitSphereVolume_pos _).ne', log_mul (by positivity) hvq.ne',
      log_mul (by positivity) hvp.ne', log_mul (by positivity) (by positivity),
      log_unitSphereVolume, log_unitSphereVolume, log_unitSphereVolume, Nat.cast_add,
      log_pow, log_pow, log_sqrt hx0.le, log_sqrt hy0.le]; dsimp only [pr, qr, nr]; ring
  have h1t : ∀ {t : ℝ}, 0 < t → log (1 + 1 / t) = log (t + 1) - log t := fun {t} ht => by
    rw [show 1 + 1 / t = (t + 1) / t by field_simp, log_div (by linarith) ht.ne']
  let S (t : ℝ) := log (2 * Real.pi) / 2 + ((t + 1) / 2 - 1 / 2) * log ((t + 1) / 2) - (t + 1) / 2
  have hcid : log 2 + log Real.pi / 2 + pr / 2 * log (twoSphereOptX p q) +
      qr / 2 * log (twoSphereOptY p q) + S nr - S pr - S qr = core := by
    dsimp only [core, S]
    rw [hx_eq, hy_eq, log_mul (by positivity) (by linarith), log_mul (by positivity) (by linarith),
      log_div hp0.ne' hn0.ne', log_div hq0.ne' hn0.ne', log_div (by linarith) two_ne_zero,
      log_div (by linarith) two_ne_zero, log_div (by linarith) two_ne_zero,
      log_mul two_ne_zero pi_pos.ne', h1t hn0, h1t hp0, h1t hq0]; dsimp only [nr]; ring
  dsimp only [S, pr, qr, nr] at hcid hexp ⊢; rw [hexp]; exact ⟨by linarith, by linarith⟩

private lemma twoSphereOptRatio_pos {p q : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) :
    0 < twoSphereOptRatio p q := by
  obtain ⟨hx0, hy0, _⟩ := twoSph_basic p q hp hq; unfold twoSphereOptRatio
  have := unitSphereVolume_pos p; have := unitSphereVolume_pos q
  have := unitSphereVolume_pos (p + q); positivity

open Real in
private lemma twoSph_part1 (p q : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) :
    0 < twoSphereOptX p q ∧ 0 < twoSphereOptY p q ∧ twoSphereOptX p q + twoSphereOptY p q = 1 ∧
      (p : ℝ) * ((p : ℝ) - 1) / twoSphereOptX p q + (q : ℝ) * ((q : ℝ) - 1) / twoSphereOptY p q =
        ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) ∧ twoSphereOptRatio p q < 3 / 2 := by
  obtain ⟨hx0, hy0, _, _, ha0, ha_lt, hb0, hb_lt, hpa, hpa2, hqb2, hsc⟩ := twoSph_basic p q hp hq
  refine ⟨hx0, hy0, by unfold twoSphereOptY; ring, by simpa only [Nat.cast_add] using hsc, ?_⟩
  have hhi := (twoSph_logR p q hp hq).2; let pr : ℝ := p; let qr : ℝ := q; let nr : ℝ := pr + qr
  let a : ℝ := sqrt (qr / (pr * (nr - 1))); let b : ℝ := sqrt (pr / (qr * (nr - 1)))
  have hp2 : (2 : ℝ) ≤ pr := Nat.ofNat_le_cast.mpr hp; have hqp : pr ≤ qr := Nat.cast_le.mpr hq
  have hp0 : 0 < pr := by linarith
  have hq0 : 0 < qr := by linarith
  have hn1 : 0 < nr - 1 := by dsimp only [nr]; linarith
  have htlog : ∀ t : ℝ, 2 ≤ t → 2 * log (3 / 2) ≤ t * log (1 + 1 / t) := fun t ht => by
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
      (show (3 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (sub_nonneg.mpr ((div_le_one (by linarith)).mpr ht)) (by positivity)
      (sub_add_cancel 1 (2 / t))
    simp only [smul_eq_mul, log_one, mul_zero, zero_add,
      show (1 - 2 / t) * 1 + 2 / t * (3 / 2) = 1 + 1 / t by field_simp; ring] at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ t)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by linarith)] at this
  have hs2_lt : sqrt 2 < 1.4143 :=
    (sqrt_lt_sqrt zero_le_two (by norm_num)).trans_eq (sqrt_sq (by norm_num))
  have h1a : 2 - sqrt 2 ≤ 1 / (1 + a) := (le_div_iff₀ (by linarith)).mpr <|
    (mul_le_mul_of_nonneg_left (show 1 + a ≤ 1 + 1 / sqrt 2 by linarith) (by linarith)).trans_eq <|
      by rw [one_add_div (by positivity), mul_div_assoc', div_eq_iff (by positivity)]
         have h2s := sq_sqrt (zero_le_two (α := ℝ)); nlinarith only [h2s]
  have hab : pr / 2 * log (1 + a) + qr / 2 * log (1 - b) ≤ -(2 - sqrt 2) / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_and_sub_bounds.1 a ha0.le).2 (half_pos hp0).le
    have h2 := mul_le_mul_of_nonneg_left (log_one_add_and_sub_bounds.2 b hb0.le hb_lt).2
      (half_pos hq0).le
    have hs : pr / 2 * (a - a ^ 2 / (2 * (1 + a))) + qr / 2 * (-b - b ^ 2 / 2) =
        -(qr * (1 / (1 + a)) + pr) / (4 * (nr - 1)) := by
      rw [show pr / 2 * (a - a ^ 2 / (2 * (1 + a))) + qr / 2 * (-b - b ^ 2 / 2) =
          (pr * a - qr * b) / 2 - (pr * a ^ 2 * (1 / (1 + a)) + qr * b ^ 2) / 4 by field_simp; ring,
        hpa, sub_self, zero_div, zero_sub, hpa2, hqb2]; dsimp only [pr, qr, nr]; field_simp
    have hge : (2 - sqrt 2) * (nr - 1) ≤ qr * (1 / (1 + a)) + pr := by
      have : (1 : ℝ) < sqrt 2 := by simpa using sqrt_lt_sqrt zero_le_one one_lt_two
      rw [show (2 - sqrt 2) * (nr - 1) = (2 - sqrt 2) * qr + (2 - sqrt 2) * pr - (2 - sqrt 2) by
        dsimp only [nr]; ring]
      linarith [mul_le_mul_of_nonneg_left h1a hq0.le,
        mul_le_mul_of_nonneg_right (show 2 - sqrt 2 ≤ 1 by linarith) hp0.le]
    have hq := div_le_div_of_nonneg_right hge (show 0 ≤ 4 * (nr - 1) by positivity)
    rw [show (2 - sqrt 2) * (nr - 1) / (4 * (nr - 1)) = (2 - sqrt 2) / 4 by field_simp] at hq
    rw [neg_div] at hs ⊢; linarith
  have hl32 : (0.4007 : ℝ) < log (3 / 2) := by
    rw [show (3 / 2 : ℝ) = (1 + 1 / 5) ^ 2 * (1 + 1 / 24) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
    linarith [(log_one_add_and_sub_bounds.1 (1 / 5) (by norm_num)).1,
      (log_one_add_and_sub_bounds.1 (1 / 24) (by norm_num)).1]
  have hrem : 1 / (6 * (nr + 1)) ≤ 1 / (4 * (nr + 1)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hnl := (half_log_add_inv (show 0 < nr by linarith)).2
  have hpl := htlog pr hp2; have hql := htlog qr (hp2.trans hqp)
  refine (log_lt_log_iff (twoSphereOptRatio_pos hp hq) (by norm_num)).mp ?_
  dsimp only [pr, qr, nr, a, b] at hhi hab hrem hnl hpl hql; linarith [log_two_lt_d9]

open Real in
private lemma twoSph_gt1 (p q : ℕ) (hp : 2 ≤ p) (hq : p ≤ q) (hne : (p, q) ≠ (2, 2)) :
    1 < twoSphereOptRatio p q := by
  by_cases h23 : p = 2 ∧ q = 3
  · rcases h23 with ⟨rfl, rfl⟩
    have hs : sqrt ((2 : ℝ) * 3 * (2 + 3 - 1)) = 2 * sqrt 6 := by
      rw [show (2 : ℝ) * 3 * (2 + 3 - 1) = 2 ^ 2 * 6 by norm_num, sqrt_mul (by norm_num),
        sqrt_sq zero_le_two]
    have hs6 : sqrt 6 ^ 2 = 6 := sq_sqrt (by norm_num)
    have hlt : sqrt 6 < 5 / 2 :=
      (sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (sqrt_sq (by norm_num))
    have hx : twoSphereOptX 2 3 = (4 + sqrt 6) / 10 := by
      unfold twoSphereOptX; simp only [Nat.cast_ofNat, hs]; ring
    have hy : twoSphereOptY 2 3 = (6 - sqrt 6) / 10 := by unfold twoSphereOptY; rw [hx]; ring
    have hy0 : 0 < (6 - sqrt 6) / 10 := by linarith
    unfold twoSphereOptRatio; rw [hx, hy, unitSphereVolume_two, unitSphereVolume_three,
      unitSphereVolume_five, sq_sqrt (by positivity), pow_succ (sqrt _), sq_sqrt hy0.le,
      one_lt_div (by positivity), show (4 + sqrt 6) / 10 *
        ((6 - sqrt 6) / 10 * sqrt ((6 - sqrt 6) / 10)) * (4 * Real.pi) * (2 * Real.pi ^ 2) =
        8 * ((4 + sqrt 6) / 10) * ((6 - sqrt 6) / 10) * sqrt ((6 - sqrt 6) / 10) * Real.pi ^ 3 by
        ring]
    refine lt_mul_of_one_lt_left (by positivity) ((abs_lt_of_sq_lt_sq' ?_ (by positivity)).2)
    have h1 : (4 + sqrt 6) * (6 - sqrt 6) = 18 + 2 * sqrt 6 := by linarith
    have h2 : (18 + 2 * sqrt 6) ^ 2 = 348 + 72 * sqrt 6 := by linarith
    rw [mul_pow, sq_sqrt hy0.le, show (8 * ((4 + sqrt 6) / 10) * ((6 - sqrt 6) / 10)) ^ 2 =
      4 / 625 * ((4 + sqrt 6) * (6 - sqrt 6)) ^ 2 by ring, h1, h2]; linarith [sqrt_nonneg 6]
  · by_cases h33 : p = 3 ∧ q = 3
    · rcases h33 with ⟨rfl, rfl⟩
      have hxy : twoSphereOptX 3 3 * twoSphereOptY 3 3 = 1 / 5 := by
        unfold twoSphereOptY twoSphereOptX; simp only [Nat.cast_ofNat]
        rw [show (3 : ℝ) * 3 * (3 + 3 - 1) = 45 by norm_num]
        have h45 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 45); nlinarith only [h45]
      unfold twoSphereOptRatio
      rw [← mul_pow, ← sqrt_mul (twoSph_basic 3 3 (by omega) le_rfl).1.le, hxy, pow_succ,
        sq_sqrt (by norm_num), sqrt_div zero_le_one, sqrt_one, unitSphereVolume_three,
        unitSphereVolume_six, one_lt_div (by positivity),
        show (1 / 5 : ℝ) * (1 / sqrt 5) * (2 * Real.pi ^ 2) * (2 * Real.pi ^ 2) =
          16 / 15 * Real.pi ^ 3 * (3 * Real.pi / (4 * sqrt 5)) by field_simp; ring]
      exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div (by positivity)).mpr
        (abs_lt_of_sq_lt_sq' (by
          rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]; nlinarith only [pi_gt_d2])
          (by positivity)).2)
    · obtain ⟨_, _, _, _, ha0, _, hb0, hb_lt, hpa, hpa2, hqb2, _⟩ := twoSph_basic p q hp hq
      have hlo := (twoSph_logR p q hp hq).1
      let pr : ℝ := p; let qr : ℝ := q; let nr : ℝ := pr + qr
      let a : ℝ := sqrt (qr / (pr * (nr - 1))); let b : ℝ := sqrt (pr / (qr * (nr - 1)))
      have hp2 : (2 : ℝ) ≤ pr := Nat.ofNat_le_cast.mpr hp; have hqp : pr ≤ qr := Nat.cast_le.mpr hq
      have hp0 : 0 < pr := by linarith
      have hq0 : 0 < qr := by linarith
      have hn1 : 0 < nr - 1 := by dsimp only [nr]; linarith
      have hab : -1 / 4 - 1 / (4 * (nr - 1)) - pr * b / (6 * (nr - 1) * (1 - b)) ≤
          pr / 2 * log (1 + a) + qr / 2 * log (1 - b) := by
        have h1 := mul_le_mul_of_nonneg_left (log_one_add_and_sub_bounds.1 a ha0.le).1
          (half_pos hp0).le
        have h2 := mul_le_mul_of_nonneg_left (log_one_add_and_sub_bounds.2 b hb0.le hb_lt).1
          (half_pos hq0).le
        have : 1 - b ≠ 0 := by linarith
        have hid : pr / 2 * (a - a ^ 2 / 2) + qr / 2 * (-b - b ^ 2 / 2 - b ^ 3 / (3 * (1 - b))) =
            -1 / 4 - 1 / (4 * (nr - 1)) - pr * b / (6 * (nr - 1) * (1 - b)) := by
          rw [show pr / 2 * (a - a ^ 2 / 2) + qr / 2 * (-b - b ^ 2 / 2 - b ^ 3 / (3 * (1 - b))) =
              (pr * a - qr * b) / 2 - (pr * a ^ 2 + qr * b ^ 2) / 4 -
                qr * b ^ 2 * b / (6 * (1 - b)) by field_simp; ring,
            hpa, sub_self, zero_div, zero_sub, hpa2, hqb2, ← add_div, add_comm qr]
          dsimp only [pr, qr, nr] at hn1 ⊢; have := hn1.ne'; field_simp; ring
        linarith
      let rhs : ℝ := (23 / 240 : ℝ) + 1 / (12 * (pr + 1)) + 1 / (12 * (qr + 1)) -
        1 / (4 * nr) - 1 / (4 * (nr - 1))
      have hpoly : pr * b / (6 * (nr - 1) * (1 - b)) < rhs := by
        by_cases hn8 : 8 ≤ p + q
        · have hn8r : (8 : ℝ) ≤ nr := by dsimp only [nr, pr, qr]; exact_mod_cast hn8
          have hcv : 1 / (3 * (nr + 2)) ≤ 1 / (12 * (pr + 1)) + 1 / (12 * (qr + 1)) := by
            rw [div_add_div _ _ (by linarith) (by linarith),
              div_le_div_iff₀ (by linarith) (by positivity)]
            dsimp only [nr]; nlinarith only [sq_nonneg (qr - pr)]
          have hbu : b < 5 / 13 := (sqrt_lt_sqrt (by positivity) ((div_lt_iff₀ (by positivity)).mpr
            (by dsimp only [nr]; nlinarith only [hp2, hqp, hn8r]))).trans_eq (sqrt_sq (by norm_num))
          have htm : pr * b / (6 * (nr - 1) * (1 - b)) ≤ 5 * nr / (96 * (nr - 1)) := by
            rw [← div_mul_div_comm]
            refine (mul_le_mul (div_le_div_of_nonneg_right
              (show pr ≤ nr / 2 by dsimp only [nr]; linarith) (by positivity))
              (show b / (1 - b) ≤ 5 / 8 from (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
                (by linarith)) (by positivity) (by positivity)).trans_eq (by field_simp; ring)
          have hnr0 : 0 < nr := by linarith
          set t := nr - 8; have ht : 0 ≤ t := sub_nonneg.mpr hn8r
          have hrat : 0 < (23 / 240 : ℝ) + 1 / (3 * (nr + 2)) - 1 / (4 * nr) -
              1 / (4 * (nr - 1)) - 5 * nr / (96 * (nr - 1)) := by
            rw [show (23 / 240 : ℝ) + 1 / (3 * (nr + 2)) - 1 / (4 * nr) - 1 / (4 * (nr - 1)) -
              5 * nr / (96 * (nr - 1)) = (7 * t ^ 3 + 140 * t ^ 2 + 692 * t + 240) /
                (160 * nr * (nr - 1) * (nr + 2)) by dsimp only [t]; field_simp; ring]
            exact div_pos (by linarith [pow_nonneg ht 3, sq_nonneg t]) (by positivity)
          dsimp only [rhs]; linarith
        · have hfin : ∀ c : ℝ, 0 < c → c < 1 → pr / (qr * (nr - 1)) < c ^ 2 →
              pr * c / (6 * (nr - 1) * (1 - c)) < rhs → pr * b / (6 * (nr - 1) * (1 - b)) < rhs :=
            fun c hc hc1 hbc hr => lt_trans (by
              have hlt : b < c := (sqrt_lt_sqrt (by positivity) hbc).trans_eq (sqrt_sq hc.le)
              rw [div_lt_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr hb_lt))
                (mul_pos (by positivity) (sub_pos.mpr hc1))]
              linarith [mul_lt_mul_of_pos_left hlt (mul_pos hp0 hn1)]) hr
          have : ¬(p = 2 ∧ q = 2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          rcases (by omega : p = 2 ∧ q = 4 ∨ p = 2 ∧ q = 5 ∨ p = 3 ∧ q = 4) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hfin (1 / 3) (by norm_num) (by norm_num) (by norm_num [pr, qr, nr])
              (by norm_num [rhs, pr, qr, nr])
          · exact hfin (3 / 10) (by norm_num) (by norm_num) (by norm_num [pr, qr, nr])
              (by norm_num [rhs, pr, qr, nr])
          · exact hfin (9 / 25) (by norm_num) (by norm_num) (by norm_num [pr, qr, nr])
              (by norm_num [rhs, pr, qr, nr])
      rw [← log_lt_log_iff zero_lt_one (twoSphereOptRatio_pos hp hq), log_one]
      have hnl := (half_log_add_inv (show 0 < nr by linarith)).1
      have hpl := (half_log_add_inv hp0).2; have hql := (half_log_add_inv hq0).2
      have h12 : ∀ x : ℝ, 1 / (4 * x) - 1 / (6 * x) = 1 / (12 * x) := fun x => by ring
      have := h12 (p + 1); have := h12 (q + 1)
      dsimp only [rhs, pr, qr, nr, a, b] at hlo hab hpoly hnl hpl hql; linarith [log_two_gt_d9]

open Real in
private lemma twoSph_log_lim :
    Tendsto (fun q : ℕ => log (twoSphereOptRatio 2 q)) atTop
      (nhds (log 2 + log (2 + sqrt 2) - (1 + 1 / sqrt 2))) := by
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hrat : Tendsto (fun q : ℕ => (q : ℝ) / (2 * ((q : ℝ) + 1))) atTop (nhds (1 / 2)) :=
    ((tendsto_nat_rat 0 1).div_const 2).congr fun _ => by simp only [add_zero, div_div, mul_comm]
  have hs2 : 2 * sqrt (1 / 2) = sqrt 2 := by
    rw [one_div, sqrt_inv, mul_inv_eq_iff_eq_mul₀ (by positivity)]
    have h2s := sq_sqrt (zero_le_two (α := ℝ)); nlinarith only [h2s]
  have ht1 : Tendsto (fun q : ℕ => log (2 + 2 * sqrt ((q : ℝ) / (2 * ((q : ℝ) + 1)))))
      atTop (nhds (log (2 + sqrt 2))) := by
    rw [← hs2]; exact (continuousAt_log (by positivity)).tendsto.comp
      (tendsto_const_nhds.add ((continuous_sqrt.continuousAt.tendsto.comp hrat).const_mul 2))
  have ht2 : Tendsto (fun q : ℕ => log (((q : ℝ) + 1) / ((q : ℝ) + 2))) atTop (nhds 0) :=
    log_one ▸ (continuousAt_log one_ne_zero).tendsto.comp (tendsto_nat_rat 1 2)
  have ht3 : Tendsto (fun q : ℕ => (q : ℝ) / 2 * log ((q : ℝ) / ((q : ℝ) + 2)))
      atTop (nhds (-1)) :=
    (tendsto_log_o (by simpa using hinv.const_mul 2 : Tendsto (fun q : ℕ => 2 * (1 / (q : ℝ)))
        atTop (nhds 0)) ((eventually_ge_atTop 1).mono fun q hq => by positivity)).2.neg.congr'
      ((eventually_ge_atTop 1).mono fun q hq => by
        have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq; dsimp only []
        rw [show (q : ℝ) / ((q : ℝ) + 2) = (1 + 2 * (1 / (q : ℝ)))⁻¹ by field_simp, log_inv]
        field_simp)
  let b : ℕ → ℝ := fun q => sqrt (2 / ((q : ℝ) * ((q : ℝ) + 1)))
  have hqb : Tendsto (fun q : ℕ => (q : ℝ) / 2 * b q) atTop (nhds (1 / sqrt 2)) := by
    rw [one_div, ← sqrt_inv, ← one_div]
    refine (continuous_sqrt.continuousAt.tendsto.comp hrat).congr'
      ((eventually_ge_atTop 1).mono fun q hq => ?_)
    have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; dsimp only [b, Function.comp_apply]
    rw [← sqrt_sq (show 0 ≤ (q : ℝ) / 2 by positivity), ← sqrt_mul (by positivity)]
    congr 1; field_simp
  have hbz : Tendsto (fun q : ℕ => -b q) atTop (nhds 0) :=
    (show Tendsto (fun q : ℕ => -(2 * (1 / (q : ℝ)) * ((q : ℝ) / 2 * b q))) atTop (nhds 0) by
      simpa using ((hinv.const_mul 2).mul hqb).neg).congr'
      ((eventually_ge_atTop 1).mono fun q hq => by
        dsimp only []
        rw [show -(2 * (1 / (q : ℝ)) * ((q : ℝ) / 2 * b q)) = -((q : ℝ) / (q : ℝ) * b q) by ring,
          div_self (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)), one_mul])
  have ht4 : Tendsto (fun q : ℕ => (q : ℝ) / 2 * log (1 - b q)) atTop (nhds (-(1 / sqrt 2))) := by
    have h1 := (hqb.mul (tendsto_log_o hbz ((eventually_ge_atTop 1).mono fun q hq =>
      neg_ne_zero.mpr (by have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity))).2).neg
    rw [mul_one] at h1; refine h1.congr' ((eventually_ge_atTop 1).mono fun q hq => ?_)
    have hb0 : 0 < b q := by have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity
    dsimp only [Pi.neg_apply]
    rw [sub_eq_add_neg, div_neg, mul_neg, neg_neg, mul_assoc, mul_div_cancel₀ _ hb0.ne']
  have hsum := ((((tendsto_const_nhds (x := log 2)).add ht1).add ht2).add ht3).add ht4
  simp only [add_zero, ← sub_eq_add_neg, sub_sub] at hsum
  refine hsum.congr' ((eventually_ge_atTop 3).mono fun q hq => ?_)
  obtain ⟨hx0, hy0, hx_eq, hy_eq, _, _, _, hb_lt, _⟩ := twoSph_basic 2 q le_rfl (by omega)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega); have hvs := (unitSphereVolume_pos q).ne'
  have hb1 : sqrt (2 / ((q : ℝ) * ((q : ℝ) + 1))) < 1 := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + q - 1 = (q : ℝ) + 1 by ring] using hb_lt
  dsimp only [b]; unfold twoSphereOptRatio
  rw [unitSphereVolume_two, add_comm 2 q, unitSphereVolume_add_two, sq_sqrt hx0.le,
    show twoSphereOptX 2 q * sqrt (twoSphereOptY 2 q) ^ q * (4 * Real.pi) * unitSphereVolume q /
      (2 * Real.pi / ((q : ℝ) + 1) * unitSphereVolume q) =
      2 * (twoSphereOptX 2 q * ((q : ℝ) + 1)) * sqrt (twoSphereOptY 2 q) ^ q by field_simp; ring,
    log_mul (by positivity) (by positivity), log_mul two_ne_zero (by positivity),
    log_pow, log_sqrt hy0.le, hx_eq, hy_eq]
  simp only [Nat.cast_ofNat, show (2 : ℝ) + q = (q : ℝ) + 2 by ring,
    show (q : ℝ) + 2 - 1 = (q : ℝ) + 1 by ring]
  rw [show 2 / ((q : ℝ) + 2) * (1 + sqrt ((q : ℝ) / (2 * ((q : ℝ) + 1)))) * ((q : ℝ) + 1) =
      (2 + 2 * sqrt ((q : ℝ) / (2 * ((q : ℝ) + 1)))) * (((q : ℝ) + 1) / ((q : ℝ) + 2)) by ring,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by linarith)]; ring

open Real in
/-- Complete two-sphere product dichotomy, rational `n = 5` witness, ceiling, and `p = 2` limit. -/
theorem twoSphere_product_dichotomy :
    (∀ p q : ℕ, 2 ≤ p → p ≤ q →
      0 < twoSphereOptX p q ∧ 0 < twoSphereOptY p q ∧
      twoSphereOptX p q + twoSphereOptY p q = 1 ∧
      (p : ℝ) * ((p : ℝ) - 1) / twoSphereOptX p q +
        (q : ℝ) * ((q : ℝ) - 1) / twoSphereOptY p q =
        ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) ∧
      twoSphereOptRatio p q < 3 / 2) ∧
    (∀ p q : ℕ, 2 ≤ p → p ≤ q → (p, q) ≠ (2, 2) →
      1 < twoSphereOptRatio p q ∧
      ∃ r_lo r_hi s₁ d V : ℝ,
        0 < r_lo ∧ d < Real.pi ∧
        ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) < s₁ ∧
        unitSphereVolume (p + q) < V ∧
        RealizesClosedRiem (p + q) True d r_lo r_hi s₁ V) ∧
    (RealizesClosedRiem 5 True Real.pi (3 / 2) 6 21 (16 / (9 * Real.sqrt 3) * Real.pi ^ 3) ∧
      unitSphereVolume 5 < 16 / (9 * Real.sqrt 3) * Real.pi ^ 3) ∧
    Tendsto (fun q : ℕ => twoSphereOptRatio 2 q) atTop
      (nhds (2 * (2 + Real.sqrt 2) * Real.exp (-(1 + 1 / Real.sqrt 2)))) := by
  refine ⟨twoSph_part1, fun p q hp hq hne => ?_, ⟨?_, ?_⟩, ?_⟩
  · have hR := twoSph_gt1 p q hp hq hne; obtain ⟨hx0, hy0, hxy1, hsc, _⟩ := twoSph_part1 p q hp hq
    obtain ⟨t, ht0, ht1, hVt, _⟩ := exists_shrink (p + q)
      ((one_lt_div (unitSphereVolume_pos (p + q))).mp hR) zero_lt_one
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp]
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ q by exact_mod_cast hp.trans hq]
    have hnn : (0 : ℝ) < ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) := by
      have h4 : (4 : ℝ) ≤ (p + q : ℕ) := by exact_mod_cast (show 4 ≤ p + q by omega)
      nlinarith only [h4]
    have hpr := hsc ▸ realizesClosedRiem_twoSphere hp (hp.trans hq) hx0 hy0 hxy1 ht0
    exact ⟨hR, _, _, _, _, _, div_pos (lt_min (div_pos hp1 hx0) (div_pos hq1 hy0))
        (sq_pos_of_pos ht0), mul_lt_of_lt_one_left pi_pos ht1,
      (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr
        (mul_lt_of_lt_one_right hnn (by nlinarith only [ht0, ht1])), hVt, hpr⟩
  · convert realizesClosedRiem_twoSphere (p := 2) (q := 3) le_rfl (by omega)
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
      zero_lt_one using 1 <;> norm_num
    rw [div_pow, sq_sqrt zero_le_two, sq_sqrt zero_le_three, pow_succ (sqrt 3),
      sq_sqrt zero_le_three, unitSphereVolume_two, unitSphereVolume_three]; field_simp; ring
  · rw [unitSphereVolume_five]
    exact lt_mul_of_one_lt_left (by positivity) ((one_lt_div (by positivity)).mpr
      (abs_lt_of_sq_lt_sq' (by rw [mul_pow, sq_sqrt (by norm_num)]; norm_num) (by norm_num)).2)
  · rw [show 2 * (2 + sqrt 2) * exp (-(1 + 1 / sqrt 2)) =
        exp (log 2 + log (2 + sqrt 2) - (1 + 1 / sqrt 2)) by
      rw [sub_eq_add_neg, exp_add, exp_add, exp_log zero_lt_two, exp_log (by positivity)]]
    exact (continuous_exp.continuousAt.tendsto.comp twoSph_log_lim).congr'
      ((eventually_ge_atTop 3).mono fun _ hq =>
        exp_log (twoSphereOptRatio_pos le_rfl (by omega)))

private lemma multiSphereTowerVol_pos {n : ℕ} (hn : 5 ≤ n) : 0 < multiSphereTowerVol n := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 2 < (n : ℝ) * ((n : ℝ) - 1) := by
    have h3 : (3 : ℝ) ≤ n := by linarith
    nlinarith only [h3]
  have hr2 : 2 / ((n : ℝ) * ((n : ℝ) - 1)) < 1 := (div_lt_one (by linarith)).mpr hnn
  have hk : (2 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (show 2 ≤ n / 2 by omega)
  have : 0 < (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) / (((n / 2 : ℕ) : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have : 0 < 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) := div_pos
      pi8_pos (by linarith)
  unfold multiSphereTowerVol; dsimp only []; split_ifs <;> positivity

open Real in
private lemma multiSph_real_alpha {n : ℕ} (hn : 5 ≤ n) {α : ℝ} (hα : 0 < α)
    (hr2a : 2 / ((n : ℝ) * ((n : ℝ) - 1)) < α ^ 2) :
    let r2 : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    ∃ r_lo r_hi s₁ : ℝ, 0 < r_lo ∧ (n : ℝ) * ((n : ℝ) - 1) ≤ s₁ ∧
      RealizesClosedRiem n True (α * Real.pi) r_lo r_hi s₁
        (sqrt ((α ^ 2 - r2) / (1 - r2)) ^ (n - 2) * multiSphereTowerVol n) := by
  intro r2
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 2 < (n : ℝ) * ((n : ℝ) - 1) := by
    have h3 : (3 : ℝ) ≤ n := by linarith
    nlinarith only [h3]
  have hr2_pos : 0 < r2 := div_pos zero_lt_two (by linarith)
  have hr2_lt1 : r2 < 1 := (div_lt_one (by linarith)).mpr hnn; let k : ℕ := n / 2
  have hk2 : 2 ≤ k := by omega
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
  let uα : ℝ := (α ^ 2 - r2) / ((k : ℝ) - 1); let u1 : ℝ := (1 - r2) / ((k : ℝ) - 1)
  have huα : 0 < uα := div_pos (sub_pos.mpr hr2a) hk1
  have hu_eq : uα = (α ^ 2 - r2) / (1 - r2) * u1 := by
    have : 1 - r2 ≠ 0 := by linarith
    dsimp only [uα, u1]; field_simp
  let L : List (ℕ × ℝ) := (2, sqrt r2) :: if n % 2 = 0 then List.replicate (k - 1) (2, sqrt uα)
    else (3, sqrt uα) :: List.replicate (k - 2) (2, sqrt uα)
  have hmem : ∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2 := fun x hx => by
    dsimp only [L] at hx; split_ifs at hx <;> simp only [List.mem_cons, List.mem_replicate] at hx
    · rcases hx with rfl | ⟨_, rfl⟩ <;> exact ⟨le_rfl, by positivity⟩
    · rcases hx with rfl | rfl | ⟨_, rfl⟩ <;> exact ⟨by omega, by positivity⟩
  obtain ⟨a, b, ha, hrl⟩ := realizesClosedRiem_sphereList L (List.cons_ne_nil _ _) hmem
  have hdim : (L.map Prod.fst).sum = n := by
    dsimp only [L]; split_ifs <;> simp [List.sum_replicate] <;> omega
  have hrad : (L.map fun x => x.2 ^ 2).sum = α ^ 2 := by
    dsimp only [L]; split_ifs <;>
      simp only [List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
        nsmul_eq_mul, sq_sqrt hr2_pos.le, sq_sqrt huα.le]
    · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_div_cancel₀ _ hk1.ne']; ring
    · rw [Nat.cast_sub hk2, Nat.cast_ofNat]; dsimp only [uα]; field_simp; ring
  have hsc : (n : ℝ) * ((n : ℝ) - 1) ≤
      (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum := by
    dsimp only [L]; rw [List.map_cons, List.sum_cons, Nat.cast_ofNat, sq_sqrt hr2_pos.le,
      show (2 : ℝ) * (2 - 1) / r2 = (n : ℝ) * ((n : ℝ) - 1) by dsimp only [r2]; field_simp; ring,
      le_add_iff_nonneg_right]
    split_ifs <;> simp only [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_ofNat] <;> positivity
  have hvol : (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod =
      sqrt ((α ^ 2 - r2) / (1 - r2)) ^ (n - 2) * multiSphereTowerVol n := by
    let q := sqrt ((α ^ 2 - r2) / (1 - r2))
    have h2 : sqrt r2 ^ 2 * unitSphereVolume 2 = 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [sq_sqrt hr2_pos.le, unitSphereVolume_two]; dsimp only [r2]; ring
    have hua : sqrt uα ^ 2 * unitSphereVolume 2 = q ^ 2 * (4 * Real.pi * u1) := by
      rw [sq_sqrt huα.le, hu_eq, sq_sqrt (by positivity), unitSphereVolume_two]; ring
    change _ = q ^ (n - 2) * _; unfold multiSphereTowerVol; dsimp only [L]; split_ifs
    · simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, h2, hua]
      rw [show n - 2 = 2 * (k - 1) by omega, pow_mul, mul_pow]; ring
    · simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, h2, hua]
      rw [unitSphereVolume_three, show n - 2 = 2 * (k - 2) + 3 by omega, pow_add, pow_mul,
        show sqrt uα = q * sqrt u1 by rw [hu_eq, sqrt_mul (by positivity)], mul_pow, mul_pow]; ring
  rw [hrad, sqrt_sq hα.le, mul_comm Real.pi, hvol] at hrl
  exact ⟨a, b, _, ha, hsc, realizesClosedRiem_cast hdim hrl⟩

open Real in
private lemma multiSph_lim :
    Tendsto (fun n : ℕ => (multiSphereTowerVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (2 / sqrt (exp 1))) := by
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  let r2 : ℕ → ℝ := fun n => 2 / ((n : ℝ) * ((n : ℝ) - 1))
  let u : ℕ → ℝ := fun n => (1 - r2 n) / (((n / 2 : ℕ) : ℝ) - 1)
  have hu_pos : ∀ {n : ℕ}, 5 ≤ n → 0 < u n := fun {n} hn => by
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hk : (2 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (show 2 ≤ n / 2 by omega)
    have h3 : (3 : ℝ) ≤ n := by linarith
    exact div_pos (sub_pos.mpr ((div_lt_one (by nlinarith only [h3])).mpr
      (by nlinarith only [h3]))) (by linarith)
  have hkn : Tendsto (fun n : ℕ => (((n / 2 : ℕ) : ℝ) - 1) / (n : ℝ)) atTop (nhds (1 / 2)) :=
    (sub_zero (1 / 2 : ℝ)) ▸ (tendsto_div2.sub hinv).congr fun _ => (sub_div _ _ _).symm
  have hnu : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (nhds 2) :=
    (by norm_num : ((1 : ℝ) - 0) / (1 / 2) = 2) ▸
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_r2).div hkn (by norm_num)).congr
        fun n => by dsimp only [u, Pi.div_apply]; rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  have hlnu : Tendsto (fun n : ℕ => log (4 * Real.pi * ((n : ℝ) * u n)) - log (8 * Real.pi))
      atTop (nhds 0) :=
    sub_self (log (8 * Real.pi)) ▸ ((continuousAt_log (by positivity)).tendsto.comp
      (by simpa only [show 4 * Real.pi * 2 = 8 * Real.pi by ring] using
        hnu.const_mul (4 * Real.pi))).sub tendsto_const_nhds
  have hlu : Tendsto (fun n : ℕ => log (u n) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (((continuousAt_log two_ne_zero).tendsto.comp hnu).mul hinv).sub tendsto_log_div
    rw [mul_zero, sub_zero] at h1; refine h1.congr' ((eventually_ge_atTop 5).mono fun n hn => ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; rw [log_mul hn0 (hu_pos hn).ne']; ring
  have hpre := (((hinv.const_mul (log (8 * Real.pi))).sub tendsto_log_div).sub
    (tendsto_log_sub_div zero_le_one)).add (hlnu.const_mul (1 / 2))
  have hl4 := (hinv.const_mul (log (4 * Real.pi))).add hlu
  simp only [mul_zero, sub_zero, add_zero] at hpre hl4
  have hev := hpre.sub hl4
  have hod := ((hpre.sub (hl4.const_mul (5 / 2))).add
    (hinv.const_mul (log (2 * Real.pi ^ 2)))).add (hlu.const_mul (3 / 2))
  simp only [mul_zero, sub_zero, add_zero] at hev hod
  have hif : ∀ {f g : ℕ → ℝ}, Tendsto f atTop (nhds (0 : ℝ)) → Tendsto g atTop (nhds 0) →
      Tendsto (fun n => if n % 2 = 0 then f n else g n) atTop (nhds 0) := fun h1 h2 =>
    tendsto_def.mpr fun s hs => by
      filter_upwards [h1 hs, h2 hs] with n a b; simp only [mem_preimage]; split_ifs; exacts [a, b]
  convert tendsto_vol_ratio (c := 8 * Real.pi) (by positivity)
    ((eventually_ge_atTop 5).mono fun _ => multiSphereTowerVol_pos)
    ((hif hev hod).congr' ((eventually_ge_atTop 5).mono fun n hn => ?_)) using 2
  · rw [show 8 * Real.pi / (2 * Real.pi * exp 1) = 2 ^ 2 / exp 1 by field_simp; ring,
      sqrt_div (by norm_num), sqrt_sq zero_le_two]
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hu := hu_pos hn
    have hp : 0 < 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_pos pi8_pos (mul_pos (by linarith) (by linarith))
    have hlp : log (8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1))) =
        log (8 * Real.pi) - log (n : ℝ) - log ((n : ℝ) - 1) := by
      rw [log_div (by positivity) (mul_pos (by linarith) (by linarith)).ne',
        log_mul (show (n : ℝ) ≠ 0 by linarith) (by linarith)]; ring
    have h4u : log (4 * Real.pi * ((n : ℝ) * u n)) = log (4 * Real.pi) + log (n : ℝ) + log (u n) :=
      by rw [log_mul (by positivity) (mul_pos (by linarith) hu).ne',
           log_mul (show (n : ℝ) ≠ 0 by linarith) hu.ne']; ring
    unfold multiSphereTowerVol; dsimp only []
    change _ = (log (if n % 2 = 0 then _ * (4 * Real.pi * u n) ^ (n / 2 - 1)
      else _ * (4 * Real.pi * u n) ^ (n / 2 - 2) * (2 * Real.pi ^ 2 * sqrt (u n) ^ 3)) - _) / _
    split_ifs
    · have : 2 * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast (by omega : 2 * (n / 2) = n)
      rw [log_mul hp.ne' (by positivity), log_pow, log_mul (by positivity) hu.ne',
        Nat.cast_sub (by omega : 1 ≤ n / 2), Nat.cast_one,
        show ((n / 2 : ℕ) : ℝ) - 1 = (n : ℝ) / 2 - 1 by linarith, hlp, h4u]; field_simp; ring
    · have : 2 * ((n / 2 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : 2 * (n / 2) + 1 = n)
      rw [log_mul (mul_pos hp (by positivity)).ne' (by positivity), log_mul hp.ne' (by positivity),
        log_pow, log_mul (by positivity) hu.ne',
        log_mul (show 2 * Real.pi ^ 2 ≠ 0 by positivity) (pow_pos (sqrt_pos.mpr hu) 3).ne',
        log_pow (sqrt (u n)), log_sqrt hu.le, Nat.cast_sub (by omega : 2 ≤ n / 2), Nat.cast_ofNat,
        Nat.cast_ofNat, show ((n / 2 : ℕ) : ℝ) - 2 = (n : ℝ) / 2 - 5 / 2 by linarith, hlp, h4u]
      field_simp; ring

open Real in
private lemma tendsto_sphere_ceil :
    Tendsto (fun n : ℕ => (sqrt (8 * Real.pi / (n : ℝ)) ^ n / unitSphereVolume n) ^
      (1 / (n : ℝ))) atTop (nhds (2 / sqrt (exp 1))) := by
  convert tendsto_vol_ratio (a := fun n : ℕ => sqrt (8 * Real.pi / (n : ℝ)) ^ n)
    (c := 8 * Real.pi) (by positivity) ((eventually_gt_atTop 0).mono fun n hn => by positivity)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr' ((eventually_gt_atTop 0).mono fun n hn => by
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      change 0 = (log _ - _) / _; rw [log_pow, log_sqrt (by positivity),
        log_div (by positivity) hn0.ne']; ring)) using 2
  rw [show 8 * Real.pi / (2 * Real.pi * exp 1) = 2 ^ 2 / exp 1 by field_simp; ring,
    sqrt_div (by norm_num), sqrt_sq zero_le_two]

open Real in
/-- Sharp simply connected growth rate `2 / √e` and matching universal sphere-product bound. -/
theorem multiSphere_simplyConnected_sharp_rate :
    (∀ n : ℕ, 5 ≤ n → ∃ r_lo r_hi s₁ : ℝ,
      0 < r_lo ∧ (n : ℝ) * ((n : ℝ) - 1) ≤ s₁ ∧
      RealizesClosedRiem n True Real.pi r_lo r_hi s₁ (multiSphereTowerVol n)) ∧
    Tendsto (fun n : ℕ => (multiSphereTowerVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (2 / Real.sqrt (Real.exp 1))) ∧
    (∀ (L : List (ℕ × ℝ)) (α : ℝ), L ≠ [] → 0 < α →
      (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
      (L.map fun x => x.2 ^ 2).sum ≤ α ^ 2 →
      let n := (L.map Prod.fst).sum
      (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤
        (Real.sqrt (8 * Real.pi * α ^ 2 / (n : ℝ))) ^ n) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ L : List (ℕ × ℝ), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
        (L.map Prod.fst).sum = n → (L.map fun x => x.2 ^ 2).sum ≤ 1 →
        ((L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod / unitSphereVolume n) ^
          (1 / (n : ℝ)) ≤ 2 / Real.sqrt (Real.exp 1) + η) := by
  have hsp : ∀ m : ℕ, 2 ≤ m →
      sqrt (m : ℝ) ^ m * unitSphereVolume m ≤ sqrt (8 * Real.pi) ^ m := fun m hm => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases j with _ | _ | j
      · simp only [zero_add, Nat.cast_ofNat, unitSphereVolume_two, sq_sqrt zero_le_two,
          sq_sqrt (by positivity : 0 ≤ 8 * Real.pi)]; linarith
      · rw [show 1 + 2 = 3 from rfl, Nat.cast_ofNat, unitSphereVolume_three,
          pow_succ (sqrt 3) 2, pow_succ (sqrt _) 2,
          sq_sqrt r3_nn, sq_sqrt (by positivity : 0 ≤ 8 * Real.pi)]
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
        have hpi3 : 0 < Real.pi ^ 3 := by positivity
        nlinarith only [pi_lt_d2, hpi3]
      · let m₀ := j + 2
        have hm₀ : (2 : ℝ) ≤ m₀ := by exact_mod_cast (show 2 ≤ j + 2 by omega)
        have hfac : ((m₀ : ℝ) + 2) / (4 * ((m₀ : ℝ) + 1)) *
            sqrt (((m₀ : ℝ) + 2) / (m₀ : ℝ)) ^ m₀ ≤ 1 := by
          have h1 : ((m₀ : ℝ) + 2) / (4 * ((m₀ : ℝ) + 1)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          nlinarith [sqrt_step_le_exp (show 1 ≤ m₀ by omega), exp_one_lt_d9,
            show (0 : ℝ) ≤ sqrt (((m₀ : ℝ) + 2) / (m₀ : ℝ)) ^ m₀ by positivity]
        have hsm : sqrt ((m₀ : ℝ) + 2) ^ m₀ =
            sqrt (((m₀ : ℝ) + 2) / (m₀ : ℝ)) ^ m₀ * sqrt (m₀ : ℝ) ^ m₀ := by
          rw [← mul_pow, ← sqrt_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
        change sqrt ((m₀ + 2 : ℕ) : ℝ) ^ (m₀ + 2) * unitSphereVolume (m₀ + 2) ≤
          sqrt (8 * Real.pi) ^ (m₀ + 2)
        rw [Nat.cast_add, Nat.cast_ofNat, unitSphereVolume_add_two, pow_add _ m₀ 2, pow_add _ m₀ 2,
          sq_sqrt (by linarith), sq_sqrt (by positivity), hsm,
          show sqrt (((m₀ : ℝ) + 2) / (m₀ : ℝ)) ^ m₀ * sqrt (m₀ : ℝ) ^ m₀ *
              ((m₀ : ℝ) + 2) * (2 * Real.pi / ((m₀ : ℝ) + 1) * unitSphereVolume m₀) =
            ((m₀ : ℝ) + 2) / (4 * ((m₀ : ℝ) + 1)) * sqrt (((m₀ : ℝ) + 2) / (m₀ : ℝ)) ^ m₀ *
              (sqrt (m₀ : ℝ) ^ m₀ * unitSphereVolume m₀ * (8 * Real.pi)) by field_simp; ring]
        exact (mul_le_of_le_one_left
          (by have := unitSphereVolume_pos m₀; positivity) hfac).trans
          (mul_le_mul_of_nonneg_right (ih j (by omega) (by omega)) (by positivity))
  have huniv : ∀ (L : List (ℕ × ℝ)) (α : ℝ), L ≠ [] → 0 < α → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
      (L.map fun x => x.2 ^ 2).sum ≤ α ^ 2 →
      (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤
        sqrt (8 * Real.pi * α ^ 2 / ((L.map Prod.fst).sum : ℝ)) ^ (L.map Prod.fst).sum :=
    fun L α hne hα hL hrad => by
    let n := (L.map Prod.fst).sum
    have hpnn : ∀ {T : List (ℕ × ℝ)}, (∀ x ∈ T, 2 ≤ x.1 ∧ 0 < x.2) →
        0 ≤ (T.map fun z => z.2 ^ z.1 * unitSphereVolume z.1).prod := fun hT =>
      List.prod_nonneg fun _ hv => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
        exact mul_nonneg (pow_nonneg (hT z hz).2.le _) (unitSphereVolume_pos z.1).le
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr <| by
      rcases L with _ | ⟨x, _⟩; · exact absurd rfl hne
      have := (hL x List.mem_cons_self).1; simp only [n, List.map_cons, List.sum_cons]; omega
    let c := sqrt ((n : ℝ) / α ^ 2); have hc : 0 < c := by positivity
    have hlist : ∀ T : List (ℕ × ℝ), (∀ x ∈ T, 2 ≤ x.1 ∧ 0 < x.2) →
        (T.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤
          (sqrt (8 * Real.pi) / c) ^ (T.map Prod.fst).sum *
            exp ((c ^ 2 * (T.map fun x => x.2 ^ 2).sum - (T.map Prod.fst).sum) / 2) := fun T => by
      induction T with
      | nil => exact fun _ => by simp
      | cons x rest ih =>
        intro hT; obtain ⟨hm, hr⟩ := hT x List.mem_cons_self
        have hmr : (0 : ℝ) < x.1 := by positivity
        have ham : (c * x.2 / sqrt (x.1 : ℝ)) ^ x.1 ≤ exp ((c ^ 2 * x.2 ^ 2 - x.1) / 2) :=
          (abs_le_of_sq_le_sq' (by
            rw [← pow_mul, mul_comm x.1 2, pow_mul, div_pow, mul_pow, sq_sqrt hmr.le, ← exp_nat_mul,
              show (2 : ℕ) * ((c ^ 2 * x.2 ^ 2 - (x.1 : ℝ)) / 2) =
                (x.1 : ℝ) * (c ^ 2 * x.2 ^ 2 / (x.1 : ℝ) - 1) by push_cast; field_simp, exp_nat_mul]
            exact pow_le_pow_left₀ (by positivity)
              (by linarith [add_one_le_exp (c ^ 2 * x.2 ^ 2 / (x.1 : ℝ) - 1)]) _) (exp_pos _).le).2
        have hx : x.2 ^ x.1 * unitSphereVolume x.1 ≤ (sqrt (8 * Real.pi) / c) ^ x.1 *
            exp ((c ^ 2 * x.2 ^ 2 - x.1) / 2) := by
          rw [show x.2 ^ x.1 * unitSphereVolume x.1 = (c * x.2 / sqrt (x.1 : ℝ)) ^ x.1 *
            (sqrt (x.1 : ℝ) ^ x.1 * unitSphereVolume x.1) / c ^ x.1 by
            rw [div_pow, mul_pow]; field_simp]
          exact (div_le_div_of_nonneg_right (mul_le_mul ham (hsp x.1 hm)
            (by have := unitSphereVolume_pos x.1; positivity) (exp_pos _).le)
            (by positivity)).trans_eq (by rw [div_pow]; ring)
        have hT' : ∀ z ∈ rest, 2 ≤ z.1 ∧ 0 < z.2 := fun z hz => hT z (List.mem_cons_of_mem _ hz)
        simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
        refine (mul_le_mul hx (ih hT') (hpnn hT') (by positivity)).trans_eq ?_
        rw [pow_add, mul_mul_mul_comm, ← exp_add]; congr 2; ring
    have he : exp ((c ^ 2 * (L.map fun x => x.2 ^ 2).sum - n) / 2) ≤ 1 := by
      rw [exp_le_one_iff, show c ^ 2 = (n : ℝ) / α ^ 2 from sq_sqrt (by positivity)]
      have := mul_le_mul_of_nonneg_left hrad (show 0 ≤ (n : ℝ) / α ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hα).ne'] at this; linarith
    refine (hlist L hL).trans ((mul_le_of_le_one_right (by positivity) he).trans_eq ?_)
    change (sqrt (8 * Real.pi) / c) ^ n = sqrt (8 * Real.pi * α ^ 2 / (n : ℝ)) ^ n
    rw [← sqrt_div (by positivity)]; congr 2; field_simp
  refine ⟨fun n hn => ?_, multiSph_lim, huniv, fun η hη => ?_⟩
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (3 : ℝ) ≤ n := by linarith
    have hr2 : 2 / ((n : ℝ) * ((n : ℝ) - 1)) < 1 :=
      (div_lt_one (by nlinarith only [h3])).mpr (by nlinarith only [h3])
    simpa only [one_pow, one_mul, div_self (sub_ne_zero.mpr hr2.ne'), sqrt_one] using
      multiSph_real_alpha hn zero_lt_one (by rwa [one_pow])
  · filter_upwards [tendsto_sphere_ceil.eventually (ge_mem_nhds (lt_add_of_pos_right _ hη))]
      with n hbd L hne hL hdim hrad
    have hub := huniv L 1 hne zero_lt_one hL (by simpa using hrad)
    simp only [hdim, one_pow, mul_one] at hub
    have hpnn : 0 ≤ (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod :=
      List.prod_nonneg fun _ hv => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
        exact mul_nonneg (pow_nonneg (hL z hz).2.le _) (unitSphereVolume_pos z.1).le
    exact (rpow_le_rpow (by have := unitSphereVolume_pos n; positivity)
      (div_le_div_of_nonneg_right hub (unitSphereVolume_pos n).le) (by positivity)).trans hbd

open Real in
private lemma bray_pinch (n : ℕ) (hn : 5 ≤ n) :
    ∃ r_lo r_hi s₁ d V : ℝ,
      (1 - 1 / sqrt ((n : ℝ) - 1) - 1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) < r_lo ∧
      r_hi < (1 + 2 / sqrt ((n : ℝ) - 1)) * ((n : ℝ) - 1) ∧
      d < Real.pi ∧ (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧ unitSphereVolume n < V ∧
      RealizesClosedRiem n True d r_lo r_hi s₁ V := by
  let p := n / 2; let q := n - p; have hp : 2 ≤ p := by omega
  have hq : p ≤ q := by omega
  have hpq : p + q = n := by omega
  obtain ⟨hx0, hy0, hxy1, hsc, _⟩ := twoSph_part1 p q hp hq
  have hR := twoSph_gt1 p q hp hq fun h => by
    have := congrArg Prod.fst h; have := congrArg Prod.snd h; omega
  have hn5 : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hnr : (p : ℝ) + (q : ℝ) = n := by exact_mod_cast hpq
  let s := sqrt ((n : ℝ) - 1); let c := (n : ℝ) * ((n : ℝ) - 1)
  let R := sqrt ((p : ℝ) * (q : ℝ) * ((n : ℝ) - 1))
  have hs2 : 2 ≤ s := (sqrt_sq zero_le_two).symm.trans_le (sqrt_le_sqrt (by linarith))
  have hns : (n : ℝ) = s ^ 2 + 1 := by linarith [sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hc : 0 < c := by dsimp only [c]; exact mul_pos (by linarith) (by linarith)
  have hspq : R ≤ (n : ℝ) / 2 * s := by
    rw [← sqrt_sq (show 0 ≤ (n : ℝ) / 2 by linarith), ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by nlinarith only [hnr, sq_nonneg ((q : ℝ) - p)]) (by linarith))
  have hxe : twoSphereOptX p q * c = (p : ℝ) * ((n : ℝ) - 1) + R := by
    unfold twoSphereOptX; dsimp only [c, R]; rw [hnr, div_mul_cancel₀ _ hc.ne']
  have hye : twoSphereOptY p q * c = (q : ℝ) * ((n : ℝ) - 1) - R := by
    unfold twoSphereOptY; rw [sub_mul, one_mul, hxe]; dsimp only [c]; rw [← hnr]; ring
  have hlo : (1 - 1 / s - 1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) <
      ((p : ℝ) - 1) / twoSphereOptX p q := by
    rw [show (1 - 1 / s - 1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) = (n : ℝ) - 2 - s by
        rw [hns, add_sub_cancel_right]; field_simp; ring, lt_div_iff₀ hx0,
      ← mul_lt_mul_iff_left₀ hc, mul_assoc, hxe]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hspq _) (by
      nlinarith only [hns, hs2])).trans_lt ?_
    dsimp only [c]; by_cases hev : n % 2 = 0
    · have : 2 * (p : ℝ) = n := by exact_mod_cast (show 2 * p = n by omega)
      rw [show (p : ℝ) = (s ^ 2 + 1) / 2 by linarith, hns]
      linarith [show 0 < (s ^ 2 + 1) * (s ^ 2 + s) by positivity]
    · have : 2 * (p : ℝ) + 1 = n := by exact_mod_cast (show 2 * p + 1 = n by omega)
      rw [show (p : ℝ) = s ^ 2 / 2 by linarith, hns]
      have hs1 : 0 < s ^ 2 - 1 := by nlinarith only [hs2]
      linarith [mul_pos (sq_pos_of_pos (by linarith : 0 < s)) hs1]
  have hhi : ((q : ℝ) - 1) / twoSphereOptY p q < (1 + 2 / s) * ((n : ℝ) - 1) := by
    rw [show (1 + 2 / s) * ((n : ℝ) - 1) = s ^ 2 + 2 * s by
        rw [hns, add_sub_cancel_right]; field_simp, div_lt_iff₀ hy0,
      ← mul_lt_mul_iff_left₀ hc, mul_assoc, hye]
    rcases eq_or_lt_of_le hn with rfl | hn6
    · have hs5 : s = 2 := by
        dsimp only [s]; rw [show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
      have : sqrt 24 < 5 := (sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq
        (sqrt_sq (by norm_num))
      dsimp only [p, q, c, R]; rw [hs5]; norm_num; linarith
    · have hgt : 2 < s := (sqrt_sq zero_le_two) ▸ sqrt_lt_sqrt (by norm_num)
        (by linarith [show (6 : ℝ) ≤ n by exact_mod_cast hn6])
      have hql : (n : ℝ) / 2 ≤ q := by linarith [show (p : ℝ) ≤ q from Nat.cast_le.mpr hq]
      have hqh : 2 * (q : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 * q ≤ n + 1 by omega)
      refine (mul_le_mul_of_nonneg_right (show (q : ℝ) - 1 ≤ ((n : ℝ) - 1) / 2 by linarith)
        hc.le).trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
          (sub_le_sub (mul_le_mul_of_nonneg_right hql (by linarith)) hspq) (by positivity)))
      dsimp only [c]; rw [hns]
      linarith [mul_pos (show 0 < (s ^ 2 + 1) * s ^ 2 by positivity) (sub_pos.mpr hgt)]
  have hpq_le : ((p : ℝ) - 1) / twoSphereOptX p q ≤ ((q : ℝ) - 1) / twoSphereOptY p q := by
    rw [div_le_div_iff₀ hx0 hy0]; have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
    have hqp : (p : ℝ) ≤ q := Nat.cast_le.mpr hq
    have h1 : (q : ℝ) - p ≤ 1 := by
      rw [← Nat.cast_sub hq]; exact_mod_cast (by omega : q - p ≤ 1)
    have h2 : (n : ℝ) - 1 ≤ 2 * R := (abs_le_of_sq_le_sq' (by
      dsimp only [R]; rw [mul_pow, sq_sqrt (mul_nonneg (by positivity) (by linarith)), sq,
        show 2 ^ 2 * ((p : ℝ) * q * ((n : ℝ) - 1)) = 4 * ((p : ℝ) * q) * ((n : ℝ) - 1) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hnr, hp2, hqp]) (by linarith))
        (by positivity)).2
    have hyx : twoSphereOptY p q ≤ twoSphereOptX p q := (mul_le_mul_iff_left₀ hc).mp
      (by linarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (n : ℝ) - 1 by linarith)])
    exact mul_le_mul (by linarith) hyx hy0.le (by linarith)
  obtain ⟨t, ht0, ht1, hVt, hhit⟩ := exists_shrink n
    (hpq ▸ (one_lt_div (unitSphereVolume_pos (p + q))).mp hR) hhi
  have ht2 : t ^ 2 < 1 := by
    simpa only [sq] using mul_lt_one_of_nonneg_of_lt_one_left ht0.le ht1 ht1.le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ p from Nat.ofNat_le_cast.mpr hp]
  have hpr := realizesClosedRiem_cast hpq
    (realizesClosedRiem_twoSphere hp (hp.trans hq) hx0 hy0 hxy1 ht0)
  rw [min_eq_left hpq_le, max_eq_right hpq_le, hsc, hpq] at hpr
  exact ⟨_, _, _, _, _, hlo.trans ((lt_div_iff₀ (sq_pos_of_pos ht0)).mpr
      (mul_lt_of_lt_one_right (div_pos hp1 hx0) ht2)), hhit, mul_lt_of_lt_one_left pi_pos ht1,
    (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr (mul_lt_of_lt_one_right hc ht2), hVt, hpr⟩

open Real in
private lemma bray_log_bal :
    Tendsto (fun n : ℕ => log (twoSphereOptRatio (n / 2) (n - n / 2)))
      atTop (nhds (log 2 / 2 - 1 / 4)) := by
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hnr : ∀ n : ℕ, ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = n := fun n => by
    exact_mod_cast (by omega : n / 2 + (n - n / 2) = n)
  have hqn : Tendsto (fun n : ℕ => ((n - n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 2)) :=
    (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2) ▸
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_div2).congr'
        ((eventually_ge_atTop 1).mono fun n hn => by
          have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have := hnr n; dsimp only []; field_simp; linarith)
  have hn1 : ∀ {f : ℕ → ℕ}, Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds (1 / 2)) →
      Tendsto (fun n => (f n : ℝ) / ((n : ℝ) - 1)) atTop (nhds (1 / 2)) := fun hf =>
    (mul_one (1 / 2 : ℝ)) ▸ (hf.mul (tendsto_nat_rat 0 (-1))).congr'
      ((eventually_ge_atTop 2).mono fun n hn => by
        dsimp only []; rw [add_zero, ← sub_eq_add_neg,
          div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))])
  have hip : Tendsto (fun n : ℕ => 1 / ((n / 2 : ℕ) : ℝ)) atTop (nhds 0) :=
    (mul_zero (2 : ℝ)) ▸ ((by simpa using tendsto_div2.inv₀ (by norm_num) :
      Tendsto _ atTop (nhds (2 : ℝ))).mul hi).congr' ((eventually_ge_atTop 2).mono fun n hn => by
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp only []; field_simp)
  have hiq : Tendsto (fun n : ℕ => 1 / ((n - n / 2 : ℕ) : ℝ)) atTop (nhds 0) :=
    squeeze_zero' ((eventually_ge_atTop 2).mono fun _ _ => by positivity)
      ((eventually_ge_atTop 2).mono fun n _ =>
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))) hip
  have hlt : ∀ {f : ℕ → ℕ}, (∀ᶠ n in atTop, 0 < f n) → Tendsto (fun n => 1 / (f n : ℝ)) atTop
      (nhds 0) → Tendsto (fun n => (f n : ℝ) / 2 * log (1 + 1 / (f n : ℝ))) atTop (nhds (1 / 2)) :=
    fun hf h0 => ((tendsto_log_o h0 (hf.mono fun _ h =>
      one_div_ne_zero (Nat.cast_pos.mpr h).ne')).2.div_const 2).congr'
        (hf.mono fun _ h => by have := (Nat.cast_pos (α := ℝ).mpr h).ne'; dsimp only []; field_simp)
  let a (n : ℕ) := sqrt (((n - n / 2 : ℕ) : ℝ) / ((n / 2 : ℕ) * (((n / 2 : ℕ) : ℝ) +
    (n - n / 2 : ℕ) - 1)))
  let b (n : ℕ) := sqrt (((n / 2 : ℕ) : ℝ) / ((n - n / 2 : ℕ) * (((n / 2 : ℕ) : ℝ) +
    (n - n / 2 : ℕ) - 1)))
  have haz : Tendsto a atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, sqrt_zero] using
      continuous_sqrt.continuousAt.tendsto.comp (((hn1 hqn).mul hip).congr
        fun n => by rw [div_mul_div_comm, mul_one, mul_comm (_ - 1), hnr n])
  have hbz : Tendsto (fun n => -b n) atTop (nhds 0) := by
    simpa using (continuous_sqrt.continuousAt.tendsto.comp (((hn1 tendsto_div2).mul hiq).congr
      fun n => by rw [div_mul_div_comm, mul_one, mul_comm (_ - 1), hnr n])).neg
  have hab : Tendsto (fun n => ((n / 2 : ℕ) : ℝ) / 2 * log (1 + a n) +
      ((n - n / 2 : ℕ) : ℝ) / 2 * log (1 - b n)) atTop (nhds (-1 / 4)) := by
    have h4 := eventually_ge_atTop 4
    have htb : ∀ {n}, 4 ≤ n → _ := fun {n} _ => twoSph_basic (n / 2) (n - n / 2)
      (by omega) (by omega)
    have h1 := (((hn1 hqn).div_const 2).mul (tendsto_log_o haz (h4.mono fun _ h =>
        (htb h).2.2.2.2.1.ne')).1).add (((hn1 tendsto_div2).div_const 2).mul
      (tendsto_log_o hbz (h4.mono fun _ h => neg_ne_zero.mpr (htb h).2.2.2.2.2.2.1.ne')).1)
    rw [show (1 / 2 : ℝ) / 2 * (-1 / 2) + 1 / 2 / 2 * (-1 / 2) = -1 / 4 by norm_num] at h1
    refine h1.congr' (h4.mono fun n hn => ?_)
    obtain ⟨_, _, _, _, ha0, _, hb0, _, hpa, hpa2, hqb2, _⟩ := htb hn
    change 0 < a n at ha0; change 0 < b n at hb0
    change ((n / 2 : ℕ) : ℝ) * a n = (n - n / 2 : ℕ) * b n at hpa
    change ((n / 2 : ℕ) : ℝ) * a n ^ 2 = ((n - n / 2 : ℕ) : ℝ) / (((n / 2 : ℕ) : ℝ) +
      (n - n / 2 : ℕ) - 1) at hpa2
    change ((n - n / 2 : ℕ) : ℝ) * b n ^ 2 = ((n / 2 : ℕ) : ℝ) / (((n / 2 : ℕ) : ℝ) +
      (n - n / 2 : ℕ) - 1) at hqb2
    dsimp only []; rw [hnr] at hpa2 hqb2; rw [← hpa2, ← hqb2, sub_eq_add_neg (1 : ℝ) (b n)]
    have := ha0.ne'; have := hb0.ne'; field_simp; linarith
  have hc := ((((tendsto_const_nhds (x := log 2 / 2 + 1 / 2)).add
    (hlt (eventually_gt_atTop 0) hi)).sub
    (hlt ((eventually_ge_atTop 2).mono fun _ _ => by omega) hip)).sub
    (hlt ((eventually_ge_atTop 2).mono fun _ _ => by omega) hiq)).add hab
  rw [show log 2 / 2 + 1 / 2 + 1 / 2 - 1 / 2 - 1 / 2 + -1 / 4 = log 2 / 2 - 1 / 4 by ring] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hc.sub (hip.const_mul 2))
    (by simpa using hc.add hi) ((eventually_ge_atTop 4).mono fun n hn => ?_)
    ((eventually_ge_atTop 4).mono fun n hn => ?_)
  · have hlo := (twoSph_logR (n / 2) (n - n / 2) (by omega) (by omega)).1
    have hp0 : (0 : ℝ) < (n / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hq0 : ((n / 2 : ℕ) : ℝ) ≤ (n - n / 2 : ℕ) := Nat.cast_le.mpr (by omega)
    have h1 := one_div_le_one_div_of_le hp0 (show ((n / 2 : ℕ) : ℝ) ≤ 6 * ((n / 2 : ℕ) + 1) by
      linarith)
    have h2 := one_div_le_one_div_of_le hp0 (show ((n / 2 : ℕ) : ℝ) ≤ 6 * ((n - n / 2 : ℕ) + 1) by
      linarith)
    dsimp only [a, b] at hlo ⊢; rw [hnr] at hlo ⊢; simp only [one_div] at h1 h2 hlo ⊢; linarith
  · have hhi := (twoSph_logR (n / 2) (n - n / 2) (by omega) (by omega)).2
    have h1 := one_div_le_one_div_of_le (Nat.cast_pos (α := ℝ).mpr (by omega))
      (show (n : ℝ) ≤ 6 * (n + 1) by linarith)
    dsimp only [a, b] at hhi ⊢; rw [hnr] at hhi ⊢; simp only [one_div] at h1 hhi ⊢; linarith

open Real in
/-- Almost-Einstein two-sided Ricci pinching for `n ≥ 5` and balanced limit `√2 exp(-1/4)`. -/
theorem bray_threshold_einstein_pinching :
    (∀ n : ℕ, 5 ≤ n →
      ∃ r_lo r_hi s₁ d V : ℝ,
        (1 - 1 / Real.sqrt ((n : ℝ) - 1) - 1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) < r_lo ∧
        r_hi < (1 + 2 / Real.sqrt ((n : ℝ) - 1)) * ((n : ℝ) - 1) ∧
        d < Real.pi ∧
        (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧
        unitSphereVolume n < V ∧
        RealizesClosedRiem n True d r_lo r_hi s₁ V) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ r_lo r_hi s₁ d V : ℝ,
        (1 - ε) * ((n : ℝ) - 1) ≤ r_lo ∧ r_hi ≤ (1 + ε) * ((n : ℝ) - 1) ∧
        d < Real.pi ∧ (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧ unitSphereVolume n < V ∧
        RealizesClosedRiem n True d r_lo r_hi s₁ V) ∧
    Tendsto (fun n : ℕ => twoSphereOptRatio (n / 2) (n - n / 2)) atTop
      (nhds (Real.sqrt 2 * Real.exp (-1 / 4))) := by
  refine ⟨bray_pinch, fun ε hε => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2 + 5)
    filter_upwards [eventually_ge_atTop (max N 5)] with n hn
    obtain ⟨r_lo, r_hi, s₁, d, V, hlo, hhi, hrest⟩ := bray_pinch n ((le_max_right _ _).trans hn)
    have hng : 4 / ε ^ 2 + 5 < n := hN.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    have h4 : (4 : ℝ) < (n : ℝ) - 1 := by linarith [show 0 ≤ 4 / ε ^ 2 by positivity]
    let s := sqrt ((n : ℝ) - 1); have hs : 0 < s := sqrt_pos.mpr (by linarith)
    have h2 : 2 / s < ε := by
      rw [div_lt_iff₀ hs, mul_comm, ← div_lt_iff₀ hε]
      exact (sqrt_sq (div_nonneg zero_le_two hε.le)).symm.trans_lt
        (sqrt_lt_sqrt (by positivity) (by rw [div_pow]; linarith))
    have h1s : 1 ≤ s := one_le_sqrt.mpr (by linarith)
    have h1 : 1 / ((n : ℝ) - 1) ≤ 1 / s := one_div_le_one_div_of_le hs
      (by have hs := sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith); nlinarith only [hs, h1s])
    have : 2 * (1 / s) = 2 / s := by ring
    exact ⟨r_lo, r_hi, s₁, d, V,
      (mul_le_mul_of_nonneg_right (by dsimp only [s] at h1 h2 this; linarith) (by linarith)).trans
        hlo.le, hhi.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)), hrest⟩
  · rw [show sqrt 2 * exp (-1 / 4) = exp (log 2 / 2 - 1 / 4) by
      rw [sub_eq_add_neg, exp_add, sqrt_eq_rpow, rpow_def_of_pos zero_lt_two]
      congr 2 <;> ring]
    exact (continuous_exp.continuousAt.tendsto.comp bray_log_bal).congr'
      ((eventually_ge_atTop 5).mono fun n hn =>
        exp_log (twoSphereOptRatio_pos (by omega) (by omega)))

/-! ### Section 7: Arbitrary diameter, minimal-diameter optimality, and sub-spherical thresholds -/

/-- Critical minimal diameter `d_min(n) = π √(2 / (n(n-1)))` for sphere-lattice-torus products. -/
noncomputable def minSphereLatticeDiam (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) - 1)))

open Real in
/-- Arbitrary-diameter permutohedral law, minimal diameter, and `S^2 × T^{n-2}` optimality. -/
theorem arbitrary_diameter_permutohedral_and_optimality (n : ℕ) (hn : 3 ≤ n) :
    let Cperm : ℝ := 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
      (Real.sqrt (12 * ((n : ℝ) - 1) / (((n : ℝ) - 2) * (n : ℝ)))) ^ (n - 2) /
      Real.sqrt ((n : ℝ) - 1)
    0 < Cperm ∧
    (∀ d : ℝ, minSphereLatticeDiam n < d →
      RealizesClosedRiem n False d 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1))
        (Cperm * (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2))) ∧
    Tendsto (fun d : ℝ =>
        Cperm * (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) / d ^ (n - 2))
      atTop (nhds Cperm) ∧
    (∀ (L : List (ℕ × ℝ)) (k : ℕ) (d μ : ℝ),
      L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) → (L.map Prod.fst).sum + k = n →
      0 ≤ d → 0 ≤ μ → (1 ≤ k → 0 < μ) →
      Real.pi ^ 2 * (L.map fun x => x.2 ^ 2).sum + μ ^ 2 ≤ d ^ 2 →
      (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum = (n : ℝ) * ((n : ℝ) - 1) →
      minSphereLatticeDiam n < d ∧ k ≤ n - 2) ∧
    (∀ (r₁ d : ℝ) (B : EuclideanSpace ℝ (Fin (n - 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 2))),
      0 < r₁ → Real.pi / Real.sqrt ((n : ℝ) - 1) ≤ d →
      Real.pi ^ 2 * r₁ ^ 2 + (latticeCoveringRadius (n - 2) B) ^ 2 ≤ d ^ 2 →
      (n : ℝ) * ((n : ℝ) - 1) ≤ 2 / r₁ ^ 2 →
      r₁ ^ 2 * unitSphereVolume 2 * latticeCovolume (n - 2) B ≤
        8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B) *
          (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) ∧
      (r₁ ^ 2 * unitSphereVolume 2 * latticeCovolume (n - 2) B =
        8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B) *
          (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) ↔
        r₁ = Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) - 1))) ∧
        Real.pi ^ 2 * r₁ ^ 2 + (latticeCoveringRadius (n - 2) B) ^ 2 = d ^ 2)) := by
  intro Cperm
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  let x₀ : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1)); have hx₀ : 0 < x₀ := div_pos zero_lt_two hnn
  have hdmin : minSphereLatticeDiam n ^ 2 = Real.pi ^ 2 * x₀ := by
    unfold minSphereLatticeDiam; rw [mul_pow, sq_sqrt hx₀.le]
  have hC : 0 < Cperm := div_pos (mul_pos (div_pos (by positivity) hnn)
    (pow_pos (sqrt_pos.mpr (div_pos (by linarith) (mul_pos (by linarith) (by linarith)))) _))
    (sqrt_pos.mpr (by linarith))
  let _ : NeZero (n - 2) := ⟨by omega⟩; let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨hC, fun d hd => ?_, ?_, fun L k d μ hne hL hdim hd0 _ hμp hrad hsc => ?_,
    fun r₁ d B hr₁ hd hrad hsc => ?_⟩
  · convert (sphereLattice_covering_law n hn (permutohedralLattice (n - 2) 1)).1 d hd using 1
    rw [hdmin, ← perm_law_vol hn]
  · have h1 : Tendsto (fun d : ℝ => sqrt (1 - minSphereLatticeDiam n ^ 2 * (d ^ 2)⁻¹) ^
        (n - 2)) atTop (nhds 1) := by
      simpa using (continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)).const_mul
            (minSphereLatticeDiam n ^ 2)))).pow (n - 2)
    refine (by simpa using h1.const_mul Cperm : Tendsto _ atTop (nhds Cperm)).congr'
      ((eventually_gt_atTop (minSphereLatticeDiam n)).mono fun d hd => ?_)
    have hdm : 0 < minSphereLatticeDiam n := by unfold minSphereLatticeDiam; positivity
    have hd0 := hdm.trans hd; dsimp only []; rw [mul_div_assoc, ← div_pow]; congr 2
    rw [show sqrt (d ^ 2 - minSphereLatticeDiam n ^ 2) / d =
        sqrt ((d ^ 2 - minSphereLatticeDiam n ^ 2) / d ^ 2) by
      rw [sqrt_div (sub_nonneg.mpr (pow_le_pow_left₀ hdm.le hd.le 2)), sqrt_sq hd0.le]]
    congr 1; field_simp
  · rcases L with _ | ⟨⟨m₁, r₁⟩, tail⟩
    · exact absurd rfl hne
    obtain ⟨hm₁, hr₁⟩ := hL (m₁, r₁) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hdim hrad hsc
    refine ⟨(abs_lt_of_sq_lt_sq' ?_ hd0).2, by omega⟩
    have hm1r : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have hsc1 : (m₁ : ℝ) * ((m₁ : ℝ) - 1) / r₁ ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← hsc, le_add_iff_nonneg_right]; refine List.sum_nonneg fun _ hv => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
      have : (2 : ℝ) ≤ z.1 := Nat.ofNat_le_cast.mpr (hL z (List.mem_cons_of_mem _ hz)).1
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hr1 : (m₁ : ℝ) * ((m₁ : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ r₁ ^ 2 :=
      (div_le_iff₀ hnn).mpr (by linarith [(div_le_iff₀ (sq_pos_of_pos hr₁)).mp hsc1])
    have hge2 : x₀ ≤ r₁ ^ 2 := ((div_le_div_iff_of_pos_right hnn).mpr (by
      have h2 : (2 : ℝ) ≤ m₁ := by linarith
      nlinarith only [h2])).trans hr1
    have hr2nn : ∀ T : List (ℕ × ℝ), 0 ≤ (T.map fun x => x.2 ^ 2).sum := fun T =>
      List.sum_nonneg fun _ hv => by obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv; exact sq_nonneg z.2
    have hpi2 := sq_pos_of_pos pi_pos; rw [hdmin]
    rcases tail with _ | ⟨⟨m₂, r₂⟩, rest⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [List.map_nil, List.sum_nil, add_zero] at hdim hrad
        have hm3 : (3 : ℝ) ≤ m₁ := by exact_mod_cast hdim.symm ▸ hn
        have hlt := ((div_lt_div_iff_of_pos_right hnn).mpr (show 2 < (m₁ : ℝ) * (m₁ - 1) by
          nlinarith only [hm3])).trans_le hr1
        change x₀ < r₁ ^ 2 at hlt
        linarith [mul_lt_mul_of_pos_left hlt hpi2, sq_nonneg μ, hrad]
      · simp only [List.map_nil, List.sum_nil, add_zero] at hrad
        linarith [mul_le_mul_of_nonneg_left hge2 hpi2.le, sq_pos_of_pos (hμp hk1), hrad]
    · simp only [List.map_cons, List.sum_cons] at hrad
      have hr₂p := sq_pos_of_pos (hL (m₂, r₂) (by simp)).2
      linarith [mul_lt_mul_of_pos_left (show x₀ < r₁ ^ 2 + (r₂ ^ 2 + (List.map (fun z => z.2 ^ 2)
        rest).sum) by linarith [hge2, hr₂p, hr2nn rest]) hpi2, sq_nonneg μ, hrad]
  · let μ := latticeCoveringRadius (n - 2) B; let θ := latticeCoveringDensity (n - 2) B
    let vb := unitBallVolume (n - 2); have hμ : 0 < μ := latticeCoveringRadius_pos (n - 2) B
    have hvb : 0 < vb := unitBallVolume_pos (n - 2); have hcov := latticeCovolume_pos (n - 2) B
    have hθ : 0 < θ := by unfold θ latticeCoveringDensity; positivity
    have hr1 : r₁ ^ 2 ≤ x₀ :=
      (le_div_iff₀ hnn).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ (sq_pos_of_pos hr₁)).mp hsc))
    have hd2 : Real.pi ^ 2 / ((n : ℝ) - 1) ≤ d ^ 2 := by
      simpa only [div_pow, sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)] using
        pow_le_pow_left₀ (div_nonneg Real.pi_pos.le (sqrt_nonneg _)) hd 2
    let D₀ := d ^ 2 - Real.pi ^ 2 * x₀; let D₁ := d ^ 2 - Real.pi ^ 2 * r₁ ^ 2
    have hD₀ : 0 < D₀ := by
      have : Real.pi ^ 2 * x₀ < Real.pi ^ 2 / ((n : ℝ) - 1) := by
        dsimp only [x₀]; rw [mul_div_assoc', div_lt_div_iff₀ hnn (by linarith)]
        linarith [mul_lt_mul_of_pos_left (show (2 : ℝ) < n by linarith)
          (mul_pos (sq_pos_of_pos pi_pos) (show (0 : ℝ) < (n : ℝ) - 1 by linarith))]
      dsimp only [D₀]; linarith
    have hD₁ : 0 < D₁ := by
      dsimp only [D₁] at hD₀ ⊢; linarith [mul_le_mul_of_nonneg_left hr1 (sq_nonneg Real.pi)]
    let u := r₁ ^ 2 / x₀; let v := D₁ / D₀
    have hu : 0 < u := div_pos (sq_pos_of_pos hr₁) hx₀; have hv : 0 < v := div_pos hD₁ hD₀
    have hsl : ((n : ℝ) - 2) * Real.pi ^ 2 / D₀ ≤ 2 / x₀ := (div_le_div_iff₀ hD₀ hx₀).mpr <| by
      have : 2 * D₀ - ((n : ℝ) - 2) * Real.pi ^ 2 * x₀ =
        2 * (d ^ 2 - Real.pi ^ 2 / ((n : ℝ) - 1)) := by dsimp only [D₀, x₀]; field_simp; ring
      linarith
    have he : exp (u - 1) ^ 2 * exp (v - 1) ^ (n - 2) ≤ 1 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_one_iff, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat,
        show 2 * (u - 1) + ((n : ℝ) - 2) * (v - 1) =
          (r₁ ^ 2 - x₀) * (2 / x₀ - ((n : ℝ) - 2) * Real.pi ^ 2 / D₀) by
          dsimp only [u, v]; rw [div_sub_one hx₀.ne', div_sub_one hD₀.ne']; dsimp only [D₀, D₁]
          ring]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hve : v ^ (n - 2) ≤ exp (v - 1) ^ (n - 2) :=
      pow_le_pow_left₀ hv.le (by linarith [add_one_le_exp (v - 1)]) _
    have hsq : (r₁ ^ 2 * sqrt D₁ ^ (n - 2)) ^ 2 =
        u ^ 2 * v ^ (n - 2) * (x₀ * sqrt D₀ ^ (n - 2)) ^ 2 := by
      simp only [mul_pow, ← pow_mul (sqrt _), mul_comm (n - 2) 2, pow_mul (sqrt _),
        sq_sqrt hD₁.le, sq_sqrt hD₀.le, u, v, div_pow]; field_simp
    have hrhs : 0 < x₀ * sqrt D₀ ^ (n - 2) := by positivity
    have hm1 : r₁ ^ 2 * sqrt D₁ ^ (n - 2) ≤ x₀ * sqrt D₀ ^ (n - 2) :=
      (abs_le_of_sq_le_sq' (hsq ▸ mul_le_of_le_one_left (by positivity)
        ((mul_le_mul (pow_le_pow_left₀ hu.le (by linarith [add_one_le_exp (u - 1)]) 2) hve
          (by positivity) (by positivity)).trans he)) hrhs.le).2
    have hμl : μ ≤ sqrt D₁ := (sqrt_sq hμ.le).symm.trans_le
      (sqrt_le_sqrt (by dsimp only [D₁, μ]; linarith))
    let c := 4 * Real.pi * (vb / θ); have hc : 0 < c := by positivity
    have hcid : latticeCovolume (n - 2) B = vb / θ * μ ^ (n - 2) := by
      have := hvb.ne'; have := hcov.ne'; have := (pow_pos hμ (n - 2)).ne'
      unfold θ latticeCoveringDensity; dsimp only [vb, μ] at *; field_simp
    have hD0e : d ^ 2 - minSphereLatticeDiam n ^ 2 = D₀ := by rw [hdmin]
    have hst : r₁ ^ 2 * μ ^ (n - 2) ≤ r₁ ^ 2 * sqrt D₁ ^ (n - 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ.le hμl _) (sq_nonneg r₁)
    change _ ≤ _ * (vb / θ) * _ ∧ (_ = _ * (vb / θ) * _ ↔ _ ∧ Real.pi ^ 2 * r₁ ^ 2 + μ ^ 2 = d ^ 2)
    rw [unitSphereVolume_two, hcid, hD0e,
      show r₁ ^ 2 * (4 * Real.pi) * (vb / θ * μ ^ (n - 2)) = c * (r₁ ^ 2 * μ ^ (n - 2)) by ring,
      show 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * (vb / θ) * sqrt D₀ ^ (n - 2) =
        c * (x₀ * sqrt D₀ ^ (n - 2)) by dsimp only [c, x₀]; ring]
    refine ⟨mul_le_mul_of_nonneg_left (hst.trans hm1) hc.le, ⟨fun heq => ?_, ?_⟩⟩
    · have hpe := mul_left_cancel₀ hc.ne' heq
      have hxe : r₁ ^ 2 = x₀ := hr1.eq_of_not_lt fun hlt => by
        have hul : u ^ 2 < exp (u - 1) ^ 2 := pow_lt_pow_left₀
          (by linarith [add_one_lt_exp (sub_ne_zero.mpr ((div_lt_one hx₀).mpr hlt).ne)])
          hu.le two_ne_zero
        have huv : u ^ 2 * v ^ (n - 2) < 1 := ((mul_lt_mul_of_pos_right hul
          (pow_pos hv _)).trans_le (mul_le_mul_of_nonneg_left hve (by positivity))).trans_le he
        linarith [hst, (abs_lt_of_sq_lt_sq'
          (hsq ▸ mul_lt_of_lt_one_left (sq_pos_of_pos hrhs) huv) hrhs.le).2]
      have hμe : μ = sqrt D₁ := hμl.eq_of_not_lt fun hlt =>
        not_lt_of_ge hm1 <| hpe ▸ mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hlt hμ.le (by omega : n - 2 ≠ 0)) (sq_pos_of_pos hr₁)
      have hμ2 : μ ^ 2 = D₁ := by rw [hμe, sq_sqrt hD₁.le]
      exact ⟨by rw [← sqrt_sq hr₁.le, hxe], by dsimp only [D₁] at hμ2; linarith⟩
    · rintro ⟨rfl, hde⟩; rw [sq_sqrt hx₀.le, show μ = sqrt D₀ by
        rw [← sqrt_sq hμ.le]; congr 1; rw [sq_sqrt hx₀.le] at hde; dsimp only [D₀]; linarith]

open Real in
private lemma eventually_scaled_gt {a : ℕ → ℝ} {L α : ℝ} (hα : 0 < α) (hL : 1 < α * L)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hlim : Tendsto (fun n : ℕ => (a n / unitSphereVolume n) ^ (1 / (n : ℝ))) atTop (nhds L)) :
    ∀ᶠ n : ℕ in atTop, 2 / ((n : ℝ) * ((n : ℝ) - 1)) < α ^ 2 ∧ unitSphereVolume n <
        sqrt ((α ^ 2 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) /
          (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (n - 2) * a n := by
  have hbase : Tendsto (fun n : ℕ => sqrt ((α ^ 2 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) /
      (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))))) atTop (nhds α) := by
    convert continuous_sqrt.continuousAt.tendsto.comp
      (((tendsto_const_nhds (x := α ^ 2)).sub tendsto_r2).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_r2) (by norm_num)) using 2
    · rfl
    · rw [sub_zero, sub_zero, div_one, sqrt_sq hα.le]
  have hexp : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) :=
    (tendsto_nat_rat (-2) 0).congr' ((eventually_ge_atTop 2).mono fun n hn => by
      dsimp only []; rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_eq_add_neg, add_zero])
  have hsc := hbase.rpow hexp (Or.inl hα.ne'); rw [rpow_one] at hsc
  filter_upwards [eventually_ge_atTop 3, hpos,
    tendsto_r2.eventually (isOpen_Iio.mem_nhds (sq_pos_of_pos hα)),
    (hsc.mul hlim).eventually (isOpen_Ioi.mem_nhds hL)] with n hn han hr2 hgt
  refine ⟨hr2, ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (3 : ℝ) ≤ n := by linarith
  have hr2_1 : 2 / ((n : ℝ) * ((n : ℝ) - 1)) < 1 :=
    (div_lt_one (by nlinarith only [h3])).mpr (by nlinarith only [h3])
  let q := sqrt ((α ^ 2 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) / (1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))))
  have hq : 0 < q := sqrt_pos.mpr (div_pos (sub_pos.mpr hr2) (sub_pos.mpr hr2_1))
  have hvs := unitSphereVolume_pos n; rw [← one_lt_div hvs]; by_contra hle
  have h1 : (q ^ (n - 2) * a n / unitSphereVolume n) ^ (1 / (n : ℝ)) ≤ 1 :=
    rpow_le_one (by positivity) (not_lt.mp hle) (by positivity)
  rw [mul_div_assoc, mul_rpow (by positivity) (div_nonneg han.le hvs.le),
    ← rpow_natCast q, ← rpow_mul hq.le, mul_one_div] at h1
  exact not_lt_of_ge h1 hgt

open Real in
/-- Sub-spherical diameter thresholds: `√(43/48) π` (`n = 3`), `√(e/(6π)) π`, and `(√e / 2) π`. -/
theorem subspherical_diameter_thresholds :
    (Real.sqrt (43 / 48 : ℝ) < 1 ∧
      ∀ d : ℝ, Real.sqrt (43 / 48 : ℝ) * Real.pi < d →
        ∃ V : ℝ, unitSphereVolume 3 < V ∧ RealizesClosedRiem 3 False d 0 3 6 V) ∧
    (Real.sqrt (Real.exp 1 / (6 * Real.pi)) < 1 ∧
      ∀ α : ℝ, Real.sqrt (Real.exp 1 / (6 * Real.pi)) < α → ∀ᶠ n : ℕ in atTop,
        ∃ V : ℝ, unitSphereVolume n < V ∧
          RealizesClosedRiem n False (α * Real.pi) 0
            ((n : ℝ) * ((n : ℝ) - 1) / 2) ((n : ℝ) * ((n : ℝ) - 1)) V) ∧
    (Real.sqrt (Real.exp 1) / 2 < 1 ∧
      (∀ α : ℝ, Real.sqrt (Real.exp 1) / 2 < α → ∀ᶠ n : ℕ in atTop,
        ∃ r_lo r_hi s₁ V : ℝ,
          0 < r_lo ∧ (n : ℝ) * ((n : ℝ) - 1) ≤ s₁ ∧ unitSphereVolume n < V ∧
          RealizesClosedRiem n True (α * Real.pi) r_lo r_hi s₁ V) ∧
      (∀ α : ℝ, 0 < α → α < Real.sqrt (Real.exp 1) / 2 → ∀ᶠ n : ℕ in atTop,
        ∀ L : List (ℕ × ℝ), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
          (L.map Prod.fst).sum = n → (L.map fun x => x.2 ^ 2).sum ≤ α ^ 2 →
          (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod < unitSphereVolume n)) := by
  refine ⟨⟨by simpa using sqrt_lt_sqrt (by norm_num) (by norm_num : (43 / 48 : ℝ) < 1),
      fun d hd => ?_⟩,
    ⟨by simpa using sqrt_lt_sqrt (by positivity) ((div_lt_one (by positivity)).mpr
        (by linarith [exp_one_lt_d9, pi_gt_d2])), fun α hα => ?_⟩,
    ⟨by rw [div_lt_one zero_lt_two, ← sqrt_sq zero_le_two]
        exact sqrt_lt_sqrt (exp_pos 1).le (exp_one_lt_d9.trans (by norm_num)),
      fun α hα => ?_, fun α hα0 hα => ?_⟩⟩
  · have hmin : Real.pi * sqrt (2 / ((3 : ℝ) * ((3 : ℝ) - 1))) < d := by
      refine lt_of_lt_of_le ?_ hd.le; rw [mul_comm Real.pi]
      exact mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by norm_num) (by norm_num)) pi_pos
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩; obtain ⟨hcov, hrad⟩ := orthoLattice_invariants 1 1
    have hlaw := (sphereLattice_covering_law 3 le_rfl (orthoLattice 1 1)).1 d hmin
    norm_num at hlaw; refine ⟨_, ?_, hlaw⟩; unfold latticeCoveringDensity
    rw [hcov, hrad, unitSphereVolume_three]; norm_num; have := (unitBallVolume_pos 1).ne'
    rw [show 8 * Real.pi / 6 * sqrt (d ^ 2 - Real.pi ^ 2 * (1 / 3)) * unitBallVolume 1 /
        (unitBallVolume 1 * (1 / 2)) = 8 * Real.pi / 3 * sqrt (d ^ 2 - Real.pi ^ 2 / 3) by
      field_simp; ring]
    have hd2 : 43 / 48 * Real.pi ^ 2 < d ^ 2 := by
      simpa only [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 43 / 48)] using
        pow_lt_pow_left₀ hd (by positivity) two_ne_zero
    have hrt : 3 / 4 * Real.pi < sqrt (d ^ 2 - Real.pi ^ 2 / 3) :=
      (abs_lt_of_sq_lt_sq' (by
        have hp2 := sq_pos_of_pos pi_pos
        rw [sq_sqrt (by linarith only [hd2, hp2])]; linarith only [hd2, hp2]) (by positivity)).2
    nlinarith only [hrt, pi_pos]
  · have hα0 : 0 < α := (by positivity : 0 < sqrt (exp 1 / (6 * Real.pi))).trans hα
    have hL : 1 < α * sqrt (6 * Real.pi / exp 1) := by
      refine (lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hα (by positivity)))
      rw [← sqrt_mul (by positivity)]; field_simp; exact sqrt_one.symm
    filter_upwards [eventually_ge_atTop 3, eventually_scaled_gt hα0 hL
      ((eventually_ge_atTop 3).mono fun n hn => (unitSphereVolume_pos n).trans
        (permutohedral_manifold_amplification.1 n hn).2)
      permutohedral_manifold_amplification.2.2.2] with n hn ⟨hr2, hgt⟩
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hdm : minSphereLatticeDiam n < α * Real.pi := by
      unfold minSphereLatticeDiam; rw [mul_comm α]
      exact mul_lt_mul_of_pos_left ((sqrt_lt_sqrt (div_nonneg zero_le_two (by nlinarith only [hn3]))
        hr2).trans_eq (sqrt_sq hα0.le)) pi_pos
    refine ⟨_, hgt, ?_⟩
    convert (arbitrary_diameter_permutohedral_and_optimality n hn).2.1 (α * Real.pi) hdm using 1
    let r2 := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    have hr1 : 0 < 1 - r2 :=
      sub_pos.mpr ((div_lt_one (by nlinarith only [hn3])).mpr (by nlinarith only [hn3]))
    unfold permSphereTorusVol minSphereLatticeDiam
    change sqrt ((α ^ 2 - r2) / (1 - r2)) ^ (n - 2) *
        (_ * (Real.pi * sqrt ((1 - r2) * _ / _)) ^ (n - 2) / _) =
      _ * sqrt ((α * Real.pi) ^ 2 - (Real.pi * sqrt r2) ^ 2) ^ (n - 2)
    have h1 : sqrt ((α * Real.pi) ^ 2 - (Real.pi * sqrt r2) ^ 2) =
        sqrt ((α ^ 2 - r2) / (1 - r2)) * Real.pi * sqrt (1 - r2) := by
      rw [mul_pow, mul_pow, sq_sqrt (div_nonneg zero_le_two (by nlinarith only [hn3])),
        show α ^ 2 * Real.pi ^ 2 - Real.pi ^ 2 * r2 = Real.pi ^ 2 * (α ^ 2 - r2) by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq pi_pos.le, mul_right_comm,
        mul_comm _ Real.pi, ← sqrt_mul (div_nonneg (sub_pos.mpr hr2).le hr1.le),
        div_mul_cancel₀ _ hr1.ne']
    rw [h1, mul_div_assoc (1 - r2), sqrt_mul hr1.le, mul_pow, mul_pow, mul_pow, mul_pow]; ring
  · have hα0 : 0 < α := (by positivity : 0 < sqrt (exp 1) / 2).trans hα
    have hL : 1 < α * (2 / sqrt (exp 1)) :=
      (by field_simp : 1 = sqrt (exp 1) / 2 * (2 / sqrt (exp 1))).trans_lt
        (mul_lt_mul_of_pos_right hα (by positivity))
    filter_upwards [eventually_ge_atTop 5, eventually_scaled_gt hα0 hL
      ((eventually_ge_atTop 5).mono fun _ => multiSphereTowerVol_pos) multiSph_lim]
      with n hn ⟨hr2, hgt⟩
    obtain ⟨a, b, s₁, ha, hs, hrl⟩ := multiSph_real_alpha hn hα0 hr2
    exact ⟨a, b, s₁, _, ha, hs, hgt, hrl⟩
  · have hlt : α * (2 / sqrt (exp 1)) < 1 :=
      (mul_lt_mul_of_pos_right hα (by positivity)).trans_eq (by field_simp)
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_sphere_ceil.const_mul α).eventually (isOpen_Iio.mem_nhds hlt)]
      with n hn hub L hne hL hdim hrad
    have hbd := multiSphere_simplyConnected_sharp_rate.2.2.1 L α hne hα0 hL hrad
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp only [] at hbd
    rw [hdim, show 8 * Real.pi * α ^ 2 / (n : ℝ) = α ^ 2 * (8 * Real.pi / (n : ℝ)) by ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hα0.le, mul_pow] at hbd
    have hvs := unitSphereVolume_pos n
    have h1 : (α ^ n * sqrt (8 * Real.pi / (n : ℝ)) ^ n / unitSphereVolume n) ^
        (1 / (n : ℝ)) < 1 := by
      rwa [mul_div_assoc, mul_rpow (by positivity) (by positivity), ← rpow_natCast α,
        ← rpow_mul hα0.le, mul_one_div, div_self hn0.ne', rpow_one]
    refine hbd.trans_lt ?_
    rw [← div_lt_one hvs]; by_contra hge
    exact not_lt_of_ge (one_le_rpow (not_lt.mp hge) (by positivity)) h1

end Mathoverflow314701

/-- Affirmative resolution of MathOverflow 314701 (scalar curvature, diameter, and volume). -/
theorem OMA.solution : type_of% @OMA.S_mo_314701.main := by
  intro n hn
  exact Mathoverflow314701.mathoverflow_314701 n hn

