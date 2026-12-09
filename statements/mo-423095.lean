import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Is the range of the exterior covariant derivative closed in `L^2`?

Source: https://mathoverflow.net/questions/423095
Author: MyShepherd (May 22, 2022)

Let `(M, g)` be a compact smooth Riemannian `n`-manifold with Levi-Civita connection `cov`,
Riemannian volume measure `μ`, Hilbert space `H₁ = H^1 Γ(T^*M ⊗ TM)` obtained by completing
smooth sections of `T^*M ⊗ TM` under `(V, W)_{H^1} = (V, W)_{L^2} + (∇V, ∇W)_{L^2}`, and Hilbert
space `L₂ = L^2 Γ(Λ^2 T^*M ⊗ TM)` obtained by completing smooth `TM`-valued `2`-forms under
`(F, G)_{L^2} = ∫_M (F, G)_g dμ`. Does the continuous linear exterior covariant derivative
`D : H₁ →L[ℝ] L₂` extending `(dE)(u, v) = (∇_u E)(v) - (∇_v E)(u)` always have closed range?
-/

namespace OMA.S_mo_423095

open scoped Bundle ContDiff Manifold

/-- Model fiber `ℝ^n →L[ℝ] ℝ^n` of the tensor bundle `T^*M ⊗ TM`. -/
abbrev EndModel (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-- Model fiber `ℝ^n →L[ℝ] ℝ^n →L[ℝ] ℝ^n` of the tensor bundle `T^*M ⊗ T^*M ⊗ TM`. -/
abbrev BilinModel (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) →L[ℝ] EndModel n

/-- Fiber `T_x M →L[ℝ] T_x M` of the tensor bundle `T^*M ⊗ TM`. -/
abbrev EndBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) : Type _ :=
  TangentSpace (𝓡 n) (M := M) x →L[ℝ] TangentSpace (𝓡 n) (M := M) x

/-- Fiber `T_x M →L[ℝ] T_x M →L[ℝ] T_x M` of the tensor bundle `T^*M ⊗ T^*M ⊗ TM`. -/
abbrev BilinBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) : Type _ :=
  TangentSpace (𝓡 n) (M := M) x →L[ℝ] EndBundle n M x

/-- The real module `Γ(T^*M ⊗ TM)` of smooth sections of `T^*M ⊗ TM`. -/
def smoothEndSubmodule (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] :
    Submodule ℝ (∀ x : M, EndBundle n M x) where
  carrier := {E | ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EndModel n)) ∞
    (fun x : M => Bundle.TotalSpace.mk' (EndModel n) x (E x))}
  add_mem' hE hF := hE.add_section hF
  zero_mem' := Bundle.contMDiff_zeroSection ℝ (EndBundle n M)
  smul_mem' _ _ hE := contMDiff_const.smul_section hE

/-- The real module `Γ(Λ^2 T^*M ⊗ TM)` of smooth alternating `TM`-valued `2`-forms, realized as
skew-symmetric smooth sections of `T^*M ⊗ T^*M ⊗ TM`. -/
def smoothTwoFormSubmodule (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] :
    Submodule ℝ (∀ x : M, BilinBundle n M x) where
  carrier := {F | ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, BilinModel n)) ∞
      (fun x : M => Bundle.TotalSpace.mk' (BilinModel n) x (F x)) ∧
    ∀ (x : M) (u v : TangentSpace (𝓡 n) x), F x u v + F x v u = 0}
  add_mem' {F G} hF hG := ⟨hF.1.add_section hG.1, fun x u v =>
    ((add_add_add_comm (F x u v) (G x u v) (F x v u) (G x v u)).trans
      (congrArg₂ (· + ·) (hF.2 x u v) (hG.2 x u v))).trans (add_zero 0)⟩
  zero_mem' := ⟨Bundle.contMDiff_zeroSection ℝ (BilinBundle n M), fun _ _ _ => add_zero 0⟩
  smul_mem' c {F} hF := ⟨contMDiff_const.smul_section hF.1, fun x u v =>
    ((smul_add c (F x u v) (F x v u)).symm.trans (congrArg (c • ·) (hF.2 x u v))).trans
      (smul_zero c)⟩

/-- Pointwise induced covariant derivative `(∇_u E)_x(v) = (∇_u (E ṽ))_x - E_x((∇_u ṽ)_x)` of a
section `E` of `T^*M ⊗ TM`, where `ṽ` extends `v ∈ T_x M`. -/
noncomputable def endCovDerivAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : ∀ x : M, EndBundle n M x) (x : M) (u v : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) x :=
  cov (fun y => E y (FiberBundle.extend (EuclideanSpace ℝ (Fin n))
      (E := (TangentSpace (𝓡 n) : M → Type _)) v y)) x u -
    E x (cov (FiberBundle.extend (EuclideanSpace ℝ (Fin n))
      (E := (TangentSpace (𝓡 n) : M → Type _)) v) x u)

/-- Pointwise exterior covariant derivative `(dE)_x(u, v) = (∇_u E)_x(v) - (∇_v E)_x(u)` of a
section `E` of `T^*M ⊗ TM`, taking values in `Λ^2 T^*M ⊗ TM`. -/
noncomputable def extCovDerivAt {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : ∀ x : M, EndBundle n M x) (x : M) (u v : TangentSpace (𝓡 n) x) :
    TangentSpace (𝓡 n) x :=
  endCovDerivAt cov E x u v - endCovDerivAt cov E x v u

/-- Orthonormal basis of `(T_x M, g_x)` for a Riemannian manifold `(M, g)`. -/
noncomputable def tangentONB {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) ℝ
      (TangentSpace (𝓡 n) x) :=
  @stdOrthonormalBasis ℝ _ (TangentSpace (𝓡 n) x) _ _
    (inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n))))

/-- Local Riemannian volume density `√(det (g(∂_i, ∂_j)))` of a chart `e` on `(M, g)`. -/
noncomputable def riemannianChartDensity (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ENNReal :=
  ENNReal.ofReal (Real.sqrt (Matrix.det (Matrix.of fun i j : Fin n =>
    inner ℝ
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1)))))

/-- Predicate asserting that `μ` is the Riemannian volume measure `dVol_g` on `(M, g)`. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (μ : MeasureTheory.Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    MeasureTheory.Measure.map e (μ.restrict e.source) =
      (MeasureTheory.volume.restrict e.target).withDensity (riemannianChartDensity n M e)

/-- The `L^2` inner product `(V, W)_{L^2} = ∫_M (V, W)_g dμ` on `Γ(T^*M ⊗ TM)`. -/
noncomputable def l2EndInner {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (μ : MeasureTheory.Measure M) (V W : smoothEndSubmodule n M) : ℝ :=
  ∫ x : M, (∑ i, inner ℝ (V.1 x (tangentONB x i)) (W.1 x (tangentONB x i))) ∂μ

/-- The `H^1` inner product `(V, W)_{H^1} = (V, W)_{L^2} + (∇V, ∇W)_{L^2}` on `Γ(T^*M ⊗ TM)`. -/
noncomputable def h1EndInner {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (μ : MeasureTheory.Measure M) (V W : smoothEndSubmodule n M) : ℝ :=
  l2EndInner μ V W +
    ∫ x : M, (∑ i, ∑ j,
      inner ℝ (endCovDerivAt cov V.1 x (tangentONB x i) (tangentONB x j))
        (endCovDerivAt cov W.1 x (tangentONB x i) (tangentONB x j))) ∂μ

/-- The `L^2` inner product `(F, G)_{L^2} = ∫_M (F, G)_g dμ` on `Γ(Λ^2 T^*M ⊗ TM)`. -/
noncomputable def l2TwoFormInner {n : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (μ : MeasureTheory.Measure M) (F G : smoothTwoFormSubmodule n M) : ℝ :=
  ∫ x : M, ((1 / 2 : ℝ) * ∑ i, ∑ j,
    inner ℝ (F.1 x (tangentONB x i) (tangentONB x j))
      (G.1 x (tangentONB x i) (tangentONB x j))) ∂μ

/-- Predicate asserting that `(H, ι)` is a Hilbert-space completion of a real module `S` equipped
with inner product `ip`. -/
def IsHilbertCompletion {S : Type*} [AddCommGroup S] [Module ℝ S] (ip : S → S → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : S →ₗ[ℝ] H) : Prop :=
  CompleteSpace H ∧ DenseRange ι ∧ ∀ u v : S, inner ℝ (ι u) (ι v) = ip u v

/-- Predicate asserting that `D : H₁ →L[ℝ] L₂` extends the exterior covariant derivative
`d : Γ(T^*M ⊗ TM) → Γ(Λ^2 T^*M ⊗ TM)` along the completion maps `ι₁` and `ι₂`. -/
def ExtendsExtCovDeriv {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (ι₁ : smoothEndSubmodule n M →ₗ[ℝ] H₁)
    {L₂ : Type*} [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
    (ι₂ : smoothTwoFormSubmodule n M →ₗ[ℝ] L₂) (D : H₁ →L[ℝ] L₂) : Prop :=
  ∀ (E : smoothEndSubmodule n M) (F : smoothTwoFormSubmodule n M),
    (∀ (x : M) (u v : TangentSpace (𝓡 n) x), F.1 x u v = extCovDerivAt cov E.1 x u v) →
      D (ι₁ E) = ι₂ F

/-- Does the continuous linear exterior covariant derivative
`d : H^1 Γ(T^*M ⊗ TM) → L^2 Γ(Λ^2 T^*M ⊗ TM)` have closed range in `L^2` on every compact smooth
Riemannian manifold `(M, g)`? -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [MeasurableSpace M] [BorelSpace M]
      [Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)]
      [IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _)]
      (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      [cov.ContMDiffCovariantDerivative ∞]
      (μ : MeasureTheory.Measure M),
      cov.IsMetricCompatible →
      cov.torsion = 0 →
      IsRiemannianVolume n M μ →
      ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
        (ι₁ : smoothEndSubmodule n M →ₗ[ℝ] H₁)
        (L₂ : Type) [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
        (ι₂ : smoothTwoFormSubmodule n M →ₗ[ℝ] L₂)
        (D : H₁ →L[ℝ] L₂),
        IsHilbertCompletion (h1EndInner cov μ) ι₁ →
        IsHilbertCompletion (l2TwoFormInner μ) ι₂ →
        ExtendsExtCovDeriv cov ι₁ ι₂ D →
        IsClosed (Set.range D) := by
  sorry

end OMA.S_mo_423095
