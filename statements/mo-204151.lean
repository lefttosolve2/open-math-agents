import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Hess–Schrader–Uhlenbrock inequality for nonsymmetric operators

Source: https://mathoverflow.net/questions/204151
Credit: @omarnazeer12345

We interpret the question with the same scalar heat kernel and a multiplicative
factor of exactly `exp (c * t)` for some real `c`. The base is compact and
without boundary. Heat kernels are normalized against Riemannian volume.
-/

open Bundle Manifold MeasureTheory Set
open scoped Bundle ContDiff Manifold Topology
open scoped BigOperators

namespace OMA.S_mo_204151

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev modelWithCorners (n : ℕ) := 𝓘(ℝ, Model n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (modelWithCorners n) ∞ M]


variable [RiemannianBundle ((TangentSpace (modelWithCorners n)) : M → Type _)]
  [∀ x : M, FiniteDimensional ℝ ((TangentSpace (modelWithCorners n)) x)]
  [IsContMDiffRiemannianBundle (modelWithCorners n) ∞ (Model n) ((TangentSpace (modelWithCorners n)) : M → Type _)]

/-- The metric volume, specified in charts by the square root of the
determinant of the metric Gram matrix. -/
def IsMetricVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ x : M,
    let e := chartAt (Model n) x
    let g : Model n → Matrix (Fin n) (Fin n) ℝ := fun z i j =>
      let A := mfderiv (modelWithCorners n) (modelWithCorners n) e.symm z
      inner ℝ (A (PiLp.single 2 i 1)) (A (PiLp.single 2 j 1))
    Measure.map e (μ.restrict e.source) =
      (volume.restrict e.target).withDensity (fun z => ENNReal.ofReal (Real.sqrt (g z).det))

/-- The Levi-Civita connection is the smooth metric, torsion-free connection. -/
def IsLeviCivita (D : CovariantDerivative (modelWithCorners n) (Model n) ((TangentSpace (modelWithCorners n)) : M → Type _)) : Prop :=
  letI : IsContMDiffRiemannianBundle (modelWithCorners n) 1 (Model n) ((TangentSpace (modelWithCorners n)) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  CovariantDerivative.ContMDiffCovariantDerivative D ∞ ∧ D.IsMetricCompatible ∧ D.torsion = 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Minus the trace of the covariant Hessian plus the potential, with the
trace taken over an orthonormal basis extended locally to vector fields. -/
noncomputable def bundleOperator
    (D : CovariantDerivative (modelWithCorners n) (Model n) ((TangentSpace (modelWithCorners n)) : M → Type _))
    (conn : CovariantDerivative (modelWithCorners n) F E) (V : ∀ x, E x →L[ℝ] E x)
    (s : ∀ x, E x) (x : M) : E x :=
  let b := stdOrthonormalBasis ℝ ((TangentSpace (modelWithCorners n)) x)
  (-(∑ i, (let X := FiberBundle.extend (Model n) (b i)
          conn (fun z => conn s z (X z)) x (X x) - conn s x (D X x (X x))))) + V x (s x)

/-- The scalar Laplace–Beltrami operator with nonnegative sign convention. -/
noncomputable def scalarOperator
    (D : CovariantDerivative (modelWithCorners n) (Model n) ((TangentSpace (modelWithCorners n)) : M → Type _))
    (f : M → ℝ) (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ ((TangentSpace (modelWithCorners n)) x)
  let df : (z : M) → (TangentSpace (modelWithCorners n)) z → ℝ := fun z v => mfderiv (modelWithCorners n) 𝓘(ℝ, ℝ) f z v
  (-(∑ i, (let X := FiberBundle.extend (Model n) (b i)
           let dXf : ℝ := mfderiv (modelWithCorners n) 𝓘(ℝ, ℝ) (fun z => df z (X z)) x (X x)
           dXf - df x (D X x (X x)))))

/-- Smoothness of a field of endomorphisms, in smooth bundle trivializations. -/
def SmoothPotential (V : ∀ x, E x →L[ℝ] E x) : Prop :=
  ∀ a : M,
    let e := trivializationAt F E a
    ContMDiffOn (modelWithCorners n) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun x => (e.continuousLinearMapAt ℝ x).comp ((V x).comp (e.symmL ℝ x))) e.baseSet

variable [MeasurableSpace M]

/-- A scalar heat kernel takes each smooth initial function to a classical
solution with that initial value. Continuity specifies its pointwise representative. -/
def IsScalarHeatKernel (μ : Measure M) (L : (M → ℝ) → M → ℝ)
    (p : ℝ → M → M → ℝ) : Prop :=
  (∀ t > 0, ∀ x, Continuous (p t x)) ∧
  ∀ f : M → ℝ, ContMDiff (modelWithCorners n) 𝓘(ℝ, ℝ) ∞ f →
    ∃ u : ℝ → M → ℝ,
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧ u 0 = f ∧
      ∀ t > 0, (ContMDiff (modelWithCorners n) 𝓘(ℝ, ℝ) 2 (u t)) ∧ ∀ x,
        HasDerivAt (fun τ => u τ x) (-L (u t) x) t ∧
        Integrable (fun y => p t x y * f y) μ ∧
        u t x = ∫ y, p t x y * f y ∂μ

/-- A bundle heat kernel acts fiberwise from the integration variable to
the evaluation variable and represents the classical initial value problem. -/
def IsBundleHeatKernel (μ : Measure M) (L : (∀ x, E x) → (∀ x, E x))
    (K : ℝ → (x y : M) → E y →L[ℝ] E x) : Prop :=
  (∀ t > 0, ∀ x a : M,
    let e := trivializationAt F E a
    ContinuousOn (fun y => (K t x y).comp (e.symmL ℝ y)) e.baseSet) ∧
  ∀ s : ∀ x, E x, ContMDiff (modelWithCorners n) ((modelWithCorners n).prod 𝓘(ℝ, F)) ∞ (fun x => TotalSpace.mk' F x (s x)) →
    ∃ u : ℝ → (x : M) → E x,
      ContinuousOn (fun z : ℝ × M => TotalSpace.mk' F z.2 (u z.1 z.2))
        (Ici 0 ×ˢ univ) ∧ u 0 = s ∧
      ∀ t > 0, (ContMDiff (modelWithCorners n) ((modelWithCorners n).prod 𝓘(ℝ, F)) 2 (fun x => TotalSpace.mk' F x (u t x))) ∧
        ∀ x, HasDerivAt (fun τ => u τ x) (-L (u t) x) t ∧
          Integrable (fun y => K t x y (s y)) μ ∧
          u t x = ∫ y, K t x y (s y) ∂μ

set_option synthInstance.maxHeartbeats 100000 in
/-- The proposed domination when the bundle connection is nonmetric and the
potential is nonsymmetric. The smoothness hypotheses are in the sense of C-infinity. -/
theorem main :
    ∀ {n : ℕ} (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (Model n) M]
    [IsManifold (modelWithCorners n) ∞ M]
    [RiemannianBundle (TangentSpace (modelWithCorners n) : M → Type _)]
    [∀ x : M, FiniteDimensional ℝ (TangentSpace (modelWithCorners n) x)]
    [IsContMDiffRiemannianBundle (modelWithCorners n) ∞ (Model n)
      (TangentSpace (modelWithCorners n) : M → Type _)]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : M → Type*) [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E (modelWithCorners n)]
    [IsContMDiffRiemannianBundle (modelWithCorners n) ∞ F E]
    (μ : Measure M) (hμ : IsMetricVolume (n := n) μ)
    (D : CovariantDerivative (modelWithCorners n) (Model n)
      (TangentSpace (modelWithCorners n) : M → Type _)) (hD : IsLeviCivita (n := n) D)
    (conn : CovariantDerivative (modelWithCorners n) F E)
    (hconn : CovariantDerivative.ContMDiffCovariantDerivative conn ∞)
    (V : ∀ x, E x →L[ℝ] E x) (hV : SmoothPotential (n := n) (F := F) V)
    (hnonmetric : ¬ conn.IsMetricCompatible)
    (hnonsymm : ¬ ∀ (x : M) (u v : E x), inner ℝ (V x u) v = inner ℝ u (V x v))
    (p : ℝ → M → M → ℝ) (K : ℝ → (x y : M) → E y →L[ℝ] E x)
    (hp : IsScalarHeatKernel (n := n) μ (scalarOperator D) p)
    (hK : IsBundleHeatKernel (n := n) (F := F) μ (bundleOperator D conn V) K),
    ∃ c : ℝ, ∀ t > 0, ∀ x y, ‖K t x y‖ ≤ Real.exp (c * t) * p t x y := by
  sorry

end OMA.S_mo_204151
