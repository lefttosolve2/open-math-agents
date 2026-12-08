import Mathlib

/-!
# The density of the image of a unitary irrep (a generalization of Burnside's theorem)

Source: https://mathoverflow.net/questions/415161 (MathOverflow user Eric_Kubischta, 2022-02-01;
CC BY-SA).

Motivated by Burnside's theorem that the image of a finite-dimensional complex irreducible
representation spans `End(V)`, the author asks whether for a unitary irreducible representation
`π : SE₃ → 𝓤(V)` of the special Euclidean group `SE₃ = ℝ³ ⋊ SO(3)` on an infinite-dimensional
complex Hilbert space `V`, the image `π(SE₃)` spans a dense subspace of the unitary operators
`𝓤(V)`, and specifically asks whether this holds when `V = L²(S²)` is the Hilbert space of
square-integrable functions on the two-sphere.

Conventions:
- `SE₃` is formalized as the product space `EuclideanSpace ℝ (Fin 3) × SO(3)` carrying its
  standard product topology and the semidirect-product law `(a, R) * (b, S) = (a + R b, R S)`,
  where `SO(3) = Matrix.specialOrthogonalGroup (Fin 3) ℝ` acts via `Matrix.toEuclideanLin`.
- `S²` is the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` equipped with
  two-dimensional Hausdorff (surface area) measure `μH[2]`, and `L²(S²)` is
  `MeasureTheory.Lp ℂ 2 μH[2]`.
- A unitary irreducible representation `π : SE₃ → (V ≃ₗᵢ[ℂ] V)` is a strongly continuous
  homomorphism into the surjective complex-linear isometries of `V` such that `V` is nontrivial
  and the only closed `π(SE₃)`-invariant subspaces of `V` are `⊥` and `⊤`; we also include
  faithfulness (`Function.Injective π`), as noted in the discussion of non-triviality.
- Bounded operators `V →L[ℂ] V` carry Mathlib's standard operator-norm topology, and spanning a
  dense subspace over `𝓤(V)` means `unitaryOperators V ⊆ closure (repSpan V π)`. (We state the
  concrete `V = L²(S²)` question directly; a negative answer for `L²(S²)` also refutes the general
  statement for arbitrary infinite-dimensional Hilbert spaces `V`.)
-/

namespace OMA.S_mo_415161

/-- Euclidean three-space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The three-dimensional special orthogonal group `SO(3)`. -/
abbrev SO3 : Type := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- The unit two-sphere `S² ⊂ ℝ³`. -/
abbrev Sphere2 : Type := ↥(Metric.sphere (0 : R3) 1)

/-- The Hilbert space `L²(S²)` of complex square-integrable functions on `S²` with respect to
two-dimensional Hausdorff (surface area) measure. -/
abbrev L2Sphere : Type :=
  MeasureTheory.Lp ℂ 2
    (MeasureTheory.Measure.hausdorffMeasure 2 : MeasureTheory.Measure Sphere2)

/-- The standard orthogonal linear action of `SO(3)` on `ℝ³`. -/
noncomputable def so3Act (R : SO3) (x : R3) : R3 :=
  Matrix.toEuclideanLin R.1 x

/-- The special Euclidean group `SE₃ = ℝ³ ⋊ SO(3)` with its standard product topology. -/
abbrev SE3 : Type := R3 × SO3

/-- The identity element of `SE₃ = ℝ³ ⋊ SO(3)`. -/
noncomputable def se3One : SE3 := (0, 1)

/-- Semidirect-product multiplication `(a, R) * (b, S) = (a + R b, R S)` on `SE₃`. -/
noncomputable def se3Mul (g h : SE3) : SE3 :=
  (g.1 + so3Act g.2 h.1, g.2 * h.2)

/-- A strongly continuous unitary representation of `SE₃` on a complex Hilbert space `V`. -/
def IsUnitaryRep (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : SE3 → (V ≃ₗᵢ[ℂ] V)) : Prop :=
  π se3One = LinearIsometryEquiv.refl ℂ V ∧
  (∀ (g h : SE3) (v : V), π (se3Mul g h) v = π g (π h v)) ∧
  ∀ v : V, Continuous (fun g : SE3 => π g v)

/-- A topologically irreducible strongly continuous unitary representation of `SE₃` on `V`. -/
def IsIrreducibleUnitaryRep (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : SE3 → (V ≃ₗᵢ[ℂ] V)) : Prop :=
  Nontrivial V ∧
  IsUnitaryRep V π ∧
  ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
    (∀ (g : SE3) (w : V), w ∈ W → π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The set `𝓤(V)` of unitary operators on `V` inside `V →L[ℂ] V`. -/
def unitaryOperators (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] : Set (V →L[ℂ] V) :=
  Set.range (fun U : V ≃ₗᵢ[ℂ] V => U.toLinearIsometry.toContinuousLinearMap)

/-- The complex linear span of the image `π(SE₃)` inside `V →L[ℂ] V`. -/
noncomputable def repSpan (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (π : SE3 → (V ≃ₗᵢ[ℂ] V)) : Submodule ℂ (V →L[ℂ] V) :=
  Submodule.span ℂ
    (Set.range (fun g : SE3 => (π g).toLinearIsometry.toContinuousLinearMap))

theorem main :
    ∀ π : SE3 → (L2Sphere ≃ₗᵢ[ℂ] L2Sphere),
      IsIrreducibleUnitaryRep L2Sphere π →
      Function.Injective π →
        unitaryOperators L2Sphere ⊆
          closure (repSpan L2Sphere π : Set (L2Sphere →L[ℂ] L2Sphere)) := by
  sorry

end OMA.S_mo_415161
