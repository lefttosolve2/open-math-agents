import Mathlib

/-!
# When are Hamiltonian symplectomorphisms in the derived subgroup

Source: https://mathoverflow.net/questions/488863
Credit: @bufoproover

On a symplectic manifold `(M, ω)`, the bracket of symplectic vector fields
`X` and `Y` is Hamiltonian with Hamiltonian function `ω(X, Y)`, using the
convention `ι_{Z_f} ω = -df`. If a symplectic vector field `X` generates a
free and proper `ℝ`-action, one can solve `L_X g = f` for every smooth `f`.
Then `Z_f = [X, Z_g]`, so the Hamiltonian vector fields are precisely the
derived Lie subalgebra of the symplectic vector fields.

Now let a Lie group `G`, possibly the symplectomorphism group itself, act
symplectically on `(M, ω)`, and write `ρ_*` for its infinitesimal action.
The derived Lie algebra `[𝔤, 𝔤]` is contained in the preimage under `ρ_*`
of the Hamiltonian vector fields. When are they equal? For a Hamiltonian
action the preimage is all of `𝔤`, so equality amounts to the vanishing of
first Chevalley–Eilenberg cohomology with trivial real coefficients. The
question asks for a characterization that does not require the action to
be Hamiltonian.

The criterion is that `ξ ↦ [ι_{ρ_*(ξ)} ω]` factors through an injective map
from the abelianization of `𝔤` into first de Rham cohomology. Only the
infinitesimal action is needed: it is supplied as a real linear,
bracket-preserving map to smooth symplectic vector fields.

The manifold is finite-dimensional, smooth, Hausdorff, second countable,
and without boundary. A symplectic form is a smooth closed pointwise
nondegenerate two-form, and a smooth vector field is symplectic when its
contraction with the symplectic form is closed. Form arguments in degree
`k` are indexed by `Fin k`, starting at zero. Contraction inserts the
vector field in the first slot. A Hamiltonian is a single globally defined
smooth real-valued function. First de Rham classes are smooth closed
one-forms modulo differences that are differentials of such functions.
The derived Lie algebra is term `1` of the derived series, with `𝔤` at
term `0` and no topological closure.
-/

namespace OMA.S_mo_488863

open scoped Manifold ContDiff

abbrev ManifoldForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace (𝓘(ℝ, E)) x) ℝ (Fin k)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

noncomputable def formInChart {k : ℕ} (α : ManifoldForm E M k) (p : M) :
    E → ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  let e := extChartAt (𝓘(ℝ, E)) p
  fun y =>
    (α (e.symm y)).compContinuousLinearMap
      ((mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, E)) (e.symm : E → M) y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

def IsSmoothClosed {k : ℕ} (α : ManifoldForm E M k) : Prop :=
  ∀ p : M,
    let s := (extChartAt (𝓘(ℝ, E)) p).target
    ContDiffOn ℝ ∞ (formInChart α p) s ∧
      ∀ y ∈ s, extDerivWithin (formInChart α p) s y = 0

abbrev OneFormValues (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace (𝓘(ℝ, E)) x → ℝ

def IsSmoothClosedOneForm (a : OneFormValues E M) : Prop :=
  ∃ α : ManifoldForm E M 1, IsSmoothClosed α ∧
    ∀ x v, a x v = α x (fun _ => v)

noncomputable def contract (sigma : ManifoldForm E M 2)
    (X : (x : M) → TangentSpace (𝓘(ℝ, E)) x) : OneFormValues E M :=
  fun x v => sigma x ![X x, v]

def IsSymplecticForm (sigma : ManifoldForm E M 2) : Prop :=
  IsSmoothClosed sigma ∧
    ∀ (x : M) (v : TangentSpace (𝓘(ℝ, E)) x),
      (∀ w : TangentSpace (𝓘(ℝ, E)) x, sigma x ![v, w] = 0) → v = 0

def IsHamiltonian (sigma : ManifoldForm E M 2)
    (X : (x : M) → TangentSpace (𝓘(ℝ, E)) x) : Prop :=
  ∃ f : M → ℝ, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f ∧
    ∀ (x : M) (v : TangentSpace (𝓘(ℝ, E)) x),
      contract sigma X x v = -(mvfderiv (𝓘(ℝ, E)) f x v)

abbrev ClosedOneForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {a : OneFormValues E M // IsSmoothClosedOneForm a}

def ExactDifference (α β : ClosedOneForm E M) : Prop :=
  ∃ f : M → ℝ, ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ f ∧
    ∀ (x : M) (v : TangentSpace (𝓘(ℝ, E)) x),
      α.val x v - β.val x v = mvfderiv (𝓘(ℝ, E)) f x v

abbrev DeRhamOne (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  Quot (ExactDifference (E := E) (M := M))

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]
      [IsManifold (𝓘(ℝ, E)) ∞ M]
      {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
      (sigma : ManifoldForm E M 2) (hSigma : IsSymplecticForm sigma)
      (rhoStar : 𝔤 →ₗ[ℝ] ((x : M) → TangentSpace (𝓘(ℝ, E)) x))
      (hSmooth : ∀ ξ : 𝔤, ContMDiff (𝓘(ℝ, E)) ((𝓘(ℝ, E)).tangent) ∞
        (fun x : M => (⟨x, rhoStar ξ x⟩ : TangentBundle (𝓘(ℝ, E)) M)))
      (hBracket : ∀ ξ η : 𝔤, rhoStar ⁅ξ, η⁆ =
        VectorField.mlieBracket (𝓘(ℝ, E)) (rhoStar ξ) (rhoStar η))
      (hClosed : ∀ ξ : 𝔤, IsSmoothClosedOneForm (contract sigma (rhoStar ξ))),
      ((LieAlgebra.derivedSeries ℝ 𝔤 1 : Set 𝔤) =
        {ξ : 𝔤 | IsHamiltonian sigma (rhoStar ξ)}) ↔
        ∃ F : (𝔤 ⧸ (LieAlgebra.derivedSeries ℝ 𝔤 1).toSubmodule) → DeRhamOne E M,
          Function.Injective F ∧
            ∀ ξ : 𝔤, F (Submodule.Quotient.mk ξ) =
              Quot.mk (ExactDifference (E := E) (M := M))
                ⟨contract sigma (rhoStar ξ), hClosed ξ⟩ := by
  sorry

end OMA.S_mo_488863
