import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Characterization of nuclear functionals via pointwise totally bounded sets

Let `X` be a complex Banach space and let `B(X) = X →L[ℂ] X` be the space of bounded linear
operators on `X`. A linear functional `u : B(X) → ℂ` is called *nuclear* if there exist scalars
`λₙ ∈ ℂ`, vectors `xₙ ∈ X`, and continuous linear functionals `fₙ ∈ X*` with
`∑ₙ ‖λₙ‖ < ∞`, `supₙ ‖xₙ‖ ≤ 1`, `supₙ ‖fₙ‖ ≤ 1`, and `u(A) = ∑ₙ λₙ fₙ(A xₙ)` for every
`A ∈ B(X)`.

Let `B_pc(X)` denote `B(X)` endowed with the locally convex uniformity and topology of pointwise
convergence on `X` (so `T ⊆ B_pc(X)` is totally bounded if and only if `{A x | A ∈ T}` is totally
bounded in `X` for every `x ∈ X`). Every nuclear functional is continuous on each totally bounded
subset `T ⊆ B_pc(X)` for the induced pointwise-convergence topology.

* **Question** (Sergei Akbarov, MathOverflow 327888): Is a linear functional `u : B(X) → ℂ` nuclear
  if and only if it is continuous on each totally bounded subset `T ⊆ B_pc(X)` with respect to the
  topology induced from `B_pc(X)`, at least when `X` has the approximation property?

Source: https://mathoverflow.net/questions/327888
-/

namespace OMA.S_mo_327888

/-- A linear functional `u` on `B(X)` is nuclear if `u(A) = ∑ₙ λₙ fₙ(A xₙ)` for all `A ∈ B(X)`
with `∑ₙ ‖λₙ‖ < ∞`, `‖xₙ‖ ≤ 1`, and `‖fₙ‖ ≤ 1`. -/
def IsNuclearFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : (X →L[ℂ] X) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (lam : ℕ → ℂ) (x : ℕ → X) (f : ℕ → StrongDual ℂ X),
    Summable (fun n => ‖lam n‖) ∧
    (∀ n : ℕ, ‖x n‖ ≤ 1) ∧
    (∀ n : ℕ, ‖f n‖ ≤ 1) ∧
    ∀ A : X →L[ℂ] X, HasSum (fun n => lam n * f n (A (x n))) (u A)

/-- Continuity of `u : B(X) → ℂ` on every totally bounded subset of `B_pc(X)` with respect to the
topology of pointwise convergence induced from `B_pc(X)`. -/
def ContinuousOnPointwiseTotallyBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : (X →L[ℂ] X) →ₗ[ℂ] ℂ) : Prop :=
  let uPc : UniformSpace (X →L[ℂ] X) :=
    UniformSpace.comap (fun (A : X →L[ℂ] X) (x : X) => A x) (Pi.uniformSpace fun _ : X => X)
  ∀ T : Set (X →L[ℂ] X),
    @TotallyBounded (X →L[ℂ] X) uPc T →
    @ContinuousOn (X →L[ℂ] X) ℂ uPc.toTopologicalSpace inferInstance u T

/-- Grothendieck's approximation property for a complex Banach space `X`: the identity operator can
be approximated uniformly on every compact subset `K ⊆ X` by bounded finite-rank operators. -/
def HasApproximationProperty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ F : X →L[ℂ] X, Module.Finite ℂ (LinearMap.range F.toLinearMap) ∧
      ∀ x ∈ K, ‖F x - x‖ < ε

/-- For every complex Banach space `X` with the approximation property, is a linear functional on
`B(X)` nuclear if and only if it is continuous on every totally bounded subset of `B_pc(X)`? -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
      HasApproximationProperty X →
      ∀ u : (X →L[ℂ] X) →ₗ[ℂ] ℂ,
        IsNuclearFunctional u ↔ ContinuousOnPointwiseTotallyBounded u := by
  sorry

end OMA.S_mo_327888
