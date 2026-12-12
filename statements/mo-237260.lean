import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stability of the covariant Laplacian in Coulomb gauge
Source: https://mathoverflow.net/questions/237260

Use the Hodge and Fredholm setting implicit in the question, e.g. a closed
surface. The assumptions on the Green operator matter. On an unrestricted
open surface even ker(d_A d_A*) = ker(d_A*) can fail (take the flat
connection and a linear harmonic coefficient on the plane).

X is the order-two domain of top forms, Y their L² space, A = d_A d_A*,
δ = d_A*, and M is the signed bracket perturbation on one-forms Z.
G is the Green operator including projection off the harmonic part.
The first two identities express inversion on exact forms and the fact
that δ kills the harmonic part. The range of A = im d_A is characterized
by orthogonality to harmonic top forms h.

The Coulomb condition is orthogonality of α to gradients. The pairing
identity is the invariant Lie algebra inner product identity: *h is
parallel, so moving the bracket to the other side gives the pairing
of α with the covariant gradient of the signed bracket of *x and *h.
The sign can be absorbed in bracket according to the difference convention.
This is what prevents the range tilting. The final estimate follows from
the small coefficient estimate in the question times the fixed Green
bound. No Yang–Mills hypothesis is needed.

We prove actual kernel and range equality and unique solvability on the
Hodge complement G A x = x. Elliptic regularity gives the smooth version.
-/

open scoped RealInnerProductSpace NNReal

namespace OMA.S_mo_237260

theorem main : ∀ {X Y Z W H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (A : X →ₗ[ℝ] Y) (δ : X →ₗ[ℝ] Z) (M : Z →ₗ[ℝ] Y) (G : Y →ₗ[ℝ] X)
    (test : H → Y) (α : Z) (grad : W → Z) (bracket : X → H → W) (k : ℝ≥0),
    (∀ y ∈ LinearMap.range A, A (G y) = y) →
    (∀ x, δ (G (A x)) = δ x) →
    (∀ y, y ∈ LinearMap.range A ↔ ∀ h, ⟪y, test h⟫ = 0) →
    (∀ w, ⟪α, grad w⟫ = 0) →
    (∀ x h, ⟪M (δ x), test h⟫ = ⟪α, grad (bracket x h)⟫) →
    k < 1 → (∀ y, ‖M (δ (G y))‖ ≤ k * ‖y‖) →
    LinearMap.ker (A + M.comp δ) = LinearMap.ker A ∧
    LinearMap.range (A + M.comp δ) = LinearMap.range A ∧
    ∀ y ∈ LinearMap.range A, ∃! x, G (A x) = x ∧ A x + M (δ x) = y := by
  sorry

end OMA.S_mo_237260
