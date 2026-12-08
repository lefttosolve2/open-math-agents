import Mathlib

/-!
# Two questions on topological and geometric structure of projections in a simple C*-algebra

Source: https://mathoverflow.net/questions/202052
Credit: @SirMacke

This file states the first question of the post (the second question, about sectional curvature
and "canonical" isometries for matrix algebras with their "natural" metrics, is not stated here):

  Let `A` be a simple C*-algebra. Assume that the space of projections has a connected component
  homeomorphic to the complex Grassmannian `G(k,n)`. Is it true that, for all `k' < k`, the space
  of projections has a connected component homeomorphic to `G(k',n)`?

Conventions.
* A C*-algebra need not be unital (`NonUnitalCStarAlgebra`); unital ones are included.
  It is *simple* when it is nonzero and its only closed two-sided ideals are `0` and `A`.
* The space of projections is the set of `p` with `p * p = p` and `star p = p`, with the subspace
  (norm) topology.
* The complex Grassmannian `G(k,n)` of `k`-dimensional subspaces of `ℂ^n` is realised, as usual,
  as the space of orthogonal projections of `ℂ^n` of rank `k`, i.e. self-adjoint idempotent
  `n × n` complex matrices of trace `k`, with the subspace topology of `Matrix (Fin n) (Fin n) ℂ`
  (a subspace corresponds to the orthogonal projection onto it; this is a homeomorphism for the
  usual topology of the Grassmannian).
* We read the question for a genuine Grassmannian, `0 < k < n`. (For `k = n` the space `G(n,n)` is
  a point, and the isolated projection `0` would make the question trivially false, e.g. for
  `A = ℂ`; this degenerate reading is clearly not intended, the question being motivated by
  matrix algebras.) The conclusion is asked for every `k' < k`, including `k' = 0`.
-/

namespace OMA.S_mo_202052

/-- A (possibly non-unital) C*-algebra is simple if it is nonzero and has no closed two-sided
ideals other than `0` and itself. -/
def IsSimpleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- The space of projections (self-adjoint idempotents) of `A`, with the subspace topology. -/
abbrev Projections (A : Type*) [NonUnitalCStarAlgebra A] : Type _ :=
  {p : A // IsStarProjection p}

/-- The complex Grassmannian `G(k,n)`, as the space of orthogonal projections of `ℂ^n` of rank `k`
(self-adjoint idempotent matrices of trace `k`), with the subspace topology. -/
abbrev Grassmannian (k n : ℕ) : Type :=
  {P : Matrix (Fin n) (Fin n) ℂ // IsStarProjection P ∧ P.trace = (k : ℂ)}

theorem main :
    ∀ (A : Type) [NonUnitalCStarAlgebra A], IsSimpleCStarAlgebra A →
      ∀ k n : ℕ, 0 < k → k < n →
        (∃ p : Projections A, Nonempty (connectedComponent p ≃ₜ Grassmannian k n)) →
        ∀ k' : ℕ, k' < k →
          ∃ p : Projections A, Nonempty (connectedComponent p ≃ₜ Grassmannian k' n) := by
  sorry

end OMA.S_mo_202052
