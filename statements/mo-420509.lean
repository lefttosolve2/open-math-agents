import Mathlib

/-!
# Must a space that is a locally injective continuous image of `ℝ^n` be a manifold?

Source: https://mathoverflow.net/questions/420509
-- Credit: @max-otc

Claim (the asker's question, stated as a conjecture): let `X ⊆ ℝ^m` be such that for every
`x ∈ X` and every open `U ⊆ ℝ^m` containing `x`, there is an open `V ⊆ U` containing `x`
such that `V ∩ X` is the image of some injective continuous map `f : ℝ^n → ℝ^m`.
Then `X` (with the subspace topology) is a topological `n`-manifold.

Conventions: `ℝ^k` is `EuclideanSpace ℝ (Fin k)`. "`X` is a topological `n`-manifold" is
rendered as the existence of a `ChartedSpace (EuclideanSpace ℝ (Fin n))` structure on the
subtype `X` (Hausdorffness and second countability are inherited from `ℝ^m`).
The statement is for all `m`, `n`, and `X`.
-/

namespace OMA.S_mo_420509

/-- The local injective-image property from the question. -/
def LocallyInjectiveImage (m n : ℕ) (X : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x ∈ X, ∀ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U → x ∈ U →
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
      ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        Continuous f ∧ Function.Injective f ∧ Set.range f = V ∩ X

theorem main : ∀ m n : ℕ, ∀ X : Set (EuclideanSpace ℝ (Fin m)),
    LocallyInjectiveImage m n X →
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X) := by
  sorry

end OMA.S_mo_420509
