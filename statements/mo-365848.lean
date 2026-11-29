import Mathlib

/-!
# When almost all points are not isolated in all subspaces

Source: https://mathoverflow.net/questions/365848
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question considers topological spaces `X` such that every subset `A ⊆ X`, as a subspace, has
only finitely many isolated points (a point `x` of `A` is isolated when `{x}` is open in `A`),
and asks for a characterisation. The answer proves: this holds iff `ℕ` does not embed in `X`,
iff for every sequence `U : ℕ → Set X` of open sets there is `k` with `U k ⊆ ⋃_{n ≠ k} U n`.
`main` formalises this equivalence of the question's property with the open-set criterion,
for an arbitrary topological space (the question's compact `T₀` hypotheses are not needed).
-/

namespace OMA.S_mo_365848

theorem main : ∀ (X : Type) [TopologicalSpace X],
    ((∀ A : Set X, {x : A | IsOpen ({x} : Set A)}.Finite) ↔
      (∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → ∃ k, U k ⊆ ⋃ n, ⋃ (_ : n ≠ k), U n)) := by sorry

end OMA.S_mo_365848
