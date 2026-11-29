import Mathlib

/-!
# Is the union of a chain of compatible continuous functions on dense subspaces continuous?

Source: https://mathoverflow.net/questions/82623

Question 1 (MathOverflow 82623, 2011). Let `X` and `Y` be topological spaces, `I ≠ ∅` an index
set, and `{X_i}_{i ∈ I}` a chain (under inclusion) of subsets of `X` with `⋃ X_i = X` and every
`X_i` dense in `X`. Let `f_i : X_i → Y` be continuous (for the subspace topology on `X_i`) with
`f_j` extending `f_i` whenever `X_i ⊆ X_j`, and let `f := ⋃ f_i : X → Y`. Is `f` continuous?

`main` states the negative answer: there are such data for which `f` is not continuous.

Conventions:
* The chain condition is `X_i ⊆ X_j ∨ X_j ⊆ X_i` for all `i, j`.
* Each `f i` is a function on the subtype `Xs i` with the subspace topology.
* `f = ⋃ f_i` is expressed as a function `g : X → Y` agreeing with every `f i` on `Xs i`; such a
  `g` exists and is unique because the `X_i` are compatible and cover `X`.
-/

namespace OMA.S_mo_82623

/-- It is not true that the union of a chain of compatible continuous functions defined on
dense subspaces covering `X` is always continuous. -/
theorem main :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (I : Type) [Nonempty I]
      (Xs : I → Set X) (f : ∀ i, Xs i → Y),
      (∀ i j, Xs i ⊆ Xs j ∨ Xs j ⊆ Xs i) →
      (⋃ i, Xs i) = Set.univ →
      (∀ i, Dense (Xs i)) →
      (∀ i, Continuous (f i)) →
      (∀ i j (x : X) (hi : x ∈ Xs i) (hj : x ∈ Xs j), Xs i ⊆ Xs j → f j ⟨x, hj⟩ = f i ⟨x, hi⟩) →
      ∀ g : X → Y, (∀ i (x : X) (hx : x ∈ Xs i), g x = f i ⟨x, hx⟩) → Continuous g := by
  sorry

end OMA.S_mo_82623
