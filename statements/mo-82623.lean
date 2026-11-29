import Mathlib

/-!
# Continuity of a union of an increasing chain of continuous functions

Source: https://mathoverflow.net/questions/82623
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question 1 of the post: `X`, `Y` topological spaces, `I` a nonempty index set, `(X_i)` a chain of
subsets of `X` (totally ordered by inclusion) with union `X`, each `X_i` dense in `X`,
`f_i : X_i → Y` continuous (subspace topology) with `f_j` extending `f_i` whenever `X_i ⊆ X_j`.
"Is `f = ⋃ f_i` a continuous function `X → Y`?"
`main` states that the answer is yes: there is a continuous `g : X → Y` extending every `f_i`
(such `g` is then exactly the union `f`). The answer gives a counterexample
(`X = [0,1]`, `Y` the Sierpinski space), so `main` is false.
-/

namespace OMA.S_mo_82623

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (I : Type) [Nonempty I]
    (S : I → Set X) (f : (i : I) → S i → Y),
    (∀ i j, S i ⊆ S j ∨ S j ⊆ S i) → (⋃ i, S i) = Set.univ → (∀ i, Dense (S i)) →
    (∀ i, Continuous (f i)) →
    (∀ i j (h : S i ⊆ S j) (x : S i), f j ⟨x, h x.2⟩ = f i x) →
    ∃ g : X → Y, Continuous g ∧ ∀ i (x : S i), g x = f i x := by sorry

end OMA.S_mo_82623
