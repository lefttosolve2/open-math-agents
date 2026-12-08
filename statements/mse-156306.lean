import Mathlib

/-!
# A group in which every element has order dividing 3 need not be abelian

The question: if every element of a group `G` has order `3` (apart from the identity), must `G` be abelian? No. Stated: there is a group with `g³ = 1` for every `g` and two elements that do not commute. The example is the Heisenberg group mod 3: triples `(a, b, c)` over `ℤ/3` with `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`; `(1,0,0)` and `(0,1,0)` do not commute.

Source: https://math.stackexchange.com/questions/156306
-/

namespace OMA.S_mse_156306

theorem main : ∃ (G : Type) (_ : Group G), (∀ g : G, g ^ 3 = 1) ∧ ∃ a b : G, a * b ≠ b * a := by
  sorry

end OMA.S_mse_156306
