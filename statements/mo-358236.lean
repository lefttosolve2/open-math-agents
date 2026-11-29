import Mathlib

/-!
# A compact space whose closed subsets are locally connected

Source: https://mathoverflow.net/questions/358236
Problem posted on MathOverflow (CC BY-SA 4.0).

Let `X` be a compact `T₀` space such that every closed subset of `X` is locally connected. The
asker guesses that `X` must be Noetherian (every ascending chain of open sets stabilizes).

The guess is false. Following the answer and comments on the thread: add to an infinite
discrete space `Y` one point whose only open neighbourhood is the whole space. The result is
compact and `T₀`, every closed subset is locally connected, but `Y` itself is an open subset
that is not compact, so the space is not Noetherian.
-/

namespace OMA.S_mo_358236

/-- Compact `T₀` spaces all of whose closed subsets are locally connected need not be
Noetherian. -/
theorem main : ¬ ∀ (X : Type) [TopologicalSpace X], CompactSpace X → T0Space X →
    (∀ C : Set X, IsClosed C → LocallyConnectedSpace C) →
    TopologicalSpace.NoetherianSpace X := by
  sorry

end OMA.S_mo_358236
