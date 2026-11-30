import Mathlib

/-!
# MathOverflow 168954: connected open base with connected complements

Source: https://mathoverflow.net/questions/168954
-- Credit: @max-otc

Claim (the asker's question, which an answer refutes with a planar example):
let `X` be an infinite regular topological space that is connected and locally connected.
If no point of `X` is a cut point, then `X` has a base of connected open sets whose
complements (with respect to `X`) are also connected.

Conventions: a cut point is a point `x` such that `X \ {x}` is disconnected, so "no cut point"
means `{x}ᶜ` is preconnected for every `x`. Regularity is Mathlib's `RegularSpace`.
The open sets in the base are required to be connected (`IsConnected`, hence nonempty).
Their complements are required to be preconnected (`IsPreconnected`), so that the empty
complement, arising from `U = X`, is allowed.
-/

namespace OMA.S_mo_168954

universe u

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [RegularSpace X] [Infinite X]
      [ConnectedSpace X] [LocallyConnectedSpace X],
      (∀ x : X, IsPreconnected ({x}ᶜ : Set X)) →
      TopologicalSpace.IsTopologicalBasis
        {U : Set X | IsOpen U ∧ IsConnected U ∧ IsPreconnected Uᶜ} := by
  sorry

end OMA.S_mo_168954
