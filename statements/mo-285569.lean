import Mathlib

/-!
# A rigid, locally homogeneous topological space
Source: https://mathoverflow.net/questions/285569

The asker (Banakh) asks whether there is a rigid topological space X (its only self-homeomorphism
is the identity) such that any two points x, y have open neighbourhoods O_x, O_y and a homeomorphism
h : O_x -> O_y with h(x) = y.

Claim: yes, there is an infinite T0 example. Precisely, there is an infinite T0 space X such that every
self-homeomorphism is the identity, and for all x y there are open sets U containing x and V containing y
and a homeomorphism h : U -> V with h(x) = y. (The example is the natural numbers with the upper-set
(Alexandrov) topology; the neighbourhoods are the up-sets, all isomorphic to the whole space.)
The infinite hypothesis rules out the trivial one-point space. The example is not Hausdorff, and
the Hausdorff case is not claimed.
-/

namespace OMA.S_mo_285569

theorem main : ∃ (X : Type) (_ : TopologicalSpace X), T0Space X ∧ Infinite X ∧
    (∀ h : X ≃ₜ X, h = Homeomorph.refl X) ∧
    ∀ x y : X, ∃ (U V : Set X), IsOpen U ∧ IsOpen V ∧ ∃ (hx : x ∈ U) (_ : y ∈ V),
      ∃ h : U ≃ₜ V, (h ⟨x, hx⟩ : X) = y := by
  sorry

end OMA.S_mo_285569
