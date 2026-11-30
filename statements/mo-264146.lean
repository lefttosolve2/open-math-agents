import Mathlib

/-!
# Transitivity within local-homeomorphism classes

The third question in https://mathoverflow.net/questions/264146 asks when two points
with homeomorphic pointed open neighborhoods lie in the same global orbit.
The claim below tests whether local compactness, second countability, and the
Hausdorff condition together suffice.
-/

namespace OMA.S_mo_264146

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [T2Space X] (x y : X),
      (∃ e : OpenPartialHomeomorph X X, x ∈ e.source ∧ e x = y) →
        ∃ h : X ≃ₜ X, h x = y := by
  sorry

end OMA.S_mo_264146
