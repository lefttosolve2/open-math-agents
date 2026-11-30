import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finite.Defs

/-!
# Reconstruction of a finite poset from its endomorphism poset

In Tri's answer to the list of open problems, the endomorphisms carry the
pointwise partial order. The question allows disconnected posets.

Source: https://mathoverflow.net/questions/322598/open-questions-about-posets
Standalone question: https://mathoverflow.net/q/479345
Credit: @brennanmceachran
-/

namespace OMA.S_mo_322598

/-- Does the order type of the monotone self-maps determine a finite nonempty poset? -/
theorem main : ∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] [Nonempty P] [Nonempty Q],
    Nonempty ((P →o P) ≃o (Q →o Q)) → Nonempty (P ≃o Q) := by
  sorry

end OMA.S_mo_322598
