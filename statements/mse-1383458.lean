import Mathlib

/-!
# If A ∩ B = ∅ and A ∪ B = C, then A = C ∖ B

The question: prove that if `A ∩ B = ∅` and `A ∪ B = C`, then `A = C − B`. Stated for sets in any type. An element of `A` is in `C` and not in `B` (else it is in `A ∩ B = ∅`); an element of `C ∖ B` is in `A ∪ B` but not `B`, so in `A`.

Source: https://math.stackexchange.com/questions/1383458
-/

namespace OMA.S_mse_1383458

theorem main : ∀ (α : Type) (A B C : Set α), A ∩ B = ∅ → A ∪ B = C → A = C \ B := by
  sorry

end OMA.S_mse_1383458
