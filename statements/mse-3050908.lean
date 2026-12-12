import Mathlib

/-!
# I ∪ J is an ideal iff I ⊆ J or J ⊆ I

The question: for ideals `I` and `J`, `I ∪ J` is an ideal if and only if `I ⊆ J` or `J ⊆ I`. "`I ∪ J` is an ideal" is read as: some ideal has exactly the elements of `I ∪ J`. If neither inclusion holds, take `a ∈ I \ J` and `b ∈ J \ I`; `a + b` lies in `I` or `J`, giving `b ∈ I` or `a ∈ J`.

Source: https://math.stackexchange.com/questions/3050908
-/

namespace OMA.S_mse_3050908

theorem main : ∀ (R : Type*) [Ring R] (I J : Ideal R), (∃ K : Ideal R, (K : Set R) = (I : Set R) ∪ (J : Set R)) ↔ (I ≤ J ∨ J ≤ I) := by
  sorry

end OMA.S_mse_3050908
