import Mathlib

/-!
# G × K ≅ H × K does not imply G ≅ H

The question: find a counterexample to `G × K ≅ H × K ⟹ G ≅ H` for groups. Stated: there are groups `G`, `H`, `K` with `G × K ≃* H × K` and no isomorphism `G ≃* H`. Take `G = ℤ` (written multiplicatively), `H` trivial and `K = ℤ^ℕ`: shifting gives `ℤ × ℤ^ℕ ≅ ℤ^ℕ ≅ 1 × ℤ^ℕ`, while `ℤ` is not trivial.

Source: https://math.stackexchange.com/questions/349826
-/

namespace OMA.S_mse_349826

theorem main : ∃ (G H K : Type) (_ : Group G) (_ : Group H) (_ : Group K), Nonempty ((G × K) ≃* (H × K)) ∧ IsEmpty (G ≃* H) := by
  sorry

end OMA.S_mse_349826
