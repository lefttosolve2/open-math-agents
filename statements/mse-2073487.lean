import Mathlib

/-!
# Does C(n1, r) = C(n2, r) imply n1 = n2?

The question asks whether `C(n₁, r) = C(n₂, r)` implies `n₁ = n₂`.
Formalized here: it is not true that for all naturals `n₁ n₂ r`, `n₁.choose r = n₂.choose r` implies `n₁ = n₂`.

Source: https://math.stackexchange.com/questions/2073487
-/

namespace OMA.S_mse_2073487

theorem main : ¬ (∀ n₁ n₂ r : ℕ, n₁.choose r = n₂.choose r → n₁ = n₂) := by
  sorry

end OMA.S_mse_2073487
