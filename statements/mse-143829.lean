import Mathlib

/-!
# p, p + 2, p + 6, p + 8 all prime ⟹ p ≡ 11 (mod 30), except p = 5

The question: find the largest value of `d`, and the corresponding `k`, for which the theorem "if all of `p, p + 2, p + 6, p + 8` are prime, then `p ≡ k (mod d)`" holds except in one case; find that case and prove the theorem in all other cases. Answer: `d = 30`, `k = 11`, the exception is `p = 5`. Formalized as: (1) every such `p ≠ 5` has `p mod 30 = 11`; (2) any `d` for which such a theorem holds (with exception `p = 5`) divides `30`, so `30` is the largest.

Source: https://math.stackexchange.com/questions/143829
-/

namespace OMA.S_mse_143829

theorem main : (∀ p : ℕ, p.Prime → (p + 2).Prime → (p + 6).Prime → (p + 8).Prime → p ≠ 5 → p % 30 = 11) ∧ ∀ d k : ℕ, (∀ p : ℕ, p.Prime → (p + 2).Prime → (p + 6).Prime → (p + 8).Prime → p ≠ 5 → p % d = k % d) → d ∣ 30 := by
  sorry

end OMA.S_mse_143829
