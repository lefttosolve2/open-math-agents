import Mathlib

/-!
# The smallest prime factor of 200!/180! is 2 and the largest is 199

The question: find the smallest and largest prime factors of `200!/180!`. They are `2` and `199`. The quotient is `181·182⋯200`, which is even; every prime factor divides `200!`, so is at most `200`, hence at most `199`; and `199` divides `200!` but not `180!`.

Source: https://math.stackexchange.com/questions/804499
-/

namespace OMA.S_mse_804499

theorem main : Nat.minFac (Nat.factorial 200 / Nat.factorial 180) = 2 ∧ Nat.Prime 199 ∧ 199 ∣ Nat.factorial 200 / Nat.factorial 180 ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.factorial 200 / Nat.factorial 180 → p ≤ 199 := by
  sorry

end OMA.S_mse_804499
