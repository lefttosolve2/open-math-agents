import Mathlib

/-!
# If d | n then φ(d) | φ(n)

The question asks for a proof that if `d ∣ n` then `φ(d) ∣ φ(n)`.
Formalized here: `Nat.totient d ∣ Nat.totient n` for natural numbers with `d ∣ n`.

Source: https://math.stackexchange.com/questions/719575
-/

namespace OMA.S_mse_719575

theorem main : ∀ d n : ℕ, d ∣ n → Nat.totient d ∣ Nat.totient n := by
  sorry

end OMA.S_mse_719575
