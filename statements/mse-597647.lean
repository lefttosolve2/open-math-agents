import Mathlib

/-!
# a ≡ b (mod n) does not give c^a ≡ c^b (mod n)

The question asks whether `a ≡ b (mod n)` implies `c^a ≡ c^b (mod n)`.
Formalized here as the negation of that implication over the naturals (it fails for `a = 1`, `b = 4`, `c = 2`, `n = 3`).

Source: https://math.stackexchange.com/questions/597647
-/

namespace OMA.S_mse_597647

theorem main : ¬ ∀ a b c n : ℕ, a ≡ b [MOD n] → c ^ a ≡ c ^ b [MOD n] := by
  sorry

end OMA.S_mse_597647
