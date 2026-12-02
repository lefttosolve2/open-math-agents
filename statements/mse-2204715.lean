import Mathlib

/-!
# C(n, r) = C(n, n - r)

The question asks for a proof that `C(n, n-r) = C(n, r)`.
Formalized here: for natural numbers `r ≤ n`, `n.choose (n - r) = n.choose r`.

Source: https://math.stackexchange.com/questions/2204715
-/

namespace OMA.S_mse_2204715

theorem main : ∀ n r : ℕ, r ≤ n → Nat.choose n (n - r) = Nat.choose n r := by
  sorry

end OMA.S_mse_2204715
