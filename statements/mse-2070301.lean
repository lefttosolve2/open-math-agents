import Mathlib

/-!
# n(n+1)...(n+r-1) is divisible by r!

The question asks for a proof that `n(n+1)(n+2)...(n+r-1)` is divisible by `r!`.
Formalized here: for naturals `n r`, `r!` divides the product of `n + i` for `i = 0..r-1`.

Source: https://math.stackexchange.com/questions/2070301
-/

namespace OMA.S_mse_2070301

theorem main : ∀ n r : ℕ, Nat.factorial r ∣ ∏ i ∈ Finset.range r, (n + i) := by
  sorry

end OMA.S_mse_2070301
