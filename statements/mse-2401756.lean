import Mathlib

/-!
# If ord_(2m+1)(2) > m then 2 generates the units modulo 2m+1

The question: let `m` be a positive integer. Prove that if `ord_{2m+1}(2) > m`, then `2` is a generator of the invertible elements modulo `2m+1`, that is, `ord_{2m+1}(2) = φ(2m+1)`. The order of `2` divides `φ(2m+1) ≤ 2m`, and a proper divisor would be at most `m`.

Source: https://math.stackexchange.com/questions/2401756
-/

namespace OMA.S_mse_2401756

theorem main : ∀ m : ℕ, 0 < m → m < orderOf (2 : ZMod (2 * m + 1)) → orderOf (2 : ZMod (2 * m + 1)) = Nat.totient (2 * m + 1) := by
  sorry

end OMA.S_mse_2401756
