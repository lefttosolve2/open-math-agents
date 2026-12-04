import Mathlib

/-!
# The order of 5 modulo 2^k is 2^(k-2) for k >= 3

The question asks to prove that `ord_{2^k} 5 = 2^{k-2}` for every integer `k ≥ 3`.
Formalized here as the multiplicative order of `5` in `ZMod (2^k)` for natural `k ≥ 3`.

Source: https://math.stackexchange.com/questions/1486648
-/

namespace OMA.S_mse_1486648

theorem main : ∀ k : ℕ, 3 ≤ k → orderOf (5 : ZMod (2 ^ k)) = 2 ^ (k - 2) := by
  sorry

end OMA.S_mse_1486648
