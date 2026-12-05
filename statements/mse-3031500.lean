import Mathlib

/-!
# Sum over k of sum over r of C(k,r) C(n,k) is 3^n

The question asks to prove `∑_{k=0}^n ∑_{r=0}^k C(k,r) C(n,k) = 3^n`.
Formalized here for every natural `n`.

Source: https://math.stackexchange.com/questions/3031500
-/

namespace OMA.S_mse_3031500

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1), k.choose r * n.choose k = 3 ^ n := by
  sorry

end OMA.S_mse_3031500
