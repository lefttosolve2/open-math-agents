import Mathlib

/-!
# Sum of 2*2^0 + 3*2^1 + 4*2^2 + ...

The question asks for a summation formula for `2·2⁰ + 3·2¹ + 4·2² + 5·2³ + ⋯` with `n` terms.
Formalized here: for every `n`, `∑_{k<n} (k + 2) * 2^k = n * 2^n`.

Source: https://math.stackexchange.com/questions/1502391
-/

namespace OMA.S_mse_1502391

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.range n, (k + 2) * 2 ^ k = n * 2 ^ n := by
  sorry

end OMA.S_mse_1502391
