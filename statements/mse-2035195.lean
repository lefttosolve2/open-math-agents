import Mathlib

/-!
# Numbers 10101…01 with at least three ones are composite

The question asks to prove that every number of the form `1010…101` is composite except `101`.
Formalized here with `k` ones, the number being `∑_{i<k} 100^i`: for `k ≥ 3` it is greater than `1` and not prime (`k = 1` gives `1`, `k = 2` gives `101`).

Source: https://math.stackexchange.com/questions/2035195
-/

namespace OMA.S_mse_2035195

theorem main : ∀ k : ℕ, 3 ≤ k → 1 < ∑ i ∈ Finset.range k, (100 : ℕ) ^ i ∧ ¬ Nat.Prime (∑ i ∈ Finset.range k, (100 : ℕ) ^ i) := by
  sorry

end OMA.S_mse_2035195
