import Mathlib

/-!
# Repunit identity: (66…6)² + 88…8 = 44…4

The question asks to prove that for a positive integer `n`, `(66…6)² + 88…8 = 44…4` with `n` sixes, `n` eights and `2n` fours.
Formalized here with repunits `∑ 10^i`: `(6 R_n)^2 + 8 R_n = 4 R_{2n}`.

Source: https://math.stackexchange.com/questions/1443509
-/

namespace OMA.S_mse_1443509

theorem main : ∀ n : ℕ, 0 < n → (6 * ∑ i ∈ Finset.range n, (10 : ℕ) ^ i) ^ 2 + 8 * ∑ i ∈ Finset.range n, (10 : ℕ) ^ i = 4 * ∑ i ∈ Finset.range (2 * n), (10 : ℕ) ^ i := by
  sorry

end OMA.S_mse_1443509
