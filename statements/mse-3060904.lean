import Mathlib

/-!
# Geometric sums satisfy S_n (S_3n - S_2n) = (S_2n - S_n)^2

The question asks to prove that every geometric sequence satisfies `S_n (S_{3n} - S_{2n}) = (S_{2n} - S_n)^2`, where `S_k` is the sum of the first `k` terms.
Formalized here for the real geometric sequence `a, a q, a q^2, ...`, with `S_k = ∑_{i<k} a q^i`.

Source: https://math.stackexchange.com/questions/3060904
-/

namespace OMA.S_mse_3060904

theorem main : ∀ (a q : ℝ) (n : ℕ), (∑ i ∈ Finset.range n, a * q ^ i) * (∑ i ∈ Finset.range (3 * n), a * q ^ i - ∑ i ∈ Finset.range (2 * n), a * q ^ i) = (∑ i ∈ Finset.range (2 * n), a * q ^ i - ∑ i ∈ Finset.range n, a * q ^ i) ^ 2 := by
  sorry

end OMA.S_mse_3060904
