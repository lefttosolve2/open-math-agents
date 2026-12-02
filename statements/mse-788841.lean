import Mathlib

/-!
# Arithmetic progression with 3a_8 = 5a_13: S_n is largest at n = 20

The question gives an arithmetic progression with `a_1 > 0` and `3 a_8 = 5 a_13` and asks for the integer `n` at which `S_n = a_1 + ... + a_n` is largest.
Formalized here: with `a_k = a1 + (k-1) d`, `a1 > 0` and `3 (a1 + 7d) = 5 (a1 + 12d)`, for every positive `m`, `S_m ≤ S_20`.

Source: https://math.stackexchange.com/questions/788841
-/

namespace OMA.S_mse_788841

theorem main : ∀ a1 d : ℝ, 0 < a1 → 3 * (a1 + 7 * d) = 5 * (a1 + 12 * d) → ∀ m : ℕ, 0 < m → ∑ k ∈ Finset.range m, (a1 + (k : ℝ) * d) ≤ ∑ k ∈ Finset.range 20, (a1 + (k : ℝ) * d) := by
  sorry

end OMA.S_mse_788841
