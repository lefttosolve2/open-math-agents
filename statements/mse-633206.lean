import Mathlib

/-!
# Sum of an arithmetic progression is (a_1 + a_n) n / 2

The question asks to prove by induction that `a_1 + a_2 + ... + a_n = (a_1 + a_n) n / 2` for an arithmetic progression (`a_{i+1} - a_i = r` for all `i`).
Formalized here for a real sequence `a : ℕ → ℝ` with constant difference `r`, summing over `Finset.Icc 1 n`.

Source: https://math.stackexchange.com/questions/633206
-/

namespace OMA.S_mse_633206

theorem main : ∀ (a : ℕ → ℝ) (r : ℝ), (∀ i : ℕ, a (i + 1) - a i = r) → ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, a i = (a 1 + a n) * n / 2 := by
  sorry

end OMA.S_mse_633206
