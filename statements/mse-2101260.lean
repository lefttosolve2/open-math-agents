import Mathlib

/-!
# If ∑ a_n converges then ∑ a_n / a_(n+1) diverges

The question asks to prove that if `∑ a_n` converges then `∑ a_n / a_{n+1}` diverges.
Formalized for real sequences with `a_n ≠ 0` for all `n` (needed for the quotients to make sense): summability of `a` implies non-summability of `n ↦ a_n / a_{n+1}`.

Source: https://math.stackexchange.com/questions/2101260
-/

namespace OMA.S_mse_2101260

theorem main : ∀ a : ℕ → ℝ, (∀ n, a n ≠ 0) → Summable a → ¬ Summable (fun n => a n / a (n + 1)) := by
  sorry

end OMA.S_mse_2101260
