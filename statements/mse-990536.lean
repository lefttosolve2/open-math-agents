import Mathlib

/-!
# A null sequence times a bounded sequence is null

The question asks for a proof that if `a_n` is a null sequence and `b_n` is bounded, then `a_n b_n` is a null sequence.
Formalized here: for real sequences, `a_n → 0` and `|b_n| ≤ M` for all `n` give `a_n b_n → 0`.

Source: https://math.stackexchange.com/questions/990536
-/

namespace OMA.S_mse_990536

theorem main : ∀ (a b : ℕ → ℝ), Filter.Tendsto a Filter.atTop (nhds 0) → (∃ M : ℝ, ∀ n, |b n| ≤ M) → Filter.Tendsto (fun n => a n * b n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_990536
