import Mathlib

/-!
# 1 + 1/√2 + ... + 1/√n is unbounded

The question asks for a proof that the sequence `1 + 1/√2 + ... + 1/√n` is unbounded.
Formalized here: for every real `M` there is `n` with `M < ∑_{k=1}^{n} 1/√k`.

Source: https://math.stackexchange.com/questions/1631621
-/

namespace OMA.S_mse_1631621

theorem main : ∀ M : ℝ, ∃ n : ℕ, M < ∑ k ∈ Finset.range n, (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) := by
  sorry

end OMA.S_mse_1631621
