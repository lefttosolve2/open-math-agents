import Mathlib

/-!
# Σ (2n)!!/(2n + 1)!! diverges

The question: study the convergence of `Σ_{n=1}^∞ (2n)!!/(2n + 1)!!`. It diverges. Here `(2n)!!/(2n + 1)!! = ∏_{k=1}^{n} 2k/(2k + 1)`, and the statement indexes from `0` with `n ↦ n + 1`. By induction the `n`-th term is at least `1/(n + 1)`, and the harmonic series diverges.

Source: https://math.stackexchange.com/questions/271104
-/

namespace OMA.S_mse_271104

theorem main : ¬ Summable (fun n : ℕ => ∏ k ∈ Finset.Icc 1 (n + 1), (2 * (k : ℝ)) / (2 * k + 1)) := by
  sorry

end OMA.S_mse_271104
