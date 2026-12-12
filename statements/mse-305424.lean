import Mathlib

/-!
# A convergent series need not stay convergent after alternating its signs

The question asks to prove or give a counterexample: if `∑ A_n` converges, then `∑ (-1)^n A_n` converges.
Formalized here as the answer "false", with convergence of a series meaning convergence of its partial sums `∑_{n<N}` (the series are not assumed absolutely convergent). The counterexample is `A_n = (-1)^n / (n+1)`.

Source: https://math.stackexchange.com/questions/305424
-/

namespace OMA.S_mse_305424

theorem main : ¬ ∀ A : ℕ → ℝ, (∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, A n) Filter.atTop (nhds L)) → ∃ L : ℝ, Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * A n) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mse_305424
