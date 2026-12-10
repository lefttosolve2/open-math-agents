import Mathlib

/-!
# Rate of convergence of compound Poisson laws to an infinitely divisible law
Source: https://mathoverflow.net/questions/196438

Let `X = Y_0 + ... + Y_{n-1}` with `Y_i` i.i.d. (this is how infinite divisibility enters: `X` is
the sum of `n` i.i.d. pieces, for every `n`).  The compound Poisson law `rho_n` with rate `n` and jump
law `Law(Y_0)` has characteristic function `exp (n * (phi_n - 1))`, `phi_n = charFun (Law Y_0)`;
it approximates `Law(X)`, whose characteristic function is `phi_n ^ n`.

The statement says: such a probability measure `rho_n` exists, and
* (general) `|charFun rho_n t - charFun (Law X) t| <= (n/2) * |phi_n t - 1|^2`;
* (finite variance) if `Y_0` is square integrable then
  `|charFun rho_n t - charFun (Law X) t| <= (|t| * |E X| + t^2 * E[X^2] / 2)^2 / (2 n)`,
  i.e. the characteristic functions converge at rate `O(1/n)`, locally uniformly in `t`.
This quantifies the rate of convergence in law the asker is interested in (in the
characteristic-function metric, which controls convergence in law by Levy's theorem).
-/

namespace OMA.S_mo_196438

open MeasureTheory ProbabilityTheory Complex

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ), iIndepFun Y P → (∀ i, IdentDistrib (Y i) (Y 0) P P) →
    ∀ n : ℕ, 1 ≤ n →
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      (∀ t : ℝ, charFun ρ t = cexp (n * (charFun (P.map (Y 0)) t - 1))) ∧
      ∀ t : ℝ,
        ‖charFun ρ t - charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t‖
          ≤ (n / 2 : ℝ) * ‖charFun (P.map (Y 0)) t - 1‖ ^ 2 ∧
        (MemLp (Y 0) 2 P →
          ‖charFun ρ t - charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t‖
            ≤ (|t| * |∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P|
                + t ^ 2 * (∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P) / 2) ^ 2 / (2 * n)) := by
  sorry

end OMA.S_mo_196438
