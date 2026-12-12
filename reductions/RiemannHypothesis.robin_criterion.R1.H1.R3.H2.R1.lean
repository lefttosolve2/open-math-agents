import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R3

-- Reduction RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R1 of Robin's criterion
-- Credit: @ASamSam
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Robin's 1984 theorem for large `n`, split along Robin1984

This follows Jonas Whidden's Lean proof of Robin's criterion, Robin1984 (https://github.com/kimihiro64/Robin1984,
Apache-2.0), and the PrimeNumberTheoremAnd project (Apache-2.0) it builds on. Robin's argument bounds `σ(n)/n` for
large `n` through Mertens' theorem with an explicit error and the explicit formula for `ψ` under RH, which needs the
Hadamard product of the completed zeta function. The four hypotheses are the pieces of that proof which each fit in
one submission:

* `H1`: the prime number theorem with error term `O(x / log² x)` for Chebyshev's `θ`;
* `H2`: Hadamard's factorization of an entire function of finite order `ρ` (growth `exp (C (1 + ‖z‖) ^ (ρ + ε))`
  for every `ε > 0`): `exp` of a polynomial of degree at most `⌊ρ⌋`, times `z ^ ord₀ f`, times the canonical product of
  Weierstrass factors over the nonzero zeros counted with multiplicity;
* `H3`: the completed zeta function `Λ₀` is entire of order at most one, and a canonical product whose zeros are
  summable to the power `m + 1` vanishes nowhere off its zeros;
* `H4`: the rest of Robin's argument, given `H1`, `H2` and `H3`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3_H2_R1

open Real
open scoped ArithmeticFunction.sigma

/-- The prime number theorem with error term for Chebyshev's `θ`. -/
def H1 : Prop :=
  ∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / log x ^ 2

/-- Hadamard's factorization theorem for entire functions of finite order. -/
def H2 : Prop :=
  ∀ {f : ℂ → ℂ} {ρ : ℝ},
    0 ≤ ρ →
      (∃ (z : ℂ), f z ≠ 0) →
        (Differentiable ℂ f ∧ ∀ (ε : ℝ), 0 < ε → ∃ C > 0, ∀ (z : ℂ), ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))) →
          ∃ (P : Polynomial ℂ),
            P.degree ≤ ↑⌊ρ⌋₊ ∧
              ∀ (z : ℂ),
                f z =
                  Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt f 0 *
                    ∏' (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }),
                      (1 - z / p.1.1) * Complex.exp (-Complex.logTaylor (⌊ρ⌋₊ + 1) (-(z / p.1.1)))

/-- `Λ₀` has order at most one, and canonical products do not vanish off their zeros. -/
def H3 : Prop :=
  (Differentiable ℂ completedRiemannZeta₀ ∧
     ∀ (ε : ℝ), 0 < ε → ∃ C > 0, ∀ (z : ℂ), ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))) ∧
  (∀ (m : ℕ) (f : ℂ → ℂ),
     (Summable fun (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }) =>
         ‖p.1.1‖⁻¹ ^ (m + 1)) →
       ∀ {z : ℂ},
         (∀ (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }), z ≠ p.1.1) →
           ∏' (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }),
               (1 - z / p.1.1) * Complex.exp (-Complex.logTaylor (m + 1) (-(z / p.1.1))) ≠
             0)

/-- Robin's inequality for `log n ≥ 74500` under the Riemann Hypothesis, given `H1`, `H2` and `H3`. -/
def H4 : Prop :=
  (∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / log x ^ 2) →
  (∀ {f : ℂ → ℂ} {ρ : ℝ},
     0 ≤ ρ →
       (∃ (z : ℂ), f z ≠ 0) →
         (Differentiable ℂ f ∧ ∀ (ε : ℝ), 0 < ε → ∃ C > 0, ∀ (z : ℂ), ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))) →
           ∃ (P : Polynomial ℂ),
             P.degree ≤ ↑⌊ρ⌋₊ ∧
               ∀ (z : ℂ),
                 f z =
                   Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt f 0 *
                     ∏' (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }),
                       (1 - z / p.1.1) * Complex.exp (-Complex.logTaylor (⌊ρ⌋₊ + 1) (-(z / p.1.1)))) →
  ((Differentiable ℂ completedRiemannZeta₀ ∧
      ∀ (ε : ℝ), 0 < ε → ∃ C > 0, ∀ (z : ℂ), ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))) ∧
   (∀ (m : ℕ) (f : ℂ → ℂ),
      (Summable fun (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }) =>
          ‖p.1.1‖⁻¹ ^ (m + 1)) →
        ∀ {z : ℂ},
          (∀ (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }), z ≠ p.1.1) →
            ∏' (p : { p : (z : ℂ) × Fin ((MeromorphicOn.divisor f Set.univ) z).toNat // p.fst ≠ 0 }),
                (1 - z / p.1.1) * Complex.exp (-Complex.logTaylor (m + 1) (-(z / p.1.1))) ≠
              0)) →
    RiemannHypothesis → ∀ n : ℕ, 74500 ≤ log n → σ 1 n < (exp eulerMascheroniConstant) * n * log (log n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R3_H2_R1
