import Mathlib

/-!
# Character and exponential sums over primes under GRH

Source: https://mathoverflow.net/questions/504287
Credit: @bufoproover

For a nonprincipal complex Dirichlet character χ modulo a positive integer q,
let ψχ(β) = ∑_{1 ≤ n < x} Λ(n)χ(n)e(nβ), where x ≥ 2 is real, n runs over
positive integers strictly below x, Λ is the von Mangoldt function, and
e(t) = exp(2πit). The character is evaluated on the residue class of n modulo q.

The post cites Theorem 18.13 of Montgomery and Vaughan for the centered estimate
∫_{−δ}^{δ} |ψχ(β)|² dβ ≪ δx with logarithmic factors suppressed. It asks
whether the same estimate holds with the interval replaced by
(x₀ − δ, x₀ + δ), for an arbitrary real center x₀ and positive real radius δ.
The integral is with respect to Lebesgue measure, so the endpoints do not
affect its value.

The proposed shifted estimate means that some constant C > 0 and fixed
nonnegative integer exponent A give the upper bound C δ x (log(qx))^A
uniformly in q, χ, x, x₀, and δ. The statement is the negative answer under
Dirichlet GRH: if every zero of a Dirichlet L-function in the open critical
strip has real part 1/2, then no such C and A exist.
-/

namespace OMA.S_mo_504287

open scoped BigOperators
open MeasureTheory

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      s.re = (1 / 2 : ℝ)

noncomputable def psi {q : ℕ} (χ : DirichletCharacter ℂ q) (x β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 (Nat.ceil x),
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
      (Real.fourierChar ((n : ℝ) * β) : ℂ)

theorem main :
    DirichletGRH →
      ¬ (∃ (C : ℝ) (A : ℕ), 0 < C ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
          χ ≠ 1 → ∀ (x x₀ δ : ℝ), 2 ≤ x → 0 < δ →
            (∫ β in (x₀ - δ)..(x₀ + δ), ‖psi χ x β‖ ^ 2) ≤
              C * δ * x * (Real.log ((q : ℝ) * x)) ^ A) := by
  sorry

end OMA.S_mo_504287
