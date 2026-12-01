import Mathlib

/-!
# A156874: counting Sophie Germain primes, Hardy–Littlewood

Source: https://oeis.org/A156874
Credit: @Maticfu

`a(n)` is the number of primes `p ≤ n` with `2p + 1` also prime (Sophie Germain primes). The entry
records the Hardy–Littlewood conjecture `a(n) ~ 2 C₂ n / (log n)²`, where
`C₂ = 0.6601618158...` is the twin prime constant (A005597), `C₂ = ∏_{p odd prime} (1 - 1/(p-1)²)`;
the same asymptotic is conjectured for the twin prime counting function. The conjecture implies that
there are infinitely many Sophie Germain primes.

`main` is the conjecture in ratio form: `a(n) (log n)² / n → 2 C₂`.
-/

namespace OMA.S_oeis_a156874

open Filter Topology

/-- `a n`: the number of Sophie Germain primes `p ≤ n` (OEIS A156874). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime ∧ (2 * p + 1).Prime).card

/-- The twin prime constant `C₂ = ∏_{p odd prime} (1 - 1/(p - 1)²) = 0.6601618158...` (A005597). -/
noncomputable def twinPrimeConstant : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) = 2 then 1 else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2

/-- The Hardy–Littlewood conjecture for Sophie Germain primes: `a(n) ~ 2 C₂ n / (log n)²`. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) * (Real.log n) ^ 2 / n) atTop
    (𝓝 (2 * twinPrimeConstant)) := by
  sorry

end OMA.S_oeis_a156874
