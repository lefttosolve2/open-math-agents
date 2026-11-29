import Mathlib

/-!
# Hardy-Littlewood asymptotics for Sophie Germain primes and twin primes (OEIS A156874)

Source: https://oeis.org/A156874
Credit: @max-otc

Claim: with C2 the twin prime constant, the number of Sophie Germain primes <= n is ~ 2*C2*n/(log n)^2, and the number of twin primes <= n is ~ the same expression. Both are stated as a conjunction.
Conventions: a(n) = #{p <= n : p prime and 2p+1 prime}, offset 1. Twin primes are counted by the smaller prime p of a pair (p, p+2), with p <= n. C2 is characterised as any real C that is the limit of the partial products over primes 3 <= p <= N of (1 - 1/(p-1)^2); such a limit exists.
-/

namespace OMA.S_oeis_a156874

/-- A156874: number of Sophie Germain primes <= n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ (2 * p + 1).Prime)).card

/-- Number of twin prime pairs (p, p+2) with p <= n. -/
def twinCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ (p + 2).Prime)).card

/-- Partial product over primes 3 <= p <= N of (1 - 1/(p-1)^2). -/
noncomputable def partialProd (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p),
    (1 - 1 / ((p : ℝ) - 1) ^ 2)

theorem main : ∀ C : ℝ,
    Filter.Tendsto partialProd Filter.atTop (nhds C) →
    (Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => 2 * C * (n : ℝ) / (Real.log n) ^ 2)) ∧
    (Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (twinCount n : ℝ))
        (fun n : ℕ => 2 * C * (n : ℝ) / (Real.log n) ^ 2)) := by
  sorry

end OMA.S_oeis_a156874
