import Mathlib

/-!
# Dedekind-psi divisibility sequence

Source: https://oeis.org/A342916
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

OEIS A001615 is the Dedekind psi function
`psi(n) = n * product over p | n of (1 + 1/p)`, with `psi(1) = 1`.
OEIS A342916 is

  `a(n) = (n + 1) / gcd(n + 1, psi(n))`.

The conjecture recorded for A342916 is that `a(n) = 1` exactly when `n` is
prime.  Below, Dedekind psi is expressed from the prime factorization by

  `psi(n) = product over p | n of p^(v_p(n) - 1) * (p + 1)`,

which is the same integer formula and avoids rational-valued intermediate
products.
-/

namespace OMA.S_oeis_a342916

/-- Dedekind psi, computed from the prime factorization. -/
def dedekindPsi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

/-- The sequence A342916. -/
def a (n : ℕ) : ℕ :=
  (n + 1) / Nat.gcd (n + 1) (dedekindPsi n)

/-- A342916: `a(n) = 1` exactly for prime `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a342916
