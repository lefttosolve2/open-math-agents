import OMAStatements.S_oeis_a039654

-- Reduction oeis-a039654.R1 of A039654: a(n) = prime reached by iterating f(x) = sigma(x)-1 starting at n, or -1 if no prime is ever reached.
-- Credit: @perturbedmuffin; this is a port of the merged reduction Erdos409.erdos_409.variants.sigma_prime_termination.R1 by @sanjog-p (the same conjecture).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A kernel-checked initial range, and the open rest

The conjecture asks whether iterating `f(m) = σ(m) - 1` from any `n ≥ 2` always reaches a prime.
For composite `m > 1` the map strictly increases `m`, so the question is whether an orbit can
avoid the primes forever; no argument is known.

This is the same conjecture as `Erdos409.erdos_409.variants.sigma_prime_termination`. The split
below is the one of its merged reduction R1 (by @sanjog-p), and the hypotheses are stated with
the same map `fun m => σ(m) - 1` (which is `OMA.S_oeis_a039654.f`), so the proofs and reductions
already merged for those steps carry over unchanged.

* `H1`: the statement for `1 < n ≤ 300`. A finite check: every orbit reaches a prime within 6
  steps and stays below 2100; divisor sums and primality are computed in the Lean kernel.
* `H2`: the statement for every `n > 300`. This is the open question.
-/

namespace OMA.R_oeis_a039654_R1

/-- The verified range. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

/-- The open part. -/
def H2 : Prop := ∀ n : ℕ, 300 < n →
  ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a039654.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a039654_R1
