import Mathlib

/-!
# OEIS A321005: pairs of small primes whose product is one modulo the n-th prime

Source: https://oeis.org/A321005
Credit: @synrize

The entry defines, for `p = prime(n)`, `a(n)` as the number of pairs of primes `(i, j)` with
`i < j < p` such that `i * j == 1 (mod p)`. Its first terms are

  0, 0, 1, 1, 0, 1, 1, 2, 1, 0, 1, 2, 2, 2, 2, 2, 2, 3, 4, ...

The conjecture, recorded in the Formula section by N. J. A. Sloane (Nov 06 2018), is

  a(n) ~ (n-4)/(2*log(n)) ~ Pi(n)/2,

where `~` is asymptotic equivalence and `log` is the natural logarithm; the chain of equivalences
means that both `a(n) / ((n-4)/(2 log n))` and `a(n) / (Pi(n)/2)` tend to `1` as `n` tends to
infinity, with `n` the index and `Pi` the prime counting function. The Comments section records
the heuristic form `a(n) ~ Li(p)^2/(2p)` of the same asymptotic behaviour (the entry notes that
the argument leading to the Formula conjecture is essentially the same but simpler to calculate),
together with residual bounds around that main term; the statement below is the Formula section's
form.

Formalization. `p n` is the `n`-th prime, indexed from one as in the entry, so `p n = Nat.nth
Nat.Prime (n - 1)`. `a n` counts, over the primes `i` below `p n`, the primes `j` below `p n` with
`i < j` and `(i * j) % p n = 1`. This reproduces the listed terms: `a(1) = a(2) = 0`,
`a(3) = 1` (the pair `(2,3)` for `p = 5`), `a(4) = 1` (the pair `(3,5)` for `p = 7`, since
`3 * 5 = 15 = 1 mod 7`), `a(5) = 0`, `a(6) = 1` (the pair `(2,7)` for `p = 13`) and `a(7) = 1`
(the pair `(5,7)` for `p = 17`, since `5 * 7 = 35 = 1 mod 17`).
-/

namespace OMA.S_oeis_a321005

open Filter

/-- The `n`-th prime, indexed from one: `p 1 = 2`, `p 2 = 3`, `p 3 = 5`, ... -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A321005: the number of pairs of primes `i < j < p n` with `i * j = 1` modulo `p n`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact
    let q := p n
    ((Finset.range q).filter Nat.Prime).sum fun i =>
      ((Finset.range q).filter fun j => Nat.Prime j ∧ i < j ∧ (i * j) % q = 1).card

/-- Conjecture of the OEIS entry A321005 (N. J. A. Sloane, Nov 06 2018): the counting function is
asymptotic to `(n-4)/(2 log n)` and to `Pi(n)/2`. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / (((n : ℝ) - 4) / (2 * Real.log (n : ℝ))))
        atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / ((Nat.primeCounting n : ℝ) / 2)) atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a321005
