import FormalConjectures.ErdosProblems.«1052»

-- Reduction Erdos1052.erdos_1052.R5 of Erdős Problem 1052

/-!
Erdős 1052: closure by powerful part, simple primes, and the powerful part

Write a unitary perfect number `n` as `n = A * s` where the powerful part
`A = ∏ p ^ v_p(n)` runs over the primes `p` with `v_p(n) ≥ 2` (the prime `2` included
exactly when it is repeated) and `s` is the squarefree product of the simple primes,
those with `v_p(n) = 1`.

* `H1` (finite closure step): for every bound `X`, only finitely many unitary perfect
  numbers have powerful part at most `X`. Source: R2 `unique_squarefree_completion`
  (the powerful part determines `n`) and `PrimeCoordinates.count_by_core`
  (at most `6 * sqrt X` such `n`).
* `H2` (uniform bound on simple primes): the number of primes dividing a unitary perfect
  number exactly once is bounded independently of `n`.
* `H3` (uniform bound on the powerful part, given few simple primes): for every `K` there
  is `X` such that a unitary perfect number with at most `K` simple primes has powerful
  part at most `X`.

`H2` and `H3` bound the powerful part uniformly, and `H1` turns that into finiteness.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5

/-- Finite closure: a bound on the powerful part leaves only finitely many unitary perfect
numbers. -/
def H1 : Prop :=
  ∀ X : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    (∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
      p ^ n.factorization p) ≤ X}.Finite

/-- Uniform bound on the number of simple primes (primes dividing `n` exactly once). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => n.factorization p = 1)).card ≤ K

/-- Few simple primes force a bounded powerful part. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ X : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => n.factorization p = 1)).card ≤ K →
    (∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
      p ^ n.factorization p) ≤ X

theorem main : H1 → H2 → H3 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h2
  obtain ⟨X, hX⟩ := h3 K
  exact (h1 X).subset fun n hn => ⟨hn, hX n hn (hK n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R5
