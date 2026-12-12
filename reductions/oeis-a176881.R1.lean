import OMAStatements.S_oeis_a176881

/-!
# Reduction oeis-a176881.R1: split by whether `3 ∣ k`

For primes `q > 3`, `q` and `q + 2k` can both avoid the factor `3` in every residue class when
`3 ∣ k`, but only for one class of `q` modulo `3` when `3 ∤ k` (the other class makes `3 ∣ q + 2k`).
The two cases have different singular-series constants in the Hardy–Littlewood heuristic, so:

* `H1`: `3 ∣ k`;
* `H2`: `3 ∤ k`.
-/

namespace OMA.R_oeis_a176881_R1

/-- `3 ∣ k`: infinitely many primes `q` with `q + 2k` prime. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → 3 ∣ k → {q : ℕ | q.Prime ∧ (q + 2 * k).Prime}.Infinite

/-- `3 ∤ k`: infinitely many primes `q` with `q + 2k` prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ 3 ∣ k → {q : ℕ | q.Prime ∧ (q + 2 * k).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176881.main := by
  intro h1 h2 k hk
  by_cases h3 : 3 ∣ k
  · exact h1 k hk h3
  · exact h2 k hk h3

end OMA.R_oeis_a176881_R1
