import Mathlib
/-
# A240301: arithmetic progressions in `{1}` together with the primes

Source: https://oeis.org/A240301

The entry `a(n)` counts the sets `{p_1, p_2, p_3}` with
`p_1 < p_2 < p_3`, `2 * p_2 = p_1 + p_3`, each `p_i` equal to `1` or
prime, and `p_3` the `n`-th prime.  It is conjectured that every
positive integer occurs a positive finite number of times among the
values `a(n)`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

An independent sieve reproduced all `10000` published values exactly.
We state the occurrence conjecture; the body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a240301

/-- The `n`-th prime, starting with `primeIndex 1 = 2`. -/
noncomputable def primeIndex (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `a(n)`: the number of three-term arithmetic progressions in
`{1} ∪ primes` whose last term is the `n`-th prime. -/
noncomputable def arithTripleCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (primeIndex n - 1)).filter
    (fun p2 => Nat.Prime p2 ∧ 0 < 2 * p2 - primeIndex n ∧
      (2 * p2 - primeIndex n = 1 ∨
        Nat.Prime (2 * p2 - primeIndex n)))).card

theorem main :
    ∀ v : ℕ, 0 < v →
      (∃ n : ℕ, arithTripleCount n = v) ∧
        Set.Finite {n : ℕ | arithTripleCount n = v} := by
  sorry

end OMA.S_oeis_a240301
