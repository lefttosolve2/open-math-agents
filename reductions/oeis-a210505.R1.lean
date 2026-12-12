import OMAStatements.S_oeis_a210505

/-!
# Reduction oeis-a210505.R1: the prime `3` and the primes `p ≥ 5`

An odd prime is either `3` or at least `5`. For `p = 3` the progression condition is just that
`2k + 3` and `4k + 3` are both prime (a twin-type Dickson pair); for `p ≥ 5` there are at least four
linear forms, a genuinely longer prime progression. So:

* `H1`: infinitely many `k` with `2k + 3` and `4k + 3` prime;
* `H2`: the statement for every prime `p ≥ 5`.
-/

namespace OMA.R_oeis_a210505_R1

/-- `p = 3`: infinitely many `k` make both `2k + 3` and `4k + 3` prime. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | (2 * k + 3).Prime ∧ (4 * k + 3).Prime}

/-- Primes `p ≥ 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    Set.Infinite {k : ℕ | ∀ i : ℕ, 0 < i → i < p → (2 * i * k + p).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210505.main := by
  intro h1 h2 p hp hodd
  have h2le := hp.two_le
  rcases (by omega : p = 3 ∨ 5 ≤ p ∨ p = 4) with rfl | h5 | rfl
  · refine h1.mono ?_
    rintro k ⟨a, b⟩ i hi hi3
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · simpa using a
    · convert b using 2
  · exact h2 p hp h5
  · exact absurd hodd (by decide)

end OMA.R_oeis_a210505_R1
