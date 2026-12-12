import OMAStatements.S_oeis_a309392

/-!
# Reduction oeis-a309392.R1: the sign of the difference `e`

For `e = 0` the set is the set of all primes, which is infinite (proved here). The remaining rows are
positive differences `p + e = q` with `e > 0` (Polignac pairs `p < q`) and negative differences `e < 0`
(pairs with `q < p`, which needs `p > -e`). So:

* `H1`: `e > 0`;
* `H2`: `e < 0`.
-/

namespace OMA.R_oeis_a309392_R1

/-- Positive even differences. -/
def H1 : Prop :=
  ∀ e : ℤ, Even e → 0 < e → {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (p : ℤ) + e = q}.Infinite

/-- Negative even differences. -/
def H2 : Prop :=
  ∀ e : ℤ, Even e → e < 0 → {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (p : ℤ) + e = q}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309392.main := by
  intro h1 h2 e he
  rcases lt_trichotomy e 0 with h | rfl | h
  · exact h2 e he h
  · refine Nat.infinite_setOf_prime.mono ?_
    intro p hp
    exact ⟨hp, p, hp, by simp⟩
  · exact h1 e he h

end OMA.R_oeis_a309392_R1
