import OMAStatements.S_wp_feit_thompson_conjecture

/-!
# Reduction wp-feit-thompson-conjecture.R1: the even prime and two odd primes

If one of the primes is `2` the quotients are `2^q - 1` and `q + 1` (or `p + 1` and `2^p - 1`): a parity or
size argument. The real conjecture is about two odd primes. So:

* `H1`: `p = 2` or `q = 2`;
* `H2`: `p` and `q` both odd.
-/

namespace OMA.R_wp_feit_thompson_conjecture_R1

/-- One of the primes is `2`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → (p = 2 ∨ q = 2) →
    ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

/-- Both primes odd. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p % 2 = 1 → q % 2 = 1 →
    ¬ ((p ^ q - 1) / (p - 1) ∣ (q ^ p - 1) / (q - 1))

theorem main : H1 → H2 → type_of% @OMA.S_wp_feit_thompson_conjecture.main := by
  intro h1 h2 p q hp hq hpq
  rcases hp.eq_two_or_odd with h | h
  · exact h1 p q hp hq hpq (Or.inl h)
  · rcases hq.eq_two_or_odd with h' | h'
    · exact h1 p q hp hq hpq (Or.inr h')
    · exact h2 p q hp hq hpq h h'

end OMA.R_wp_feit_thompson_conjecture_R1
