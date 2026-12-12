import OMAStatements.S_oeis_a308816

/-!
# Reduction oeis-a308816.R1: the even prime `q = 2` and odd primes `q`

For `q = 2` the condition is that `p^2 - 8` is prime; for odd `q` both `p` and `2q^2` have a different
shape modulo `8` (`p^2 - 2q^2 ≡ -1 (mod 8)` for odd `p`), so the two cases are treated separately:

* `H1`: `q = 2`;
* `H2`: every odd prime `q`.
-/

namespace OMA.R_oeis_a308816_R1

/-- `q = 2`: infinitely many primes `p` with `p^2 - 8` prime. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ 2 * 2 ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * 2 ^ 2).Prime}.Infinite

/-- Odd primes `q`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 2 = 1 →
    {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308816.main := by
  intro h1 h2 q hq
  rcases hq.eq_two_or_odd with rfl | ho
  · exact h1
  · exact h2 q hq ho

end OMA.R_oeis_a308816_R1
