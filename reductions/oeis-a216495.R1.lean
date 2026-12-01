import OMAStatements.S_oeis_a216495

-- Reduction oeis-a216495.R1 of A216495 (primes that are not the largest term of a 3-term prime AP).
-- Credit: @crapimge
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A216495 into a finite verification and the tail

A216495 lists the primes `p` for which there is `d > 0` with `p - d` and `p - 2*d` both prime;
the conjecture is that the primes NOT of this form are exactly `2, 3, 5, 13, 37`. The set
equality splits into the two inclusions:

* H1: the five listed primes are exceptions. This is a finite verification: for each of them one
  checks the finitely many `d` with `2*d <= p - 2`.
* H2: every prime `p ∉ {2,3,5,13,37}` is of the form above, i.e. is the largest term of a 3-term
  arithmetic progression of primes. This is the open conjecture (it is a Green--Tao-type
  statement about primes).
-/

namespace OMA.R_oeis_a216495_R1

open OMA.S_oeis_a216495

/-- The five listed primes have no admissible `d` (finite verification). -/
def H1 : Prop := ({2, 3, 5, 13, 37} : Set ℕ) ⊆ {p : ℕ | p.Prime ∧ ¬ IsTerm p}

/-- Every other prime is the largest term of a 3-term prime AP. -/
def H2 : Prop := {p : ℕ | p.Prime ∧ ¬ IsTerm p} ⊆ ({2, 3, 5, 13, 37} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216495.main := by
  intro h1 h2
  exact Set.Subset.antisymm h2 h1

end OMA.R_oeis_a216495_R1
