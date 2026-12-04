import OMAStatements.S_oeis_a088258

-- Credit: @eltociear
-- Each H becomes its own step once this file is merged. Proving all of them closes the problem.

/-!
# Reduction oeis-a088258.R1: the factorial-prime pairs split into infinitude and finiteness

The problem asks for two facts about `n! ± 1`:
`Set.Infinite {n | (n!+1).Prime ∨ (n!-1).Prime}` and
`Set.Finite {n | (n!+1).Prime ∧ (n!-1).Prime}`. Together they say that infinitely many `n` give a
factorial prime, but only finitely many give a pair of them.

The two halves are about different phenomena:

* `H1` (infinitude of factorial primes): `n! + 1` or `n! - 1` is prime for infinitely many `n`.
  This is the standard factorial-prime conjecture; Wilson's theorem describes when `n! + 1` is
  composite in terms of `(n+1)` being prime, which is not enough.
* `H2` (finiteness of pairs): only finitely many `n` have both `n!+1` and `n!-1` prime — the entry
  expects just `n = 3` (`5` and `7`), a completely different question about the joint behaviour.

`main` pairs the two, since the target is their conjunction.

-/

namespace OMA.R_oeis_a088258_R1

open OMA.S_oeis_a088258

/-- Infinitely many n give a factorial prime. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | (n.factorial + 1).Prime ∨ (n.factorial - 1).Prime}

/-- Only finitely many n give primes n!+1 and n!-1 at once. -/
def H2 : Prop :=
  Set.Finite {n : ℕ | (n.factorial + 1).Prime ∧ (n.factorial - 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088258.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a088258_R1
