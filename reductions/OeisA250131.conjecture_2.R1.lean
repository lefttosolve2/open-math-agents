import FormalConjectures.OEIS.«250131»

-- Reduction OeisA250131.conjecture_2.R1 of the conjecture that the sieved values of A250131 are
-- exactly the primes, split into the two inclusions of the set equality.
-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-red-3)

/-!
# A250131: the sieved values are the primes, split into soundness and completeness

A250131's auxiliary sequence `b` is `b 1 = 2`, `b 2 = 3` and `b (n + 3) = a (n + 1)`, where `a n`
is the odd part of the base-10 digit sum of `3 ^ n` after removing the maximal power of `3`.
Sifting `b` by divisibility (and discarding the `1`s) gives the set `sievedIndices`, and the
conjecture `conjecture_2` states that the sieve produces *exactly* the primes:
`b '' sievedIndices = {p : ℕ | p.Prime}`.

A set equality is proved from its two inclusions, and for this statement the two inclusions are
two independent number-theoretic claims, of the kind that the OEIS page itself separates:

* `H1` (soundness, the OEIS statement `conjecture_1`): every value `b n` at a sieved index is
  prime. Nothing about surjectivity is used: a sieved index survives precisely because no earlier
  `b k` divides it, which is what has to be turned into primality.
* `H2` (completeness): every prime is some `b n` at a sieved index, i.e. the sieve loses no prime.
  This is a statement about the values of `a` hitting every prime class, and it is strictly
  stronger than soundness -- the OEIS entry notes only that the produced primes follow with some
  perturbation.

`main` is `Set.Subset.antisymm` applied to the two inclusions, so nothing beyond the two halves is
assumed. Each hypothesis is one direction of the target, hence strictly weaker than it, and
neither restates the equality.
-/

namespace OMA.R_OeisA250131_conjecture_2_R1

open OeisA250131

/-- Soundness of the sieve: the values of `b` at the sieved indices are all prime. -/
def H1 : Prop :=
  b '' sievedIndices ⊆ {p : ℕ | p.Prime}

/-- Completeness of the sieve: every prime occurs as a value of `b` at a sieved index. -/
def H2 : Prop :=
  {p : ℕ | p.Prime} ⊆ b '' sievedIndices

theorem main : H1 → H2 → type_of% @OeisA250131.conjecture_2 := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_OeisA250131_conjecture_2_R1
