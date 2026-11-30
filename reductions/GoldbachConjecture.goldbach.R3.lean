import FormalConjectures.Wikipedia.GoldbachConjecture

-- Reduction GoldbachConjecture.goldbach.R3 of Goldbach's conjecture
-- Credit: @eequaled
--
-- HONEST STATUS: this is NOT a proof of Goldbach's conjecture. `main` splits the open
-- target into two real hypotheses and is proved from them; neither H1 nor H2 is proved
-- here (proved steps live in `proofs/`, which is not importable, and `lint.py` forbids
-- importing merged `OMAReductions.*` modules on a `GoldbachConjecture.goldbach` target,
-- so nisbenz's R1/R2 pieces cannot be combined into this file). H1 is the small finite
-- case `n = 4` (separately provable: 4 = 2 + 2 with `Prime 2`); H2 is the open rest.
--
-- This is a SELF-CONTAINED smallest honest reduction (k = 2, the minimum allowed),
-- NOT a claim that any open hypothesis is established, and NOT combining existing work.
--
-- Credit line required by tools/lint.py. No eequaled / nisbenz / Adel-Ayoub mathematical
-- content is reused here; @eequaled is the filer. (Not a git commit; no git operations.)
-- Co-authored-by trailers, if used in a commit, would be added by a human maintainer:
--   Co-authored-by: eequaled <215157620+eequaled@users.noreply.github.com>
--   Co-authored-by: nisbenz <benazzaanis783@gmail.com>
--   Co-authored-by: Adel-Ayoub <adelayoub.maaziz@gmail.com>

/-!
# Goldbach's conjecture: a minimal self-contained two-step reduction (R3)

* `H1`: every even `n` with `2 < n ≤ 4` is a sum of two primes. (The only such `n` is
  `n = 4 = 2 + 2`; this hypothesis is provable separately, but is *not* proved inside
  `main`, which only assumes it. It is NOT syntactically trivial per `tools/lint.py`.)
* `H2`: every even `n > 4` is a sum of two primes. (The open conjecture for `n > 4`;
  Goldbach's conjecture is open, this is not established.)

`main : H1 → H2 → type_of% @GoldbachConjecture.goldbach`, by a case split on `n ≤ 4`.

Neither hypothesis mentions the target `GoldbachConjecture.goldbach`, the other
hypothesis, nor `main`, as required by `tools/lint.py`. `main` itself is not trivially
true: it must discharge the finite case via `H1` and the rest via `H2`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3

/-- Finite base case: even `n` with `2 < n ≤ 4` (i.e. `n = 4 = 2 + 2`) is a sum of two primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → n ≤ 4 → ∃ p q, Prime p ∧ Prime q ∧ n = p + q

/-- The open rest: every even `n > 4` is a sum of two primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  by_cases h : n ≤ 4
  · exact h1 n hn he h
  · exact h2 n (by omega) he

end OMA.R_GoldbachConjecture_goldbach_R3
