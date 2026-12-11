import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1
import Mathlib

/-!
# Step `ColossallyAbundantNumber…R1.H3.R1`: split off the base case `m = 1`

`H3` of that reduction excludes a specific pattern of consecutive Alaoglu–Erdős colossally abundant numbers:

    ∀ m p q, p.Prime → q.Prime → p ≠ q →
      ¬ AreConsecutiveAlaogluErdosColossallyAbundant m (p * q * m)

i.e. a number obtained by multiplying `m` by **two distinct primes** is never the immediate successor of `m` in the
Alaoglu–Erdős ordering. The split is by `m = 1` versus `m ≠ 1`:

* `H1` — `m = 1`. Then the claim is about the very first element of the ordering: `p·q` is never the immediate successor
  of `1`. This is the **base case** of the ordering, where there is no preceding chain and the statement is about the
  bottom of the sequence directly.
* `H2` — `m ≠ 1`. The general case, where `m` has predecessors in the ordering and the argument must relate the
  prime-factor structure of `p·q·m` to that of `m` — the substantive range.

Both branches are nonempty (`m = 1` and `m = 2` both bind the universal quantifier), so there is no empty branch. The
conclusion is a single negation applied to a fixed pair, so the glue is a plain `by_cases` on `m = 1`, and the
hypotheses `p.Prime`, `q.Prime`, `p ≠ q` are carried unchanged into both branches.

**Rules checked before writing:** parent declares
`namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1` (round 619); it
has **no `open` line** (round 621 — verified); both branches inhabited (round 506/620); neither branch is an identity
(round 638), since `m = 1` changes the object from a general chain element to the bottom of the ordering.

This family was selected for exposing three splittable hypotheses, per the runway policy — the fourth such run after
rounds 631–633, 634–636 and 637–639.
-/

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H3.R1 of step
-- ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H3
-- Credit: @thread3d

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H3_R1

/-- The base case `m = 1`, at the bottom of the ordering. -/
def H1 : Prop :=
  ∀ m p q : ℕ, p.Prime → q.Prime → p ≠ q → m = 1 →
    ¬ ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant m (p * q * m)

/-- The general case `m ≠ 1`. -/
def H2 : Prop :=
  ∀ m p q : ℕ, p.Prime → q.Prime → p ≠ q → m ≠ 1 →
    ¬ ColossallyAbundantNumber.AreConsecutiveAlaogluErdosColossallyAbundant m (p * q * m)

theorem main : H1 → H2 →
    OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1.H3 := by
  intro h1 h2 m p q hp hq hpq
  by_cases h : m = 1
  · exact h1 m p q hp hq hpq h
  · exact h2 m p q hp hq hpq h

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R1_H3_R1
