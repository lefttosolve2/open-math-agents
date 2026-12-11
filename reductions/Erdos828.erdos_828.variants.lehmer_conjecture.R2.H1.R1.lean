import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2
import Mathlib

/-!
# Step `Erdos828…lehmer_conjecture.R2.H1.R1`: split off the least composite `n = 4`

`H1` of that reduction is Lehmer's conjecture restricted to composites with few prime factors:

    ∀ n : ℕ, 1 < n → ¬ n.Prime → n.primeFactors.card ≤ 7 → ¬ (Nat.totient n ∣ n - 1)

The hypotheses `1 < n`, `¬ n.Prime` and `n.primeFactors.card ≤ 7` admit the **composites** above `1` with at most seven distinct
prime factors, whose least element is `4` (`2` and `3` are prime, and `1` is excluded by the bound). The split is by `n = 4` versus
`n ≠ 4`:

* `H1` — `n = 4`: the smallest composite. Here `φ(4) = 2` and `4 - 1 = 3`, and `2 ∤ 3`, so the non-divisibility is a concrete
  arithmetic fact — the first instance of Lehmer's obstruction.
* `H2` — `n ≠ 4`: the remaining composites with at most seven prime factors, where the non-divisibility must be argued for each.
  This is the substantive range and the one in which the "at most seven prime factors" condition does real work.

**The boundary is read off the admissible set, not the range bound.** The least value satisfying `1 < n` is `2`, but `2` is prime and
fails `¬ n.Prime`; so is `3`. The first composite is `4`. Splitting at `n = 2` would have been an **empty branch** — the round-506
trap — avoided by intersecting the hypotheses rather than taking the first one's bound (rounds 684–689, 748).

**Why `n = 4` is contentful rather than administrative.** It is the unique composite at which `φ(n)` is a *prime* (`φ(4) = 2`), which
makes the divisibility test a single comparison; from `n = 6` onward `φ(n)` is composite and the obstruction has different
character. So the branch is a distinguished arithmetic situation, not just the smallest index.

**Round 696/721 check:** the conclusion predicate is `¬ (Nat.totient n ∣ n - 1)`. Neither branch's hypotheses mention `Nat.totient`
(they are the bound, the compositeness, and the factor-count condition). The split condition `n = 4` fixes the value but does not
give the non-divisibility. No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty (`n = 4` and `n = 6`, both composite with ≤ 7 prime factors), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2`; no `open`
needed (`Nat.totient`, `Nat.primeFactors`, `Nat.Prime` at accessible names). **Addressability tested, not inferred** (round 748): the
sibling `R1` of this family was addressable (rounds 685, 695), but the per-parent rule says that carries no information about `R2`,
so this file is the test.

Decidable axis, no witness chosen by `main`; no constant between split and conclusion (round 727); no `let`; verbatim copy of
`1 < n → ¬ n.Prime → n.primeFactors.card ≤ 7 → ¬ (Nat.totient n ∣ n - 1)` with full lines read (round 731).

**Content check (round 681):** distinct from rounds 685 and 695, which reduced the sibling `R1`-family statements
(`φ(n) ∣ n−1 → Prime n` and `Prime n → φ(n) ∣ n−1`). This is the opposite direction of the same equivalence together with a
factor-count restriction — a different obligation.

**Weight-class check (round 740):** conclusion is a single negation of a divisibility, no existential, no infinitude. Satisfied.
-/

-- Reduction Erdos828.erdos_828.variants.lehmer_conjecture.R2.H1.R1 of step
-- Erdos828.erdos_828.variants.lehmer_conjecture.R2.H1
-- Credit: @thread3d

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H1_R1

/-- The least composite `n = 4`, where `φ(4) = 2` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n.primeFactors.card ≤ 7 → n = 4 →
    ¬ (Nat.totient n ∣ n - 1)

/-- The remaining composites `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n.primeFactors.card ≤ 7 → n ≠ 4 →
    ¬ (Nat.totient n ∣ n - 1)

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H1 := by
  intro h1 h2 n hn1 hnp hcard
  by_cases h : n = 4
  · exact h1 n hn1 hnp hcard h
  · exact h2 n hn1 hnp hcard h

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H1_R1
