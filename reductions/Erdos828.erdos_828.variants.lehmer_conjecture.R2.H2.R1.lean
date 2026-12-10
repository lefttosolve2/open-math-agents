import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2
import Mathlib

/-!
# Step `Erdos828…lehmer_conjecture.R2.H2.R1`: split on the prime-factor count

`H2` of that reduction is the "many prime factors" half of Lehmer's conjecture:

    ∀ n : ℕ, 1 < n → 8 ≤ n.primeFactors.card → Nat.totient n ∣ n - 1 → n.Prime

The split is by `n.primeFactors.card = 8` versus `8 < n.primeFactors.card`:

* `H1` — `card = 8`: the **minimal** admissible factor count. The least such `n` is the product of the first eight primes,
  `2·3·5·7·11·13·17·19 = 9699690`, so this branch begins at a concrete large value and its arithmetic is that of an eight-prime
  product.
* `H2` — `8 < card`: at least nine distinct prime factors, where `n` is necessarily larger (`≥ 223092870`) and the number-theoretic
  behaviour of `φ(n)` relative to `n - 1` has more factors to involve.

**Why the count axis rather than a boundary on `n`.** A split at the least admissible `n = 9699690` was considered and **rejected**:
the branch would assert `Prime 9699690`, which is *false* (the number is even and greater than `2`), so that branch would not be a
provable obligation. The factor-count split avoids this because neither branch fixes `n`, leaving the conclusion `Prime n` contingent
on the remaining hypotheses in both — the round-721 lesson (splitting at a value that determines the conclusion's truth value creates a
bogus branch) applied in a new form.

**Round 696/721 check:** the conclusion predicate is `Prime n`. Neither branch's hypotheses contain it (they are `1 < n`, the
factor-count condition, the divisibility, and the split condition). Note `8 ≤ n.primeFactors.card` is *evidence against* `Prime n`
(a prime has exactly one prime factor), so the branch is far from tautological — it is the strong direction of Lehmer's conjecture.
No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty (`card = 8` at `n = 9699690`; `card = 9` at `n = 223092870`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2`; no `open`
needed (`Nat.totient`, `Nat.primeFactors`, `Nat.Prime` at accessible names). **Addressability needed no test**: round 749 established
that this parent is addressable by testing its sibling `H1`, and round 748's per-parent rule says that classifies `H2` as well. The
build is the confirmation.

Decidable axis, no witness chosen by `main`; no constant between split and conclusion (round 727); no `let`; verbatim copy of
`1 < n → 8 ≤ n.primeFactors.card → Nat.totient n ∣ n - 1 → n.Prime` with full lines read (round 731).

**Content check (round 681):** distinct from round 749's `H1` of the same parent — that one had `¬ n.Prime` and an *upper* bound
`card ≤ 7` with conclusion `¬ (φ n ∣ n−1)`; this has no compositeness hypothesis, a *lower* bound `8 ≤ card`, and conclusion
`Prime n`. Different hypotheses, different conclusion, complementary ranges of the factor count.

**Weight-class check (round 740):** conclusion is `Prime n`, an atomic predicate, no existential. Satisfied.
-/

-- Reduction Erdos828.erdos_828.variants.lehmer_conjecture.R2.H2.R1 of step
-- Erdos828.erdos_828.variants.lehmer_conjecture_R2.H2
-- Credit: @thread3d

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H2_R1

/-- The minimal factor count `card = 8`, realised first by `9699690`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 8 ≤ n.primeFactors.card → n.primeFactors.card = 8 →
    Nat.totient n ∣ n - 1 → n.Prime

/-- The larger factor counts `8 < card`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 8 ≤ n.primeFactors.card → n.primeFactors.card ≠ 8 →
    Nat.totient n ∣ n - 1 → n.Prime

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2.H2 := by
  intro h1 h2 n hn1 hcard hdvd
  by_cases h : n.primeFactors.card = 8
  · exact h1 n hn1 hcard h hdvd
  · exact h2 n hn1 hcard h hdvd

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2_H2_R1
