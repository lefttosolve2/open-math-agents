import OMAReductions.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step `arxiv-2402.01471…H2.R1.H1.R1`: split off the least admissible cardinality `B.card = 7`

`H1` of that reduction is a restricted-sumset lower bound:

    (∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
      (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
      B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} →
      3 * B.card - 5 ≤ (restrictedSumset B).card)

The hypothesis `7 ≤ B.card` is a **lower bound only** — there is no upper bound on the cardinality — so the least admissible value of `B.card` is
**`7`**. The split is by `B.card = 7` versus `B.card ≠ 7`.

* `H1` — `B.card = 7`: the claim at the smallest admissible cardinality.
* `H2` — `B.card ≠ 7`, so `8 ≤ B.card`: the remaining cardinalities, unbounded above.

**A lower bound without an upper is still a legible restrictor.** Round 812 split at `0` on the strength of `n ≤ 40` alone (with no lower bound);
this round splits at `7` on the strength of `7 ≤ B.card` alone (with no upper bound). The mirror cases confirm that the admissible-set rule needs
only *one* legible bound to produce a least element — it does not require the set to be bounded.

**Contrast with round 769's criterion.** That rule says: for an *opaque* statement with an unbounded tail, cut to make one branch **finite**. Here the
restriction is legible (`7 ≤ B.card` names its least element exactly), so the admissible-set rule applies instead and the distinguished value `7` is
the right cut — even though it makes the first branch a single point. The two rules apply to different situations, and the discriminator is
**legibility**, not boundedness.

| situation | rule | cut |
|---|---|---|
| legible lower bound, no upper | admissible-set least element | at the bound |
| opaque predicate, unbounded | make one branch finite | interior |

**The hypothesis order is long and must be preserved** — nine hypotheses, with `7 ≤ B.card` first. Note two are *filter equalities*:
`B.filter (· ≤ 5) = {0,1,3,5}` and `B.filter (· ≤ 8) ≠ {0,1,3,5,6,8}` — one positive, one negative, both against explicit literal sets. The `≠`
in the second is easy to mis-copy as `=`, which would compile and state a different (stronger) claim.

**The conclusion `3 * B.card - 5 ≤ (restrictedSumset B).card` mentions a truncated subtraction** on the left. Under `7 ≤ B.card` it is
non-saturating, but writing a `ℤ` subtraction would change the statement.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, and the split does not settle the bound.

Both branches are nonempty as cardinality ranges (`7` and `8`), so the split is sound.

**Rules checked before writing:** parent declares `namespace OMA.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H2_R1` with `open OMA.S_arxiv_2402_01471`,
repeated below (round 621 — `restrictedSumset` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the nine-hypothesis chain and the conclusion with full lines
read (round 731) — the two literal sets `{0,1,3,5}` and `{0,1,3,5,6,8}` and the `=`/`≠` signs were each checked individually.
-/

-- Reduction arxiv-2402.01471.R3.H4.R1.H1.R1.H2.R1.H1.R1 of step
-- arxiv-2402.01471.R3.H4.R1.H1.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H2_R1_H1_R1

open OMA.S_arxiv_2402_01471

/-- The least admissible cardinality `B.card = 7`. -/
def H1 : Prop :=
  ∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
    (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
    B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → B.card = 7 →
    3 * B.card - 5 ≤ (restrictedSumset B).card

/-- The remaining cardinalities `8 ≤ B.card`. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (m : ℕ), 7 ≤ B.card → 0 ∈ B → m ∈ B → (∀ x ∈ B, x ≤ m) → B.gcd id = 1 →
    (∀ x ∈ B, x ≠ 0 → x ≠ m → x < 2 * (B.filter (· < x)).card) → 2 * B.card ≤ m + 2 →
    B.filter (· ≤ 5) = {0,1,3,5} → B.filter (· ≤ 8) ≠ {0,1,3,5,6,8} → B.card ≠ 7 →
    3 * B.card - 5 ≤ (restrictedSumset B).card

theorem main : H1 → H2 → OMA.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 B m h7 h0 hm hmax hgcd hlt h2c hf5 hf8
  by_cases h : B.card = 7
  · exact h1 B m h7 h0 hm hmax hgcd hlt h2c hf5 hf8 h
  · exact h2 B m h7 h0 hm hmax hgcd hlt h2c hf5 hf8 h

end OMA.R_arxiv_2402_01471_R3_H4_R1_H1_R1_H2_R1_H1_R1
