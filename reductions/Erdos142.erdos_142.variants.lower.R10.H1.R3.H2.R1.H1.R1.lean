import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1
import Mathlib

/-!
# Step `Erdos142…R10.H1.R3.H2.R1.H1.R1`: split the biconditional into its two directions

`H1` of that reduction characterises being free of long arithmetic progressions:

    ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
      (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

The conclusion is a **biconditional** in two parameters, and splits into its two directions:

* `H1` — `S.IsAPOfLengthFree k → (k ≤ 1 ∨ ¬ ∃ a d, 0 < d ∧ ∀ i, i < k → a + i*d ∈ S)`: the **forward** direction. From the freedom predicate,
  derive the disjunction: either `k` is trivial (`≤ 1`) or no positive-difference progression of length `k` lies in `S`.
* `H2` — `(k ≤ 1 ∨ ¬ ∃ a d, …) → S.IsAPOfLengthFree k`: the **backward** direction — from the disjunction back to the predicate.

Neither implies the other; `main` is `fun S k => ⟨h1 S k, h2 S k⟩`.

**Round 778's precondition holds, and the distinction is exact.** That round's obstruction was a `∃` **scoping over** the `↔` — i.e. an
existential *outside* the biconditional, whose witness both branches would have to share. Here the `∃ a d` sits **inside the right
side**, under a negation and a disjunction. Splitting the `↔` leaves that existential entirely within one direction (`H1`'s conclusion,
`H2`'s hypothesis), so each branch handles it independently — the round-776 configuration, not the round-778 one.

Stated as a rule: an existential is harmless when it is part of the *content* of one side, and harmful only when it is *outside* the
biconditional. Both look like "a `∃` near a `↔`" to a syntactic scan; only the scope distinction separates them.

**Splitting the `↔` rather than the `∨`.** The right side is a disjunction, and round 761 established that splitting a disjunction can
produce tautological branches. Keeping it intact inside each branch avoids that — round 777's principle, applied again.

**The `ℕ∞` cast must be reproduced.** The bound is `(i : ℕ∞) < k` — the index `i : ℕ` is **cast** to `ℕ∞` before comparison with
`k : ℕ∞`. Writing `i < k` without the cast does not elaborate, and writing a `ℕ`-comparison would change the statement. Reproduced from
the parent's full line.

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable, no disjunction split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1` with **two `open`
lines** — `open Erdos142 Filter Real` and `open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3 hiding H1 H2 main`; **both repeated
below** (round 621). The `hiding` clause is the round-780 case: this file defines its own `H1`/`H2`/`main`, which would otherwise clash
with the opened namespace's.

**Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction Erdos142.erdos_142.variants.lower.R10.H1.R3.H2.R1.H1.R1 of step
-- Erdos142.erdos_142.variants.lower.R10.H1.R3.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H1_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3 hiding H1 H2 main

/-- The forward direction: the freedom predicate yields the disjunction. -/
def H1 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k →
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S)

/-- The backward direction: the disjunction yields the freedom predicate. -/
def H2 : Prop :=
  ∀ (S : Set ℕ) (k : ℕ∞),
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S) →
    S.IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1.H1 := by
  intro h1 h2 S k
  exact ⟨h1 S k, h2 S k⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_H1_R1
