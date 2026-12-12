import OMAReductions.R_oeis_a368546_R1
import Mathlib

/-!
# Step `oeis-a368546.R1.H1.R1`: split the uniqueness claim into its two coordinates

`H1` of that reduction asserts that a bounded Markov triple is determined by its third coordinate:

    ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
      IsMarkov a b c → IsMarkov a' b' c → a = a' ∧ b = b'

The conclusion is a **conjunction at parenthesis depth 0** and splits into its two halves:

* `H1` — `a = a'`: the first coordinate is determined by `c`.
* `H2` — `b = b'`: the second coordinate is determined by `c`.

Neither implies the other, and `main` is `fun a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2 => ⟨hA …, hB …⟩`.

**Rung 4: asymmetric proofs.** Uniqueness of the ordered pair `(a, b)` given `c` is the conjunction of uniqueness of each coordinate, but the two
are established differently: `a` is the smaller of the two (enforced by `a ≤ b`), so its uniqueness typically comes from **minimality**; `b` is
then **forced** by the Markov equation once `a` and `c` are fixed.

**The same rung as rounds 816/817, on a different predicate.** Those used `IsOrderedMarkoff` with `z ≤ 25`; this uses `IsMarkov` with `c ≤ 13`
and additionally constrains the order (`a ≤ b ≤ c` and `a' ≤ b' ≤ c`). So the two families are structurally parallel but not the same statement —
different predicate name, different bound, and four ordering hypotheses that rounds 816/817 did not have.

**Six hypotheses repeated in both branches**: `c ≤ 13`, `a ≤ b`, `b ≤ c`, `a' ≤ b'`, `b' ≤ c`, and the two `IsMarkov` facts. That is the largest
hypothesis set the lane has repeated across a conjunction split, and every one is needed — dropping an ordering hypothesis would allow
non-ordered triples and make the uniqueness claim false rather than merely harder.

**A naming collision worth noting.** This file's hypotheses are called `H1`/`H2`, and its *parent* also has hypotheses `H1`/`H2`. Since this file
declares its own `H1`/`H2` inside a fresh namespace, there is no clash, but the parent carries `open OMA.S_oeis_a368546` before the `namespace`
line and no `hiding` clause — so unlike rounds 780/783 no hiding is required. Verified by reading the parent's header rather than assumed.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** the parent's `open OMA.S_oeis_a368546` appears **before** the `namespace` declaration; repeated below inside the
namespace, where it takes effect (round 621). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — the primes in `a', b'`
preserved (dropping one would collapse the claim to `a = a`), and all six hypotheses in their original order.
-/

-- Reduction oeis-a368546.R1.H1.R1 of step oeis-a368546.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a368546_R1_H1_R1

open OMA.S_oeis_a368546

/-- The first coordinate is determined by the third. -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → a = a'

/-- The second coordinate is determined by the third. -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ, c ≤ 13 → a ≤ b → b ≤ c → a' ≤ b' → b' ≤ c →
    IsMarkov a b c → IsMarkov a' b' c → b = b'

theorem main : H1 → H2 → OMA.R_oeis_a368546_R1.H1 := by
  intro h1 h2 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2
  exact ⟨h1 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2,
         h2 a b c a' b' hc hab hbc ha'b' hb'c hm1 hm2⟩

end OMA.R_oeis_a368546_R1_H1_R1
