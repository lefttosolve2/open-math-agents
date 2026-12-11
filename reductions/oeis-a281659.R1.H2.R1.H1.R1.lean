import OMAReductions.R_oeis_a281659_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a281659…H2.R1.H1.R1`: split off the least admissible `n = 3`

`H1` of that reduction asserts positivity at odd non-squares excluding two values:

    ∀ n : ℕ, Odd n → ¬ IsSquare n → n ≠ 71 → n ≠ 85 → 0 < a n

The admissible set is `{n | Odd n ∧ ¬ IsSquare n ∧ n ≠ 71 ∧ n ≠ 85}`, and its least element is **`3`**:

| candidate | `Odd` | `¬ IsSquare` | not excluded | admissible |
|---|---|---|---|---|
| 1 | ✓ | ✗ (**1 = 1²**) | ✓ | no |
| **3** | ✓ | ✓ | ✓ | **yes** |

So `1` — the natural first candidate — is removed by the square condition, not the parity or the exclusions. The split is `n = 3` versus `n ≠ 3`.

**The parity restriction is the interesting ingredient**, because it is the axis a reflexive reading would seize on. Round 825's rule blocks that: the
conclusion is `0 < a n`, which mentions no parity — so a parity split would be legitimate in principle. But it would be *worse* than the
admissible-set split here:

* a parity split gives two branches over infinite sets, neither finite;
* the admissible-set split at `3` gives a single distinguished value plus the rest.

Round 825's check therefore answers "the conclusion does not mention parity, so parity is available" — which is true, and insufficient. Availability is
not desirability.

**The exclusions `71` and `85` do not affect the minimum** (round 828's check): both are far above `3`, so the boundary is decided by `Odd` and
`¬ IsSquare` together — specifically by `¬ IsSquare` removing `1`.

**`IsSquare` is over `ℕ` and `1` is its least instance**, which is what makes the first admissible value `3` rather than `1`. Writing the branch at
`1` would give an unsatisfiable premise — the round-506 rejection.

**All four hypotheses repeated in both branches.**

Both branches are nonempty (`n = 3` and `n = 5`, both odd non-squares), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a281659_R1_H2_R1` with `open OMA.S_oeis_a281659`, repeated below
(round 621 — `IsSquare` and `a` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the four-hypothesis chain.
-/

-- Reduction oeis-a281659.R1.H2.R1.H1.R1 of step oeis-a281659.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a281659_R1_H2_R1_H1_R1

open OMA.S_oeis_a281659

/-- The least admissible `n = 3` — `1` is removed by `¬ IsSquare`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsSquare n → n ≠ 71 → n ≠ 85 → n = 3 → 0 < a n

/-- The remaining admissible values `n ≠ 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬ IsSquare n → n ≠ 71 → n ≠ 85 → n ≠ 3 → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H2_R1.H1 := by
  intro h1 h2 n hod hnsq h71 h85
  by_cases h : n = 3
  · exact h1 n hod hnsq h71 h85 h
  · exact h2 n hod hnsq h71 h85 h

end OMA.R_oeis_a281659_R1_H2_R1_H1_R1
