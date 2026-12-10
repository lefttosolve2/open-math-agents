import OMAReductions.R_oeis_a373998_R1
import Mathlib

/-!
# Step `oeis-a373998.R1.H2.R1`: split off the least admissible `i = 2`

`H2` of that reduction asserts an order-reversing property between the two orders:

    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

Both variables carry the **same** bound shape (`1 ≤ ·`) and the **same** filter (`(a ·).Prime`), so both have floor `1` and both need the filter applied. The **filter
checked against the definition**:

    a (n : ℕ) : ℕ :=
      if n = 0 then 0 else if n ≤ 4 then [1, 2, 3, 5].getD (n - 1) 0 else (terms (n - 4)).headD 0

So `a 1 = 1`, `a 2 = 2`, `a 3 = 3`, `a 4 = 5` — and **`1` is not prime while `2` is**. Hence the least admissible value for either variable is **`2`**, and the split is by
`i = 2` versus `i ≠ 2`.

**The filter is decidable by inspection**, unlike rounds 917/919 where it required tracing `next` and `rad`. Here `a` is given by an explicit lookup table for `n ≤ 4`, so
`(a 1).Prime` evaluates immediately.

**Two independent bounds, one usable axis.** Unlike round 917 (`1 ≤ i`, `n < m` — the second relative), here both bounds are absolute: `1 ≤ i` and `1 ≤ j` are
independent. So *either* could be split on, and the choice is a genuine selection rather than a forced one.

| round | bounds | choice forced? |
|---|---|---|
| 917 | `1 ≤ i`, `i < j` | **yes** — only `i` has an absolute floor |
| **920** | **`1 ≤ i`, `1 ≤ j`** | **no** — either could be the axis |

The selection criterion is round 873's **informativeness for the conclusion**: the conclusion is `i < j`, so `i` appears on the left and is the subject; splitting on `i`
isolates the base case of the *smaller* index, which is the direction the inequality runs. Splitting on `j` would isolate a base case for the larger index, which the
hypothesis `a i < a j` does not naturally constrain first.

**Both branches genuine**: `i = 2` satisfies `(a 2).Prime = (2).Prime`, and the remaining range includes `i = 3` (`a 3 = 3`, prime). Neither is vacuous — the check round
917 failed.

**The conclusion `i < j`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a373998`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path**; absent from the 28,859-path set.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a373998_R1` with the single
open; namespace convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the six-hypothesis chain.
-/

-- Reduction oeis-a373998.R1.H2.R1 of step oeis-a373998.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a373998_R1_H2_R1

open OMA.S_oeis_a373998

/-- The least admissible `i = 2` — `a 1 = 1` is not prime, `a 2 = 2` is. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i = 2 → i < j

/-- The remaining range `i ≠ 2`. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i ≠ 2 → i < j

theorem main : H1 → H2 → OMA.R_oeis_a373998_R1.H2 := by
  intro h1 h2 i j h1i h1j hpi hpj hlt
  by_cases h : i = 2
  · exact h1 i j h1i h1j hpi hpj hlt h
  · exact h2 i j h1i h1j hpi hpj hlt h

end OMA.R_oeis_a373998_R1_H2_R1
