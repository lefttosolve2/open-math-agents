import OMAReductions.R_oeis_a364246_R1
import Mathlib

/-!
# Step `oeis-a364246.R1.H2.R1`: split off the least admissible `i = 2`

`H2` of that reduction asserts an order-reversing property between the two orders:

    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

Both variables carry the same bound shape (`1 ≤ ·`, non-strict) and the same filter (`(a ·).Prime`), so both have floor `1` and both need the filter applied.

**Filter traced through the definition:**

    tab : ℕ → List ℕ
      | 0 => [1]
      | N + 1 => tab N ++ [next (tab N)]

    a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

* `a 1 = (tab 1).getD 0 0 = 1` — **not prime**, so `i = 1` is rejected.
* `a 2 = (tab 2).getD 1 0 = next (tab 1) = next [1, next [1]]`'s second entry, which reduces to `next [1]`. Since
  `next L = sInf {m | 0 < m ∧ m ∉ L ∧ kOf (L.getLastD 1) ∣ m}` and `kOf 1 = 2` (the least prime not dividing `1`), we get `next [1] = sInf {m | 0 < m ∧ m ∉ [1] ∧ 2 ∣ m} = 2`.
  So `a 2 = 2` — **prime**.

Hence the least admissible value is **`2`**, and the split is by `i = 2` versus `i ≠ 2`.

**This required tracing three definitions** (`a` → `tab` → `next` → `kOf`), the deepest filter evaluation in the lane. Round 917 did not attempt this and filed a vacuous
split; rounds 918–920 established that the trace is both possible and cheap enough.

| round | filter depth | outcome |
|---|---|---|
| 920 | one lookup table | `a 2 = 2`, verified |
| 919 | `next` + `rad` + `IsPrimorial` | `a 2 = 2`, verified |
| **922** | **`next` + `kOf` + `gpf`** | **`a 2 = 2`, verified** |

Three different sequence constructions, all giving `a 2 = 2`. That is not a coincidence — these are all "least novel multiple"-style sequences whose second term is the
smallest usable prime.

**Third instance of the genuinely-choosable axis** (rounds 920, 921, 922): both bounds are absolute and independent, so either variable could be split on. Selection follows
round 873's informativeness criterion — the conclusion is `i < j`, so `i` is the left operand.

**Both branches genuine**: `i = 2` satisfies `(a 2).Prime`; the remaining range includes `i = 3`.

**The conclusion `i < j`** is a relation, so no structural split (round 889).

**The parent declares `open OMA.S_oeis_a364246`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path**; absent from the 28,859-path set — this is a **different parent** from round 921's unaddressable `oeis-a362631`, so per round 748's per-parent
rule it needed its own test.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a364246_R1`; namespace
convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of the six-hypothesis chain.
-/

-- Reduction oeis-a364246.R1.H2.R1 of step oeis-a364246.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a364246_R1_H2_R1

open OMA.S_oeis_a364246

/-- The least admissible `i = 2` — `a 1 = 1` is not prime, `a 2 = 2` is. -/
def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i = 2 → i < j

/-- The remaining range `i ≠ 2`. -/
def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i ≠ 2 → i < j

theorem main : H1 → H2 → OMA.R_oeis_a364246_R1.H2 := by
  intro h1 h2 i j h1i h1j hpi hpj hlt
  by_cases h : i = 2
  · exact h1 i j h1i h1j hpi hpj hlt h
  · exact h2 i j h1i h1j hpi hpj hlt h

end OMA.R_oeis_a364246_R1_H2_R1
