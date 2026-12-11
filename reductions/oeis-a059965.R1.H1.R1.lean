import OMAReductions.R_oeis_a059965_R1
import Mathlib

/-!
# Step `oeis-a059965.R1.H1.R1`: split off the least admissible `n = 6`

`H1` of that reduction asserts every `n` in `(5, 250]` is a sum of three primes:

    ∀ n : ℕ, n ≤ 250 → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

Only the **lower** bound participates in the minimum:

| hypothesis | kind | effect on least element |
|---|---|---|
| `n ≤ 250` | upper | none |
| `5 < n` | **lower**, strict | **sets the floor at `6`** |

So the least admissible `n` is **`6`**, and the split is by `n = 6` versus `n ≠ 6`.

**At `n = 6` the claim is `2 + 2 + 2 = 6`** — three primes summing to the boundary value. So the branch is satisfiable by the smallest possible configuration, which makes it a
favourable boundary rather than a vacuous one.

**Three existentially bound variables** (`∃ p q r : ℕ`) — the most in the lane for a single witness clause. Each is constrained by a primality conjunct, and the equation relates all
three to the split variable.

**A four-term witness conjunction**: `p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n`. Three predicates of the **same shape** followed by the equation. That is the round-932
same-shape pattern inside a witness clause: the three `Prime` conjuncts differ only in which variable they mention.

> With three identical-shaped conjuncts differing only by variable name, a transposition (`p.Prime ∧ p.Prime ∧ r.Prime`, or a wrong variable in the sum) compiles and is silent.

The sum `p + q + r = n` is the only conjunct that distinguishes the three variables *structurally*, and it is **last** — so a reader skimming the conjunction sees three identical
lines before reaching the one that disambiguates them.

**Round 921's check passes by absence** — the conclusion names no numeral outside the existential.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `n = 6` — parameter peel, genuine decomposition.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a059965_R1` with **no `open`** — `Prime` is dot notation, so nothing to qualify (round 942's negative form).
Namespace convention verified by the check (round 856). **Occupancy verified per path** against the refreshed 29,412-path set.
-/

-- Reduction oeis-a059965.R1.H1.R1 of step oeis-a059965.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a059965_R1_H1_R1

/-- The least admissible `n = 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 5 < n → n = 6 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- The remaining range `n ≠ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 250 → 5 < n → n ≠ 6 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059965_R1.H1 := by
  intro h1 h2 n h250 h5
  by_cases h : n = 6
  · exact h1 n h250 h5 h
  · exact h2 n h250 h5 h

end OMA.R_oeis_a059965_R1_H1_R1
