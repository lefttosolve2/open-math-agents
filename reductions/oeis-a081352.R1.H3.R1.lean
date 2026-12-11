import OMAReductions.R_oeis_a081352_R1
import Mathlib

/-!
# Step `oeis-a081352.R1.H3.R1`: split off the least admissible `n = 4`

`H3` of that reduction gives a closed form for a threshold function:

    ∀ n : ℕ, 4 ≤ n →
      (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3)

The hypothesis `4 ≤ n` is a legible **non-strict** lower bound, so its least element is **`4`**. The split is by `n = 4` versus `n ≠ 4`.

**Why `4` and not `3`:** the expression contains `n - 3` in three places. At `n = 4` that is `1`, so every `n-3` is non-zero and the exponent `(n-3)` of `(-1:ℤ)` is `1`. At `n = 3`
it would be `0`, and at `n < 3` the truncated subtraction would saturate. So `4 ≤ n` is the tightest bound keeping all three occurrences off the floor.

> That is the round-878/913 check applied to a **cast-heavy** expression: the truncation `n - 3` appears three times, and one hypothesis guards all three.

### The densest cast structure in the lane

Five casts, nested, in one expression:

| subterm | what it casts | why |
|---|---|---|
| `(threshold n : ℤ)` | the function value | target type |
| `(n-3:ℕ)` | the subtraction result | keeps it in `ℕ` before the next cast |
| `((n-3:ℕ)+1:ℤ)` | **the whole sum** | `+1` then cast |
| `((n-3:ℕ)+2:ℤ)` | the whole sum | `+2` then cast |
| `(-1:ℤ)` | the literal | base of the power |

The cast in `((n-3:ℕ)+1:ℤ)` applies to `(n-3:ℕ)+1` as a **unit** — so the addition happens in `ℕ` and the result is cast. Writing `((n-3)+1:ℤ)` would cast only `1` in a
different grouping, and writing `(n-3:ℤ)+1` would do the subtraction in `ℤ`, which changes the value at `n < 3`.

**Byte-level verification.** Given five casts and three `n-3` occurrences separated by single characters, the expression was checked against the parent's raw bytes rather than by
reading — the round-958 method, applied to structure rather than to a numeral.

**No spaces** around `-` or `*` in `(n-3:ℕ)` and between the two parenthesised factors, matching the parent exactly.

**`(-1:ℤ)^(n-3)`** — the base is `-1` cast to `ℤ`; the exponent `(n-3)` is the `ℕ` subtraction, parenthesised. So the sign alternates with `n - 3`, and at `n = 4` the power is
`(-1)^1 = -1`.

**At `n = 4`** the right side is `(1+1)*(1+2) - (-1)^1 = 2*3 + 1 = 7`, so the branch asserts `threshold 4 = 7`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a081352_R1` with one `open`; repeated (round 621). Namespace convention verified by the check
(round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a081352.R1.H3.R1 of step oeis-a081352.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a081352_R1_H3_R1

open OMA.S_oeis_a081352

/-- The least admissible `n = 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n = 4 →
    (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3)

/-- The remaining range `n ≠ 4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≠ 4 →
    (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3)

theorem main : H1 → H2 → OMA.R_oeis_a081352_R1.H3 := by
  intro h1 h2 n h4
  by_cases h : n = 4
  · exact h1 n h4 h
  · exact h2 n h4 h

end OMA.R_oeis_a081352_R1_H3_R1
