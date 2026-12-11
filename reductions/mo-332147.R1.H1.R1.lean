import OMAReductions.R_mo_332147_R1
import Mathlib

/-!
# Step `mo-332147.R1.H1.R1`: split off the least admissible `n = 8`

`H1` of that reduction places a prime with a Jacobi-symbol condition between `n` and `2n`:

    ∀ n : ℕ, 5 < n → IsSquare (2*n) → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1

Two hypotheses restrict `n`:

| hypothesis | form | role |
|---|---|---|
| `5 < n` | strict lower bound | floor at `6` |
| `IsSquare (2 * n)` | **filter** on a derived quantity | keeps only `n` with `2n` square |

**The filter is decisive.** `2 * n` is a square only when `n = 2 * m ^ 2` for some `m ≥ 1`, i.e. `n ∈ {2, 8, 18, 32, …}`. Working from the floor `6`:

| candidate | `5 < n` | `IsSquare (2n)` | admissible |
|---|---|---|---|
| 6 | ✓ | `12` — no | no |
| 7 | ✓ | `14` — no | no |
| **8** | ✓ | **`16 = 4²` — yes** | **yes** |

So the least admissible `n` is **`8`** — an adjustment of **`+2`** from the bound `5`. The split is by `n = 8` versus `n ≠ 8`.

**The general form of the `IsSquare (2n)` condition is `n = 2m²`**, and the smallest `n` above `5` in that family is `2 · 2² = 8`. So the adjustment is computed by solving the
Diophantine condition, not by trial — the two trial values `6`, `7` happen to fail, and `8` is the first solution.

| filter form | how the advance is computed | round |
|---|---|---|
| `Even` | check one value | 882 |
| `p.Prime` | check one value | 911 |
| `4 ∣ n` | check three values | 912 |
| **`IsSquare (2n)`** | **solve `n = 2m²`, take least above floor** | **946** |

That is the first filter in the lane whose advance requires **solving a condition** rather than testing successive values — and the reason is that its solution set has density zero.

**Truncations and casts:** `2*(n : ℤ)` has an explicit `ℤ` cast on `n` before multiplication — load-bearing, since `jacobiSym` takes integers. Writing `2*n` without the cast
would not typecheck against `jacobiSym`'s argument type, so this one fails loudly rather than silently.

**`jacobiSym (2*(n : ℤ)) p = 1`** — the Jacobi symbol, with the `= 1` condition (the quadratic-residue condition). The `1` is a value, not a bound.

**The conclusion is an `∃` with a four-way witness conjunction** (`p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym … = 1`) — the existential is not split (round 936's rule), only `n`
is restricted.

**`open` checked**: the parent declares only `namespace OMA.R_mo_332147_R1` with **no `open`**, so names are used as written (round 942's negative form).

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_332147_R1`; no `open` to repeat. Namespace convention verified by the check (round 856). **Occupancy
verified per path**; absent from the 28,944-path set.
-/

-- Reduction mo-332147.R1.H1.R1 of step mo-332147.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_332147_R1_H1_R1

/-- The least admissible `n = 8` — the least `n > 5` with `2n` a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → IsSquare (2*n) → n = 8 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1

/-- The remaining range `n ≠ 8`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → IsSquare (2*n) → n ≠ 8 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ jacobiSym (2*(n : ℤ)) p = 1

theorem main : H1 → H2 → OMA.R_mo_332147_R1.H1 := by
  intro h1 h2 n h5 hsq
  by_cases h : n = 8
  · exact h1 n h5 hsq h
  · exact h2 n h5 hsq h

end OMA.R_mo_332147_R1_H1_R1
