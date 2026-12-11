import OMAReductions.R_oeis_a299439_R1
import Mathlib

/-!
# Step `oeis-a299439.R1.H3.R1`: split off the least admissible `n = 445`

`H3` of that reduction rules out `n` being the least representer in a bounded range:

    ∀ n : ℕ, 444 < n → n < 4354 → ¬ IsLeast {k : ℕ | Represents k n} n

Two hypotheses bound `n` two-sidedly, so the admissible set is the open interval `(444, 4354)` over `ℕ`, i.e. `[445, 4353]`. Its least element is **`445`** — the lower
bound plus one, because `444 < n` is **strict**. The split is by `n = 445` versus `n ≠ 445`.

**The two-sided case again, and the only configuration where strictness moves the least element off a numeral.** Rounds 846/858/867 had two-sided intervals and the
least element came from the lower bound directly:

| round | bounds | least admissible |
|---|---|---|
| 846 | `58 ≤ n`, `n ≤ 200` | 58 — non-strict lower |
| 858 | `7 ≤ B.card` (lower only) | 7 |
| 867 | `256 ≤ r`, `r < 300` | 256 — non-strict lower |
| **880** | **`444 < n`, `n < 4354`** | **445 — *strict* lower** |

So this is the first two-sided case with a strict lower bound, and the `+1` adjustment is the same phenomenon as round 872's parity adjustment (advance past a value the
condition rejects) but driven by strictness rather than a predicate.

**The conclusion is a negation containing an `IsLeast`**, and it names `n` twice — as the outer variable and as the candidate least element. That is unusual: the
statement says "`n` is not the least `k` representing `n`". Round 869's check asks whether the conclusion's named values are inside the admissible set; here the value
named is `n` itself, which is by construction inside — so no false-branch risk, but it does mean the split at `n = 445` fixes both occurrences simultaneously.

**`{k : ℕ | Represents k n}` has a bound variable `k`**, so per rounds 839–843 the set-builder introduces no axis — nothing is blocked because `k` is not free.

**Occupancy verified per path**: absent from the 28,705-path set. Fourth consecutive round.

Both branches are nonempty (`n = 445` and `n = 446`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a299439_R1` with `open OMA.S_oeis_a299439`, repeated below (round 621 — `Represents`
unqualified). Namespace convention verified by the check (round 856). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no
`Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the two-sided bound and the negated `IsLeast`.
-/

-- Reduction oeis-a299439.R1.H3.R1 of step oeis-a299439.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a299439_R1_H3_R1

open OMA.S_oeis_a299439

/-- The least admissible `n = 445` — the strict lower bound plus one. -/
def H1 : Prop :=
  ∀ n : ℕ, 444 < n → n < 4354 → n = 445 → ¬ IsLeast {k : ℕ | Represents k n} n

/-- The remaining range `n ≠ 445`. -/
def H2 : Prop :=
  ∀ n : ℕ, 444 < n → n < 4354 → n ≠ 445 → ¬ IsLeast {k : ℕ | Represents k n} n

theorem main : H1 → H2 → OMA.R_oeis_a299439_R1.H3 := by
  intro h1 h2 n h444 h4354
  by_cases h : n = 445
  · exact h1 n h444 h4354 h
  · exact h2 n h444 h4354 h

end OMA.R_oeis_a299439_R1_H3_R1
