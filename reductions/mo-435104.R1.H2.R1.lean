import OMAReductions.R_mo_435104_R1
import Mathlib

/-!
# Step `mo-435104.R1.H2.R1`: split off the least admissible `k = 1`

`H2` of that reduction identifies entries at a Mersenne-indexed row with Stirling numbers:

    ∀ (r k : ℕ), 0 < k → entries (2^r-1) k = Nat.stirlingSecond (r+2) k

The hypothesis `0 < k` is a legible lower bound on `k`, whose least element is `1`. The split is by `k = 1` versus `k ≠ 1`.

**Two arithmetic subterms to reproduce, both with truncated subtraction or a shifted index.**

* **`(2^r-1)`** — the first argument of `entries`. This is `(2^r) - 1` in `ℕ`, i.e. a **Mersenne number**. Writing `2^(r-1)` would be a different sequence entirely, and
  `2^r - 1` without parentheses inside an application would parse differently. At `r = 0` the value is `1 - 1 = 0` — the truncation is reachable, not merely
  hypothetical.
* **`(r+2)`** — the first argument of `Nat.stirlingSecond`, shifted **up** by two. Writing `(r-2)` or `(r+2)` swapped with the second argument would compile against a
  different identity.

So the statement contains one downward-truncated term and one upward-shifted term, in **different argument positions** — the round-820 shift-direction hazard with both
directions present at once.

**The `2^r-1` form has no spaces**, matching the parent's `2^r-1`; `2^r - 1` would be identical in Lean but the copy preserves the given text.

**Occupancy verified per path**: `mo-435104.R1.H2.R1` absent from the 28,705-path set (round 876's lesson). Submit will confirm.

Both branches are nonempty (`k = 1` and `k = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_435104_R1` with `open OMA.S_mo_435104`, repeated below (round 621). Namespace convention
verified by the check (round 856). **Addressability needed no test**: round 877 established this parent is addressable via its `H1` (round 748's per-parent rule) — but
occupancy is **per path** and was checked separately. No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the two-hypothesis chain.
-/

-- Reduction mo-435104.R1.H2.R1 of step mo-435104.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_435104_R1_H2_R1

open OMA.S_mo_435104

/-- The least admissible `k = 1`. -/
def H1 : Prop :=
  ∀ (r k : ℕ), 0 < k → k = 1 → entries (2^r-1) k = Nat.stirlingSecond (r+2) k

/-- The remaining range `k ≠ 1`. -/
def H2 : Prop :=
  ∀ (r k : ℕ), 0 < k → k ≠ 1 → entries (2^r-1) k = Nat.stirlingSecond (r+2) k

theorem main : H1 → H2 → OMA.R_mo_435104_R1.H2 := by
  intro h1 h2 r k hk
  by_cases h : k = 1
  · exact h1 r k hk h
  · exact h2 r k hk h

end OMA.R_mo_435104_R1_H2_R1
