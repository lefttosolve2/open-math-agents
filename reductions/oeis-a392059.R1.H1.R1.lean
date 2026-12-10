import OMAReductions.R_oeis_a392059_R1
import Mathlib

/-!
# Step `oeis-a392059.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places a sequence value inside a period set:

    ∀ n : ℕ, 0 < n → (a n) ∈ {k : ℕ | IsPeriod n k}

The hypothesis `0 < n` is a **legible lower bound with no upper bound**, so its least element is `1` — the strictness of `0 <` is what makes it `1`
rather than `0` (rounds 753, 764, 812, 828, 839, 840 — seventh instance).

**The membership's predicate is opaque** (`IsPeriod n k` reveals nothing about which `k` it admits), but per rounds 839/840 the illegibility blocks only
variables that remain **free**. Here `k` is bound by the set-builder and `a n` is supplied by the statement, so the only free variable is `n`, whose
constraint `0 < n` is fully legible. The split proceeds on `n`.

That makes this the **third mechanism** in the series — the unavailable variable is `k`, unavailable because the set-builder binds it:

| round | unavailable variable | why |
|---|---|---|
| 839 | `b` | supplied as `(n/2+1)` |
| 840 | `m` | bound by `∀ m ∈ …` |
| **841** | **`k`** | **bound by the set-builder `{k | …}`** |

Three instances, three distinct binding mechanisms, one rule: split on what is free.

**The parenthesisation `(a n)` must be reproduced.** The statement writes `(a n) ∈ …` with explicit parentheses around the sequence application. They are
cosmetic — `a n ∈ …` would elaborate identically — but the parent has them and the copy preserves them (round 731).

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a392059_R1` with `open OMA.S_oeis_a392059`, repeated below (round 621 — `a`
and `IsPeriod` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no
`∀ᶠ`; verbatim copy of `0 < n → (a n) ∈ {k : ℕ | IsPeriod n k}` with full lines read.
-/

-- Reduction oeis-a392059.R1.H1.R1 of step oeis-a392059.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a392059_R1_H1_R1

open OMA.S_oeis_a392059

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 → (a n) ∈ {k : ℕ | IsPeriod n k}

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 → (a n) ∈ {k : ℕ | IsPeriod n k}

theorem main : H1 → H2 → OMA.R_oeis_a392059_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 1
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a392059_R1_H1_R1
