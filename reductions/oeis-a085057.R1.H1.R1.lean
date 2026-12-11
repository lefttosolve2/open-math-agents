import OMAReductions.R_oeis_a085057_R1
import Mathlib

/-!
# Step `oeis-a085057.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places a squarefree part in a value set:

    ∀ n : ℕ, 1 ≤ n → sqfreePart (2 * n).factorial ∈ {m : ℕ | IsValue n m}

The hypothesis `1 ≤ n` is a legible **non-strict** lower bound, so its least element is **`1`** — the bound itself. The split is by `n = 1` versus `n ≠ 1`.

**Seventh predictive application of round 904's rule** — `c ≤ n` with `c = 1` gives least element `1`, not `2`. The non-strict form is what makes the difference: had it
been `0 < n`, the answer would also be `1`, but had it been `1 < n` it would be `2` (round 904's distinction, here resolved in the `≤` direction).

**The set-builder binds `m`**, so per rounds 839–843 it introduces no axis: `m` is not free, and nothing is blocked. The only free variable is `n`, whose bound is legible —
so the parameter split is the only option and is unobstructed.

**A compound argument**: `sqfreePart (2 * n).factorial`. The term is a function applied to a function applied to `2 * n` — so the argument is
`sqfreePart ((2 * n).factorial)`, with `2 * n` computed first, then `factorial`, then `sqfreePart`. Parenthesisation is load-bearing: `sqfreePart (2 * n).factorial` and
`(sqfreePart (2 * n)).factorial` are different terms, and dot notation makes the nesting easy to misread.

That is the round-877 nested-cast hazard in a function-application form: instead of a cast inside a cast, it is an application inside an application, and both require the
parentheses to be reproduced exactly.

**`(2 * n).factorial` uses dot notation on a parenthesised product.** Writing `(2 * n).factorial` is `Nat.factorial (2 * n)`; writing `2 * n.factorial` would parse
differently (precedence) and compile against a different quantity.

**The conclusion is a set membership** with a named predicate `IsValue n m` inside, so no connective at the head; the parameter split is the only option.

**The parent declares `open OMA.S_oeis_a085057`**; repeated below (round 621 — `sqfreePart` and `IsValue` unqualified).

**Occupancy verified per path**; absent from the 28,859-path set. First target from the "unworked families" filter (47 candidates) — a fresh family.

Both branches are nonempty (`n = 1` and `n = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a085057_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of `1 ≤ n → sqfreePart (2 * n).factorial ∈ {m : ℕ | IsValue n m}`.
-/

-- Reduction oeis-a085057.R1.H1.R1 of step oeis-a085057.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a085057_R1_H1_R1

open OMA.S_oeis_a085057

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → sqfreePart (2 * n).factorial ∈ {m : ℕ | IsValue n m}

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → sqfreePart (2 * n).factorial ∈ {m : ℕ | IsValue n m}

theorem main : H1 → H2 → OMA.R_oeis_a085057_R1.H1 := by
  intro h1 h2 n h1n
  by_cases h : n = 1
  · exact h1 n h1n h
  · exact h2 n h1n h

end OMA.R_oeis_a085057_R1_H1_R1
