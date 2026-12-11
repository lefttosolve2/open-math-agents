import OMAReductions.R_mo_388967_R1
import Mathlib

/-!
# Step `mo-388967.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction places an odd number in the set of achievable subspace ranks:

    ∀ n : ℕ, 0 < n →
      (2 * n - 1) ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}

The hypothesis `0 < n` is a legible **strict** lower bound, so its floor is `1`; there is **no filter on `n`**, so no advance is required. The least admissible `n` is **`1`**,
and the split is by `n = 1` versus `n ≠ 1`.

| step | value |
|---|---|
| bound floor from `0 < n` | `1` |
| filters on `n` | **none** |
| least admissible | **`1`** |

**The truncation `2 * n - 1` is unreachable from its floor**: at `n = 1` the value is `2 - 1 = 1 > 0`, and for `n ≥ 1` it is `≥ 1`. So the hypothesis `0 < n` is exactly what
keeps the subtraction off its saturated value — the round-878/913 check, satisfied by the bound itself rather than by a filter.

> `2 * n - 1` and `2 * (n - 1)` differ at `n = 0` only, and the hypothesis excludes that case. So on the admissible set the two readings agree — which is precisely why the
> hypothesis must be reproduced: drop it and the two become different statements.

**Three binders, one free variable**: the set-builder binds `d`, the inner `∃` binds `A`, and `ℕ → Sq n` is a function type. So `n` is the only free variable (round 943's
count).

**`ℂ` and `Submodule.span ℂ (Set.range A)`** — the span is taken over `ℂ`, so the modules are complex vector spaces; the `ℂ` appears twice (in `Submodule.span ℂ` and
`Module.finrank ℂ`) and must not be dropped. `Set.range A` is the range of the family `A : ℕ → Sq n`.

**`A : ℕ → Sq n`** — a sequence of square matrices of order `n`, so `Sq n` is a matrix type indexed by `n`. This is why the statement is about `n` at all: the matrix order is
the free variable.

**`Admissible n A`** is a named predicate on both, reproduced unqualified under the parent's `open`.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_388967_R1` with one `open`; repeated (round 621), and the negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction mo-388967.R1.H1.R1 of step mo-388967.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_388967_R1_H1_R1

open OMA.S_mo_388967

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n = 1 →
    (2 * n - 1) ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 1 →
    (2 * n - 1) ∈ {d : ℕ | ∃ A : ℕ → Sq n, Admissible n A ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = d}

theorem main : H1 → H2 → OMA.R_mo_388967_R1.H1 := by
  intro h1 h2 n hn0
  by_cases h : n = 1
  · exact h1 n hn0 h
  · exact h2 n hn0 h

end OMA.R_mo_388967_R1_H1_R1
