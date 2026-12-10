import OMAReductions.R_mo_72699_R1
import Mathlib

/-!
# Step `mo-72699.R1.H2.R1`: split off the least admissible `n = 2`

`H2` of that reduction makes `f n` an upper bound for all turn-counts of Hamiltonian paths on `n` vertices:

    ∀ n : ℕ, 2 ≤ n → ∀ m ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}, m ≤ (f n)

The hypothesis `2 ≤ n` is a legible **non-strict** lower bound, so its least element is **`2`** — the bound itself, with no filter on `n`. The split is by `n = 2` versus
`n ≠ 2`.

| step | value |
|---|---|
| bound floor from `2 ≤ n` | `2` |
| filters on `n` | **none** |
| least admissible | **`2`** |

**`m` is bound by the set-membership quantifier**, so it introduces no axis (rounds 839–843): `∀ m ∈ {…}` binds `m`, and the set-builder binds `l` and `t`. The only free
variable is `n`.

**The membership-versus-bound pair with `H1`, sharing `2 ≤ n`.** That parent's `H1` is
`∀ n, 2 ≤ n → (f n) ∈ {t | ∃ l, IsHamPath n l ∧ turns l = t}` — the same relation viewed as membership rather than as a bound. Per round 874's rule, **shared bound ⇒ the
axis transfers**, and here the transferred axis is `n = 2`.

| | `H1` (round 874's kind) | **`H2` (this round)** |
|---|---|---|
| statement | `f n` ∈ the set | `∀ m` in the set, `m ≤ f n` |
| shared bound | `2 ≤ n` | `2 ≤ n` |
| split | `n = 2` | `n = 2` |

**The set-builder's internal `∃ l` does not obstruct the split** — it is inside the set's defining predicate, at depth ≥ 2 from the conclusion's head, and the head is a
`∀ m ∈ …` quantifier.

**`turns l = t`** — the parent binds `t` as the set's member variable and `l` as the path witness; both reproduced in the set-builder.

**`(f n)` parenthesised** in the statement; reproduced with the parentheses.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_72699_R1`; `open` verified by grep and repeated (round 621) — and the negative form checked too (round
942): if there is no open, the names must be qualified. Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path
set.
-/

-- Reduction mo-72699.R1.H2.R1 of step mo-72699.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_72699_R1_H2_R1

open OMA.S_mo_72699

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n = 2 → ∀ m ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}, m ≤ (f n)

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 2 → ∀ m ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}, m ≤ (f n)

theorem main : H1 → H2 → OMA.R_mo_72699_R1.H2 := by
  intro h1 h2 n hn2
  by_cases h : n = 2
  · exact h1 n hn2 h
  · exact h2 n hn2 h

end OMA.R_mo_72699_R1_H2_R1
