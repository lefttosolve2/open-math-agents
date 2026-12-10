import OMAReductions.R_mo_72699_R1
import Mathlib

/-!
# Step `mo-72699.R1.H1.R1`: split off the least admissible `n = 2`

`H1` of that reduction places `f n` in the set of achievable turn-counts:

    ∀ n : ℕ, 2 ≤ n → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}

The hypothesis `2 ≤ n` is a legible **non-strict** lower bound, so its least element is **`2`**, with no filter on `n`. The split is by `n = 2` versus `n ≠ 2`.

**The membership half of a pair whose bound half was reduced at round 943.** Both hypotheses of this parent carry `2 ≤ n`, so per round 874's rule the axis transfers without
recomputation:

| | **`H1` (this round)** | `H2` (round 943) |
|---|---|---|
| statement | `f n` ∈ the set | `∀ m` in the set, `m ≤ f n` |
| shared bound | `2 ≤ n` | `2 ≤ n` |
| split | `n = 2` | `n = 2` |

That completes the parent. It is the fourth membership/bound pair in the lane (after 844/874, 875/876, and 943's own), and the third where the bound is shared.

**The set-builder binds both `t` and `l`**, and the internal `∃ l` binds `l` again inside the predicate. So `n` is the only free variable — three binders, one axis, the same
count as round 943.

**`(f n)` parenthesised**; reproduced with the parentheses, as the parent writes them.

**A note on what this pair demonstrates.** `H1` says `f n` is *achieved* by some path; `H2` says every achieved turn-count is *at most* `f n`. Together they say `f n` **is the
maximum**. Splitting both at `n = 2` gives, in the first branch, "`f 2` is achieved" and "every count is `≤ f 2`" — i.e. `f 2` is the maximum for two-vertex paths, which is a
concrete fact about the smallest case.

So the two reductions together isolate the base case of the maximum claim from two angles. That is the intended shape of a membership/bound pair, and this parent is its
cleanest instance.

Both branches substantive.

**Rules checked before writing:** parent declares `namespace OMA.R_mo_72699_R1`; `open` verified and repeated (round 621), and the negative form checked (round 942). Namespace
convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set.
-/

-- Reduction mo-72699.R1.H1.R1 of step mo-72699.R1.H1
-- Credit: @thread3d

namespace OMA.R_mo_72699_R1_H1_R1

open OMA.S_mo_72699

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n = 2 → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 2 → (f n) ∈ {t : ℕ | ∃ l, IsHamPath n l ∧ turns l = t}

theorem main : H1 → H2 → OMA.R_mo_72699_R1.H1 := by
  intro h1 h2 n hn2
  by_cases h : n = 2
  · exact h1 n hn2 h
  · exact h2 n hn2 h

end OMA.R_mo_72699_R1_H1_R1
