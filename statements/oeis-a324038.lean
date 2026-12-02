import Mathlib

/-!
# A324038: the Collatz conjecture as a covering of the odd numbers by CfsTree

`%N A324038`: "Irregular triangle T read by rows: Row n gives the vertex labels of level n of the
tree related to the modified reduced Collatz map A324036."

The tree, called CfsTree, is described in the entry by its successor rules (see the formula
section). Level 0 holds the root label `1`, and level 1 holds the single label `5`. For a vertex
label `t` on level `n >= 1` with successors on level `n+1`:

* `t == 3 (mod 6)` produces `4*t + 1`,
* `t == 1 (mod 6)` produces `(4*t - 1)/3` and `4*t + 1`,
* `t == 5 (mod 6)` produces `(2*t - 1)/3` and `4*t + 1`.

These reproduce the entry's data: level 2 is `{3, 21}` (from `5`), level 3 is `{13, 85}` (from
`3` and `21`), level 4 is `{17, 53, 113, 341}` (from `13` and `85`).

The entry's `%C` states the conjecture: "The Collatz conjecture is that all positive odd integers
appear in this CfsTree. Because the sets of labels on the levels are pairwise disjoint these odd
numbers will then appear just once."

Source: https://oeis.org/A324038
-/

namespace OMA.S_oeis_a324038

/-- The vertices of CfsTree: the labels reachable from the root `1` and from `5` by the
successor rules of A324038. -/
inductive InTree : ℕ → Prop
  | root : InTree 1
  | levelOne : InTree 5
  | of_three {t : ℕ} : InTree t → t % 6 = 3 → InTree (4 * t + 1)
  | of_one_left {t : ℕ} : InTree t → t % 6 = 1 → 6 < t → InTree ((4 * t - 1) / 3)
  | of_one_right {t : ℕ} : InTree t → t % 6 = 1 → 6 < t → InTree (4 * t + 1)
  | of_five_left {t : ℕ} : InTree t → t % 6 = 5 → InTree ((2 * t - 1) / 3)
  | of_five_right {t : ℕ} : InTree t → t % 6 = 5 → InTree (4 * t + 1)

/-- A324038: every positive odd integer appears as a label of CfsTree (and, the levels being
pairwise disjoint, exactly once). -/
theorem main : ∀ m : ℕ, Odd m → InTree m := by
  sorry

end OMA.S_oeis_a324038
