import Mathlib

/-!
# OEIS A006468

Number of rooted planar maps with 4 faces and `n` vertices and no isthmuses.

Conjecture (Simon Plouffe, 1992; proved by Andrew Howroyd, Apr 02 2021):
`a(n) = n * (n+1) * (n+2) * (2*n^3 + 33*n^2 + 142*n + 123) / 360` for every `n ≥ 1`.

Source: https://oeis.org/A006468

Statement fix: an earlier version defined `a n` as the right-hand side itself, which made the
statement true by `rfl`. Here the maps are counted.

Maps are encoded combinatorially. A map with `e` edges has darts `Fin (2 * e)`, a rotation `σ`
(its cycles are the vertices) and a fixed-point-free involution `α` (its cycles are the edges),
with `σ` and `α` generating a transitive group (the map is connected). The faces are the cycles
of `σ * α`. A connected map with `n` vertices and 4 faces is planar exactly when it has `n + 2`
edges (Euler), so the darts are `Fin (2 * (n + 2))`. In a planar map an edge is an isthmus
exactly when the same face lies on both of its sides, that is, when its two darts lie in the same
cycle of `σ * α`. A rooted map has no automorphism other than the identity, so every rooted map
with `2 * e` darts has exactly `(2 * e - 1)!` labellings that send its root to a given dart, and
the number of rooted maps is the number of labelled maps divided by `(2 * e - 1)!`.
-/

namespace OMA.S_oeis_a006468

open Equiv

/-- `σ` and `α` define a connected map on the darts `Fin m`. -/
def IsMap {m : ℕ} (σ α : Perm (Fin m)) : Prop :=
  α * α = 1 ∧ (∀ d, α d ≠ d) ∧ MulAction.IsPretransitive (Subgroup.closure {σ, α}) (Fin m)

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def numCycles {m : ℕ} (π : Perm (Fin m)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers π) (Fin m))

/-- Some edge has the same face on both sides: its two darts lie in one cycle of `σ * α`. -/
def HasIsthmus {m : ℕ} (σ α : Perm (Fin m)) : Prop :=
  ∃ d, α d ∈ MulAction.orbit (Subgroup.zpowers (σ * α)) d

/-- Labelled planar maps with `n` vertices, `n + 2` edges, 4 faces and no isthmus. -/
noncomputable def labelled (n : ℕ) : ℕ :=
  Nat.card {p : Perm (Fin (2 * (n + 2))) × Perm (Fin (2 * (n + 2))) //
    IsMap p.1 p.2 ∧ numCycles p.1 = n ∧ numCycles (p.1 * p.2) = 4 ∧ ¬ HasIsthmus p.1 p.2}

/-- The number of rooted planar maps with 4 faces, `n` vertices and no isthmuses. -/
noncomputable def a (n : ℕ) : ℕ :=
  labelled n / (2 * (n + 2) - 1).factorial

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360 := by
  sorry

end OMA.S_oeis_a006468
