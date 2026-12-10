import OMAReductions.R_mse_4987006_R1
import Mathlib

/-!
# Step `mse-4987006.R1.H1.R1`: split the girth `g = 3` from `g ≤ 2`

`H1` of that reduction is the **small-girth** case of the cage Hamiltonicity claim:

    ∀ r g n, 3 ≤ r → g ≤ 3 → ∀ G : SimpleGraph (Fin n), IsCage r g n G → G.IsHamiltonian

The split is by `g = 3` versus `g < 3`, and `g = 3` is distinguished by which graph the cage actually is:

* `H1` — `g = 3`. The `(r,3)`-cage is the **complete graph `K_{r+1}`** (the unique graph of girth 3 and degree `r`
  with the minimum number of vertices). Complete graphs on at least three vertices are Hamiltonian, so this branch
  reduces to a single familiar fact about `K_{r+1}` — no cage-theoretic argument is needed.
* `H2` — `g ≤ 2`, i.e. `g ∈ {0, 1, 2}`. Here girth 2 means the graph has a pair of vertices joined by two distinct
  edges and girth ≤ 1 means a loop — degenerate `SimpleGraph` structures in which `IsCage r g n G` may hold only for
  very small `n`. This branch is a genuine boundary case, not an empty one: `g = 2` is reachable for `SimpleGraph`
  without looplessness hypotheses.

Both branches are nonempty under `g ≤ 3` (namely `g = 3` and `g = 2`), so there is no empty branch. The conclusion is a
single predicate, so the glue is a plain `by_cases`.

This complements rounds 626 and 627, which split the *girth at 5* and the *degree at 3* axes respectively; this splits
the *girth at 3* axis. Across the three files the girth axis is decomposed at every point where an exceptional graph
sits: `K_{r+1}` at `g = 3`, `K_{3,3}` at `(r,g) = (3,4)`, and Petersen at `g = 5`.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_4987006_R1` (round 619); `open SimpleGraph`
repeated below (round 621); both branches inhabited (round 506/620).
-/

-- Reduction mse-4987006.R1.H1.R1 of step mse-4987006.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_4987006_R1_H1_R1

open SimpleGraph

/-- The girth-3 case, where the cage is `K_{r+1}`. -/
def H1 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → g ≤ 3 → g = 3 → ∀ G : SimpleGraph (Fin n), OMA.S_mse_4987006.IsCage r g n G →
    G.IsHamiltonian

/-- The degenerate case `g ≤ 2`. -/
def H2 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → g ≤ 3 → g ≠ 3 → ∀ G : SimpleGraph (Fin n), OMA.S_mse_4987006.IsCage r g n G →
    G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_mse_4987006_R1.H1 := by
  intro h1 h2 r g n hr hg
  by_cases h : g = 3
  · exact h1 r g n hr hg h
  · exact h2 r g n hr hg h

end OMA.R_mse_4987006_R1_H1_R1
