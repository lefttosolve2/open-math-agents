import OMAReductions.R_mse_4987006_R1_H2_R1
import Mathlib

/-!
# Step `mse-4987006…H2.R1.H2.R1`: split off the girth `g = 5`

`H2` of that reduction asserts that a cage of girth `g ≥ 5` and degree `r ≥ 3` is Hamiltonian, provided it is not
isomorphic to the Petersen graph:

    ∀ r g n, 3 ≤ r → 5 ≤ g → ∀ G : SimpleGraph (Fin n), IsCage r g n G →
      IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

The split is by `g = 5` versus `5 < g`, and `g = 5` is genuinely distinguished rather than merely the boundary:

* `H1` — `g = 5`. The Petersen graph is the `(3,5)`-cage, so at girth `5` the exclusion hypothesis
  `IsEmpty (G ≃g petersenGraph)` is doing real work — it is exactly the case the hypothesis was written for. For other
  degrees `r ≥ 3` at girth 5 the cage structure is still the special one the Petersen graph exemplifies.
* `H2` — `5 < g`. Here the Petersen exclusion is vacuous (no cage of girth `> 5` is isomorphic to a girth-5 graph), so
  the statement reduces to "every cage of girth at least 6 and degree at least 3 is Hamiltonian".

The branches are exhaustive and decidable, and **both are inhabited** (`g = 5` and `g = 6` both satisfy `5 ≤ g`). Note
the second branch's hypothesis is vacuously satisfied, which is a *different* situation from an empty branch: the branch
itself is reachable, only one of its hypotheses is automatically true.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_4987006_R1_H2_R1` (round 619); its `open
SimpleGraph OMA.S_mse_4987006` is repeated below (round 621); both branches inhabited (round 506/620).
-/

-- Reduction mse-4987006.R1.H2.R1.H2.R1 of step mse-4987006.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_4987006_R1_H2_R1_H2_R1

open SimpleGraph OMA.S_mse_4987006

/-- The girth-`5` case, where the Petersen exclusion bites. -/
def H1 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → 5 ≤ g → g = 5 → ∀ G : SimpleGraph (Fin n), IsCage r g n G →
    IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

/-- The case `5 < g`, where the Petersen exclusion is vacuous. -/
def H2 : Prop :=
  ∀ r g n : ℕ, 3 ≤ r → 5 ≤ g → g ≠ 5 → ∀ G : SimpleGraph (Fin n), IsCage r g n G →
    IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_mse_4987006_R1_H2_R1.H2 := by
  intro h1 h2 r g n hr hg
  by_cases h : g = 5
  · exact h1 r g n hr hg h
  · exact h2 r g n hr hg h

end OMA.R_mse_4987006_R1_H2_R1_H2_R1
