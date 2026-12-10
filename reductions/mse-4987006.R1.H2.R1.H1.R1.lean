import OMAReductions.R_mse_4987006_R1_H2_R1
import Mathlib

/-!
# Step `mse-4987006…H2.R1.H1.R1`: split off the cubic case `r = 3`

`H1` of that reduction is the girth-4 case of the cage Hamiltonicity claim:

    ∀ r n, 3 ≤ r → ∀ G : SimpleGraph (Fin n), IsCage r 4 n G → G.IsHamiltonian

The split is by `r = 3` versus `3 < r`, and `r = 3` is distinguished rather than merely the boundary of the admissible
set:

* `H1` — `r = 3`. The `(3,4)`-cage is the **complete bipartite graph `K_{3,3}`**, a specific graph whose Hamiltonicity
  is a concrete fact. No argument about general cages is needed, only about this one graph.
* `H2` — `3 < r`. The higher-degree girth-4 cages, where the structure is no longer the single `K_{3,3}` and the
  Hamiltonicity claim must be argued from the defining property of a cage at general degree.

Both branches are nonempty (`r = 3` and `r = 4` both satisfy `3 ≤ r`), so there is no empty branch. The conclusion is a
single predicate, so the glue is a plain `by_cases`.

**Rules checked before writing:** the parent declares `namespace OMA.R_mse_4987006_R1_H2_R1` (round 619); its
`open SimpleGraph OMA.S_mse_4987006` is repeated below (round 621); both branches inhabited (round 506/620).
-/

-- Reduction mse-4987006.R1.H2.R1.H1.R1 of step mse-4987006.R1.H2.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_4987006_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_mse_4987006

/-- The cubic case `r = 3`, whose cage is `K_{3,3}`. -/
def H1 : Prop :=
  ∀ r n : ℕ, 3 ≤ r → r = 3 → ∀ G : SimpleGraph (Fin n), IsCage r 4 n G → G.IsHamiltonian

/-- The higher-degree case `3 < r`. -/
def H2 : Prop :=
  ∀ r n : ℕ, 3 ≤ r → r ≠ 3 → ∀ G : SimpleGraph (Fin n), IsCage r 4 n G → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_mse_4987006_R1_H2_R1.H1 := by
  intro h1 h2 r n hr
  by_cases h : r = 3
  · exact h1 r n hr h
  · exact h2 r n hr h

end OMA.R_mse_4987006_R1_H2_R1_H1_R1
