import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2
import Mathlib

/-!
# Step `Reed…for_finite_graphs.R2.H1.R1`: split off the clique-free case `ω = 0`

`H1` of that reduction is one half of Reed's ωΔχ conjecture for **finite** graphs:

    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.chromaticNumber ≤ G.cliqueNum → 2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

The split is by `G.cliqueNum = 0` versus `G.cliqueNum ≠ 0`:

* `H1` — `ω = 0`: the graph is edgeless. Combined with the hypothesis `χ ≤ ω = 0` this forces `χ = 0` as well, so the
  inequality reads `0 ≤ 0 + Δmax + 2` — satisfied by nonnegativity, with the `+ 2` slack being the only thing that matters.
  Isolating it records that in the clique-free regime the statement carries no colouring content.
* `H2` — `ω ≠ 0`, so `ω ≥ 1`: at least one vertex, and both `χ` and `ω` are live. This is the regime in which the
  hypothesis `χ ≤ ω` is a genuine constraint (Reed's conjecture predicts `χ ≤ ωΔ`, so this branch is the "colouring number
  no larger than clique number" case) and the bound relates `χ`, `ω` and `Δmax` non-trivially.

The split separates the degenerate edgeless regime from the one where all three terms interact — and it is the companion to
round 668's reduction of the sibling `H2`, which split the same family at the same `ω = 0` point but under the opposite
hypothesis `ω < χ`.

**Rules checked before writing:** parent declares
`namespace OMA.R_ReedOmegaDeltaChi_…_for_finite_graphs_R2` and its `main` concludes `type_of%` (tested by `oma.sh check`,
not predicted — round 663); no `open` line needed (`G.…` fully qualified); both branches reachable (round 506/620);
decidable axis on the `ℕ`-valued `cliqueNum`, no witness (round 509); no existential constant (round 582/594); no `let`
(round 486).

**Round 668's lesson applied — twice, pre-emptively:**

1. The statement is copied **verbatim** from the parent's `def H1`, including `G.maxDegree` (round 668's cycle-3 error came
   from writing `G.emaxDegree` from memory) and `G.cliqueNum` without a `ℕ∞` cast (the cast appears only in the sibling
   `H2`, not here).
2. If `oma.sh check` reports a bare type mismatch, go straight to `lake env lean` in `.oma/formal-conjectures/` for the
   full expected-versus-actual types rather than guessing.
-/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H1.R1 of step
-- ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H1
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H1_R1

/-- The clique-free (edgeless) case `ω = 0`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.cliqueNum = 0 → G.chromaticNumber ≤ G.cliqueNum →
      2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

/-- The case `ω ≠ 0`, where all three terms are live. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.cliqueNum ≠ 0 → G.chromaticNumber ≤ G.cliqueNum →
      2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2.H1 := by
  intro h1 h2 V iV iD G iA hchi
  by_cases h : G.cliqueNum = 0
  · exact h1 G h hchi
  · exact h2 G h hchi

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H1_R1
