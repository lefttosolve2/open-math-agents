import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2
import Mathlib

/-!
# Step `Reed…for_finite_graphs.R2.H2.R1`: split off the clique-free case `ω = 0`

`H2` of that reduction is the complementary case of Reed's ωΔχ conjecture for **finite** graphs:

    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.cliqueNum : ℕ∞) < G.chromaticNumber → 2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

The split is by `G.cliqueNum = 0` versus `G.cliqueNum ≠ 0`:

* `H1` — `ω = 0`: the graph is **clique-free of size 1**, i.e. edgeless. Combined with the hypothesis `ω < χ` this forces
  `χ ≥ 1`, and the bound becomes `2χ ≤ Δmax + 2` with the clique term contributing nothing. The content is entirely in
  the `Δmax` term and the `+ 2` slack.
* `H2` — `ω ≠ 0`, so `ω ≥ 1`: the graph has at least one vertex. Here all three terms (`χ`, `ω`, `Δmax`) are live, and the
  inequality relates the colouring number to both the clique number and the maximum degree — the genuine content of the
  conjecture.

The split separates the regime where one of the three terms vanishes from the regime where all three interact, which is
where the structure of the inequality differs.

Both branches are reachable (`ω = 0` and `ω = 1` are both realised among finite graphs), so there is no empty branch; the
axis is a decidable equality on the `ℕ`-valued `cliqueNum` and involves no witness.

**Rules checked before writing:** parent declares `namespace OMA.R_ReedOmegaDeltaChi_…_for_finite_graphs_R2` and its
`main` concludes `type_of%` (not a reliable addressability marker per round 663 — so it is **tested** by `oma.sh check`);
no `open` line needed (`G.…` fully qualified); both branches reachable (round 506/620); decidable axis, no witness
(round 509); no existential constant (round 582/594); no `let` (round 486).

**`ℕ∞` caveat (rounds 664–667) checked for this statement:** the split is on `G.cliqueNum = 0`, where `cliqueNum` is
`ℕ`-valued, so `by_cases` on the equality is direct and no `omega`/`not_le.mp` choice arises. The cast `(G.cliqueNum : ℕ∞)`
appears only inside the parent's hypothesis, which is carried unchanged into both branches.
-/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H2.R1 of step
-- ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs.R2.H2
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H2_R1

/-- The clique-free (edgeless) case `ω = 0`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.cliqueNum = 0 → (G.cliqueNum : ℕ∞) < G.chromaticNumber →
      2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

/-- The case `ω ≠ 0`, where all three terms are live. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.cliqueNum ≠ 0 → (G.cliqueNum : ℕ∞) < G.chromaticNumber →
      2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2.H2 := by
  intro h1 h2 V iV iD G iA hclique
  by_cases h : G.cliqueNum = 0
  · exact h1 G h hclique
  · exact h2 G h hclique

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2_H2_R1
