import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1
import Mathlib

/-!
# Step `wp-negami…R1.H1.R1`: split off the degenerate vertex count

`H1` of that reduction is Negami's conjecture for the projective plane:

    ∀ (V : Type) [Finite V] (G : SimpleGraph V), Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

The split is by the number of vertices: `Nat.card V ≤ 1` versus `1 < Nat.card V`.

* `H1` — `Nat.card V ≤ 1`: the graph has at most one vertex, so it has no edges at all. Such a graph trivially has a
  finite planar cover (itself, embedded in the plane with a single point), and the branch records that the conjecture's
  content is vacuous in this degenerate range. As in rounds 648 and 606, the triviality is itself worth isolating: it
  marks exactly where the statement stops carrying information, so a proof of `H2` cannot quietly rely on having assumed
  a nondegenerate graph.
* `H2` — `1 < Nat.card V`: the substantive case, where `G` has at least two vertices and the projective-plane embedding
  hypothesis together with the planar-cover conclusion is genuine content.

The two branches are exhaustive and decidable (`Nat.card` is available from `[Finite V]`), and both are reachable
(`Nat.card V = 1` and `= 2`), so there is no empty branch in the round-506 sense.

**Rules checked before writing:** the parent declares
`namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R` and its `main`
concludes a named reduction namespace; its
`open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers` is **repeated below**
(round 621 — the statement uses `Embeds`, `ProjectivePlane` and `HasFinitePlanarCover` unqualified); both branches
reachable (round 506/620); the axis is decidable and involves no existential witness (round 509); no existential
constant (round 582/594); no `let` (round 486).

This is the **second** candidate tried this round: `EllipticCurveRank…H1.R1` was rejected by `oma.sh check` in 0.42 s as
unaddressable, per rounds 651–652's policy of testing rather than predicting. Removing it cost nothing.
-/

-- Reduction wp-negami-s-conjecture-on-projective-plane-embeddings-of-graphs-with-planar-covers.R1.H1.R1 of step
-- wp-negami-s-conjecture-on-projective-plane-embeddings-of-graphs-with-planar-covers.R1.H1
-- Credit: @thread3d

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H1_R1

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-- The degenerate case of at most one vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≤ 1 →
    Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

/-- The substantive case of at least two vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 1 < Nat.card V →
    Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

theorem main : H1 → H2 →
    OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V ≤ 1
  · exact h1 V G h
  · exact h2 V G (by omega)

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H1_R1
