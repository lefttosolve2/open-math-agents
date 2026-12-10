import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1
import Mathlib

/-!
# Step `wp-negami…R1.H2.R1`: split off the empty vertex type

`H2` of that reduction is the converse direction of Negami's conjecture for the projective plane:

    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected → HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

The split is by `Nat.card V = 0` versus `Nat.card V ≠ 0`:

* `H1` — `Nat.card V = 0`: the vertex type is **empty**, so `G` is the empty graph. This is the sharp degenerate case
  for the hypothesis `G.Connected`: the empty graph is connected, has a finite planar cover (itself), and embeds in the
  projective plane vacuously. The branch records that the implication holds for a reason unrelated to any embedding
  theory — worth isolating so a proof of `H2` cannot assume a nonempty vertex set without saying so.
* `H2` — `Nat.card V ≠ 0`: at least one vertex, where connectedness and the planar cover carry real content and the
  projective-plane embedding must be constructed.

The axis differs from round 656's, which split the companion statement at `Nat.card V ≤ 1`: there the concern was the
edgeless regime (no edges ⇒ trivial planar cover), here it is the *empty* regime (no vertices ⇒ trivial connectedness).
The two statements are converses, so their degenerate ends are at different points of the vertex count.

Both branches are reachable (`Nat.card V = 0` and `= 1`), so no empty branch; the axis is decidable via `Nat.card` and
involves no existential witness.

**Rules checked before writing:** parent declares
`namespace OMA.R_wp_negami_…_R1`; its `open OMA.S_wp_negami_…` is repeated below (round 621); both branches reachable
(round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486);
addressability left to `oma.sh check` per rounds 651–652.
-/

-- Reduction wp-negami-s-conjecture-on-projective-plane-embeddings-of-graphs-with-planar-covers.R1.H2.R1 of step
-- wp-negami-s-conjecture-on-projective-plane-embeddings-of-graphs-with-planar-covers.R1.H2
-- Credit: @thread3d

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H2_R1

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-- The empty-graph case. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V = 0 →
    G.Connected → HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

/-- The nonempty case. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≠ 0 →
    G.Connected → HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

theorem main : H1 → H2 →
    OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V = 0
  · exact h1 V G h
  · exact h2 V G h

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1_H2_R1
