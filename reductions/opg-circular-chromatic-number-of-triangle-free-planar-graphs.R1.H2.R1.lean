import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

-- Credit: @para1lel

/-!
If deleting one edge makes the graph bipartite, the two endpoints of the
removed edge are at even distance at least four in the bipartite graph.
Assign the first distance layers colors `0, 8, 16, 4, 12`, then alternate
`4, 12`. Consecutive layers and the restored edge all meet the `(20, 7)`
separation condition. The residual split distinguishes minimum degree two
from graphs with a vertex of smaller degree.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R1

open SimpleGraph OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

private def OneEdgeBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ u v, G.Adj u v ∧ ∃ b : V → Bool,
    ∀ x y, (G.deleteEdges {s(u, v)}).Adj x y → b x ≠ b y

private def layerColor (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 8 else if n = 2 then 16
  else if n % 2 = 0 then 12 else 4

private lemma layer_lt (n : ℕ) : layerColor n < 20 := by
  unfold layerColor
  split_ifs <;> decide

private lemma layer_step (n : ℕ) :
    (7 : ℤ) ≤ |(layerColor n : ℤ) - layerColor (n + 1)| ∧
      |(layerColor n : ℤ) - layerColor (n + 1)| ≤ 13 := by
  rw [le_abs, abs_le]
  unfold layerColor
  split_ifs <;> norm_num at * <;> omega

private theorem coloring_of_oneEdgeBipartite {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (connected : G.Connected) (triangleFree : G.CliqueFree 3)
    (nonbip : ¬ ∃ f : V → Bool, ∀ u v, G.Adj u v → f u ≠ f v)
    (cert : OneEdgeBipartite G) : ∃ c, IsCircularColoring G 20 7 c := by
  classical
  obtain ⟨u, v, uv, f, proper⟩ := cert
  let H := G.deleteEdges {s(u, v)}
  have del {x y : V} (xy : G.Adj x y) (other : s(x, y) ≠ s(u, v)) : H.Adj x y :=
    deleteEdges_adj.mpr ⟨xy, other⟩
  have endsSame : f u = f v := by
    by_contra different
    refine nonbip ⟨f, fun x y xy => ?_⟩
    by_cases same : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact different
      · exact fun eq => different eq.symm
    · exact proper x y (del xy same)
  have reach : H.Reachable u v := by
    by_contra separate
    let g (x : V) := if H.Reachable u x then f x else !(f x)
    refine nonbip ⟨g, fun x y xy => ?_⟩
    by_cases same : s(x, y) = s(u, v)
    · have endpoint : g u ≠ g v := by
        simp [g, separate, endsSame]
      rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact endpoint
      · exact endpoint.symm
    · have h := del xy same
      have equiv : H.Reachable u x ↔ H.Reachable u y :=
        ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩
      have neq := proper x y h
      simp only [g, equiv]
      split <;> simpa using neq
  have hconn : H.Connected :=
    connected.connected_delete_edge_of_not_isBridge (fun bridge => (isBridge_iff.mp bridge) reach)
  let b : H.Coloring Bool := Coloring.mk f (fun h => proper _ _ h)
  have distanceParity (x : V) : Even (H.dist u x) ↔ f u = f x := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u x
    rw [← hp]
    have h := b.even_length_iff_congr p
    change Even p.length ↔ (f u = true ↔ f x = true) at h
    rw [h]
    cases f u <;> cases f x <;> decide
  have vEven : H.dist u v % 2 = 0 := Nat.even_iff.mp ((distanceParity v).mpr endsSame)
  have notTriangle : H.dist u v ≠ 2 := by
    intro h
    have edist : H.edist u v = 2 := by
      simpa [SimpleGraph.dist, ENat.toNat_eq_iff] using h
    obtain ⟨z,hz⟩ := (edist_eq_two_iff.mp edist).2.2
    change H.Adj u z ∧ H.Adj v z at hz
    have le : H ≤ G := G.deleteEdges_le _
    exact triangleFree {u, v, z} (is3Clique_triple_iff.mpr ⟨uv, le hz.1, le hz.2⟩)
  have vLarge : 4 ≤ H.dist u v := by
    have pos := reach.pos_dist_of_ne uv.ne
    omega
  have uColor : layerColor (H.dist u u) = 0 := by simp [layerColor]
  have vColor : layerColor (H.dist u v) = 12 := by
    simp [layerColor, show H.dist u v ≠ 0 by omega, show H.dist u v ≠ 1 by omega,
      show H.dist u v ≠ 2 by omega, vEven]
  refine ⟨fun x => layerColor (H.dist u x), fun x => layer_lt _, fun x y xy => ?_⟩
  change (7 : ℤ) ≤ |(layerColor (H.dist u x) : ℤ) - layerColor (H.dist u y)| ∧
    |(layerColor (H.dist u x) : ℤ) - layerColor (H.dist u y)| ≤ 13
  by_cases same : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [uColor, vColor] <;> norm_num
  have h := del xy same
  have distNe : H.dist u x ≠ H.dist u y := by
    intro eq
    apply proper x y h
    have parity := (distanceParity x).symm.trans (eq ▸ distanceParity y)
    have sameBool (r s t : Bool) (h : r = s ↔ r = t) : s = t := by
      cases r <;> cases s <;> cases t <;> simp_all
    exact sameBool _ _ _ parity
  rcases (h.diff_dist_adj (u := u)).resolve_left (Ne.symm distNe) with succ | pred
  · rw [succ]
    exact layer_step _
  · have xSucc : H.dist u x = H.dist u y + 1 := by omega
    rw [xSucc, abs_sub_comm]
    exact layer_step _

/-- The residual case with a vertex of degree zero or one. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    ¬ OneEdgeBipartite G → (∃ v, G.degree v ≤ 1) → ∃ c, IsCircularColoring G 20 7 c

/-- The residual case with minimum degree two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → (∃ v, G.degree v ≤ 2) →
    ¬ OneEdgeBipartite G → (∀ v, 2 ≤ G.degree v) → ∃ c, IsCircularColoring G 20 7 c

theorem main : H1 → H2 → OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H2 := by
  intro h1 h2 n G _ connected nonbip planar triangleFree maxDegree lowDegree
  classical
  by_cases cert : OneEdgeBipartite G
  · exact coloring_of_oneEdgeBipartite G connected triangleFree nonbip cert
  by_cases leaf : ∃ v, G.degree v ≤ 1
  · exact h1 n G connected nonbip planar triangleFree maxDegree lowDegree cert leaf
  · exact h2 n G connected nonbip planar triangleFree maxDegree lowDegree cert
      (fun v => by have h : ¬ G.degree v ≤ 1 := fun hv => leaf ⟨v, hv⟩; omega)

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H2_R1
