import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

/-!
# Removing large balanced bicliques from Thomassen's conjecture

For each target girth and average degree, fix a finite bipartite witness whose
parts have equal size. Whenever the host contains the complete bipartite graph
on these parts, embed the witness on exactly its image vertices. We prove that
this preserves the vertex count, edge count and extended girth. The remaining
density assertion concerns hosts with bounded balanced biclique number.

For this use of large-girth witnesses inside bicliques, see Du and McCarty,
*A survey of degree-boundedness*, arXiv:2403.05737v2, Section 2.1.
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R1

open SimpleGraph

/-- Finite balanced bipartite witnesses of arbitrarily large girth and average degree. -/
def H1 : Prop :=
  ∀ g k : ℕ, 3 < g → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∃ F : SimpleGraph (Fin m ⊕ Fin m),
      (∀ a b : Fin m, ¬ F.Adj (.inl a) (.inl b) ∧ ¬ F.Adj (.inr a) (.inr b)) ∧
      (k : ℝ) ≤ 2 * (F.edgeSet.ncard : ℝ) / (Fintype.card (Fin m ⊕ Fin m) : ℝ) ∧
      (g : ℕ∞) < F.egirth

/-- Dense hosts with no balanced biclique of the specified size. -/
def H2 : Prop :=
  ∀ g k m : ℕ, 3 < g → 0 < k → 0 < m → ∃ d : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (¬ ∃ f : (Fin m ⊕ Fin m) ↪ V, ∀ a b, G.Adj (f (.inl a)) (f (.inr b))) →
      (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

section

private theorem transfer_to_host {U V : Type} [Fintype U]
    (F : SimpleGraph U) (G : SimpleGraph V) (f : U ↪ V) (p : U)
    (hmap : ∀ u v, F.Adj u v → G.Adj (f u) (f v)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ H.verts.ncard = Fintype.card U ∧
      H.edgeSet.ncard = F.edgeSet.ncard ∧ H.coe.egirth = F.egirth := by
  classical
  let H : G.Subgraph :=
    { verts := Set.range f
      Adj := (F.map f).Adj
      adj_sub := by
        intro x y h
        obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj f F x y).mp h
        exact hmap u v huv
      edge_vert := by
        intro x y h
        obtain ⟨u, v, _, rfl, rfl⟩ := (SimpleGraph.map_adj f F x y).mp h
        exact ⟨u, rfl⟩
      symm := (F.map f).symm }
  let iso : F ≃g H.coe :=
    { toEquiv := Equiv.ofInjective f f.injective
      map_rel_iff' := SimpleGraph.map_adj_apply }
  refine ⟨H, ⟨f p, ⟨p, rfl⟩⟩, ?_, ?_, iso.egirth_eq.symm⟩
  · change (Set.range f).ncard = Fintype.card U
    rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card]
  · change (F.map f).edgeSet.ncard = F.edgeSet.ncard
    rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

theorem main : H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H2 := by
  intro witnesses exclude g k hg hk
  obtain ⟨m, hm, F, across, hdegree, hgirth⟩ := witnesses g k hg hk
  obtain ⟨d, hd⟩ := exclude g k m hg hk hm
  refine ⟨d, ?_⟩
  intro V _ G hG
  by_cases has : ∃ f : (Fin m ⊕ Fin m) ↪ V, ∀ a b, G.Adj (f (.inl a)) (f (.inr b))
  · obtain ⟨f, hf⟩ := has
    have lift : ∀ u v, F.Adj u v → G.Adj (f u) (f v) := by
      intro u v huv
      cases u with
      | inl a =>
        cases v with
        | inl b => exact ((across a b).1 huv).elim
        | inr b => exact hf a b
      | inr a =>
        cases v with
        | inl b => exact (hf b a).symm
        | inr b => exact ((across a b).2 huv).elim
    obtain ⟨H, hne, hverts, hedges, hgirth'⟩ := transfer_to_host F G f (.inl ⟨0, hm⟩) lift
    exact ⟨H, hne, by simpa only [hverts, hedges] using hdegree,
      by simpa only [hgirth'] using hgirth⟩
  · exact hd V G has hG

end

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R1
