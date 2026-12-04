import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1
import Mathlib

/-! The line graph of a four-edge-connected graph `G` is four-vertex-connected.

* Five edges: a vertex `v` has at least four edges (the cut of `{v}`); one of them is `s(v, a)`,
  and the cut of `{a}` has an edge other than `s(v, a)`, which does not contain `v`.
* Deleting a set `D` of fewer than four edges keeps `G` connected: the vertices reachable from
  `x` avoiding `D` form a set whose edge cut lies inside `D`, so it is everything.
* A walk avoiding `D` from a vertex of `f` to a vertex of `g` lifts to a walk in the line graph
  avoiding `D`, since consecutive edges share a vertex. -/

namespace OMA.Proof_opg_hlg_inf_R1_H2

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

theorem reach_of_delete {V : Type} (G : SimpleGraph V) (hG : IsFourEdgeConnected G)
    (D : Finset (Sym2 V)) (hD : D.card < 4) (x y : V) :
    (G.deleteEdges (D : Set (Sym2 V))).Reachable x y := by
  by_contra hxy
  set T : Set V := {z | (G.deleteEdges (D : Set (Sym2 V))).Reachable x z} with hT
  have hTne : T.Nonempty := ⟨x, SimpleGraph.Reachable.refl x⟩
  have hTc : Tᶜ.Nonempty := ⟨y, hxy⟩
  have h4 := hG.2 T hTne hTc
  have hsub : edgeCut G T ⊆ (D : Set (Sym2 V)) := by
    rintro e ⟨he, a, ha, b, hb, rfl⟩
    by_contra hnot
    apply hb
    have hadj : (G.deleteEdges (D : Set (Sym2 V))).Adj a b := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨(SimpleGraph.mem_edgeSet (G := G)).mp he, hnot⟩
    exact SimpleGraph.Reachable.trans ha hadj.reachable
  have h5 := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at h5
  have h6 : ((4 : ℕ) : ℕ∞) ≤ (D.card : ℕ∞) := h4.trans h5
  have h7 : 4 ≤ D.card := by exact_mod_cast h6
  omega

theorem reach_of_share {V : Type} (G : SimpleGraph V) (S : Set G.edgeSet)
    (f g : ↥(Sᶜ)) (v : V) (hf : v ∈ (f.1 : Sym2 V)) (hg : v ∈ (g.1 : Sym2 V)) :
    (G.lineGraph.induce Sᶜ).Reachable f g := by
  by_cases hfg : f = g
  · rw [hfg]
  · apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists]
    exact ⟨fun h => hfg (Subtype.ext h), v, hf, hg⟩

theorem five_edges {V : Type} (G : SimpleGraph V) (hG : IsFourEdgeConnected G) :
    Nonempty (Fin 5 ↪ G.edgeSet) := by
  classical
  obtain ⟨v, w, hvw⟩ := @exists_pair_ne V hG.1
  have hA := hG.2 {v} (Set.singleton_nonempty v) ⟨w, by simpa using hvw.symm⟩
  obtain ⟨t, htA, ht4⟩ := Set.exists_subset_encard_eq hA
  have htfin : t.Finite := Set.finite_of_encard_eq_coe ht4
  have htcard : htfin.toFinset.card = 4 := by
    have := htfin.encard_eq_coe_toFinset_card
    rw [ht4] at this
    exact_mod_cast this.symm
  obtain ⟨e0, he0⟩ : htfin.toFinset.Nonempty := by
    rw [← Finset.card_pos, htcard]
    norm_num
  rw [Set.Finite.mem_toFinset] at he0
  obtain ⟨he0E, v', hv', a, ha, he0eq⟩ := htA he0
  rw [Set.mem_singleton_iff] at hv'
  rw [hv'] at he0eq
  rw [Set.mem_singleton_iff] at ha
  have hB := hG.2 {a} (Set.singleton_nonempty a) ⟨v, by simpa using Ne.symm ha⟩
  obtain ⟨e1, he1B, he1ne⟩ : ∃ e1 ∈ edgeCut G {a}, e1 ≠ s(v, a) := by
    by_contra hcon
    push Not at hcon
    have hsub : edgeCut G {a} ⊆ {s(v, a)} := fun e he => hcon e he
    have := (hB.trans (Set.encard_le_encard hsub))
    rw [Set.encard_singleton] at this
    norm_num at this
  obtain ⟨he1E, a', ha', z, hz, he1eq⟩ := he1B
  rw [Set.mem_singleton_iff] at ha'
  rw [ha'] at he1eq
  have he1t : e1 ∉ htfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro hmem
    obtain ⟨-, v'', hv'', y, hy, heq⟩ := htA hmem
    rw [Set.mem_singleton_iff] at hv''
    rw [hv'', he1eq, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact ha h1
    · apply he1ne
      rw [he1eq, h2, Sym2.eq_swap]
  set F : Finset (Sym2 V) := insert e1 htfin.toFinset with hFdef
  have hF : F.card = 5 := by
    rw [hFdef, Finset.card_insert_of_notMem he1t, htcard]
  have hFE : ∀ x ∈ F, x ∈ G.edgeSet := by
    intro x hx
    rw [hFdef, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | hx
    · exact he1E
    · exact (htA hx).1
  refine ⟨⟨fun i => ⟨(F.equivFin.symm (Fin.cast hF.symm i)).1,
    hFE _ (F.equivFin.symm (Fin.cast hF.symm i)).2⟩, ?_⟩⟩
  intro i j hij
  simp only [Subtype.mk.injEq] at hij
  have := F.equivFin.symm.injective (Subtype.ext hij)
  exact Fin.cast_injective _ this

end OMA.Proof_opg_hlg_inf_R1_H2

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs in
theorem OMA.solution :
    OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H2 := by
  intro V G hG
  classical
  obtain ⟨emb⟩ := OMA.Proof_opg_hlg_inf_R1_H2.five_edges G hG
  refine ⟨⟨emb⟩, ?_⟩
  intro S hS
  set D : Finset (Sym2 V) := S.map (Function.Embedding.subtype _) with hDdef
  have hD : D.card < 4 := by rw [hDdef, Finset.card_map]; exact hS
  -- some edge survives
  have hne : Nonempty ↥((S : Set G.edgeSet)ᶜ) := by
    have hlt : S.card < (Finset.univ.map emb).card := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨e, -, heS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨e, heS⟩⟩
  -- walks avoiding `D` lift to the line graph
  have hlift : ∀ (a b : V) (p : (G.deleteEdges (D : Set (Sym2 V))).Walk a b)
      (f g : ↥((S : Set G.edgeSet)ᶜ)), a ∈ (f.1 : Sym2 V) → b ∈ (g.1 : Sym2 V) →
      (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable f g := by
    intro a b p
    induction p with
    | nil =>
      intro f g hf hg
      exact OMA.Proof_opg_hlg_inf_R1_H2.reach_of_share G _ f g _ hf hg
    | @cons a c b hadj p ih =>
      intro f g hf hg
      rw [SimpleGraph.deleteEdges_adj] at hadj
      have hnS : (⟨s(a, c), (SimpleGraph.mem_edgeSet (G := G)).mpr hadj.1⟩ : G.edgeSet) ∉
          (S : Set G.edgeSet) := by
        intro hmem
        apply hadj.2
        rw [Finset.mem_coe] at hmem ⊢
        rw [hDdef, Finset.mem_map]
        exact ⟨_, hmem, rfl⟩
      let h : ↥((S : Set G.edgeSet)ᶜ) := ⟨⟨s(a, c), (SimpleGraph.mem_edgeSet (G := G)).mpr hadj.1⟩, hnS⟩
      have h1 : (G.lineGraph.induce (S : Set G.edgeSet)ᶜ).Reachable f h :=
        OMA.Proof_opg_hlg_inf_R1_H2.reach_of_share G _ f h a hf (Sym2.mem_mk_left a c)
      exact h1.trans (ih h g (Sym2.mem_mk_right a c) hg)
  have := hne
  refine ⟨fun f g => ?_⟩
  obtain ⟨a, a', ha⟩ : ∃ a a', (f.1 : Sym2 V) = s(a, a') := by
    induction (f.1 : Sym2 V) using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨b, b', hb⟩ : ∃ b b', (g.1 : Sym2 V) = s(b, b') := by
    induction (g.1 : Sym2 V) using Sym2.ind with
    | h x y => exact ⟨x, y, rfl⟩
  obtain ⟨p⟩ := OMA.Proof_opg_hlg_inf_R1_H2.reach_of_delete G hG D hD a b
  exact hlift a b p f g (by rw [ha]; exact Sym2.mem_mk_left a a')
    (by rw [hb]; exact Sym2.mem_mk_left b b')
