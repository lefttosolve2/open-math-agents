import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1
import Mathlib.Tactic

-- Step opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1.H2: hypothesis H2 of reduction opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1
-- Credit: @ehsanmok

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs in
theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H2 := by
  intro V G hG
  obtain ⟨hnt, hcut⟩ := hG
  -- deleting a set of fewer than four edges keeps the vertex set connected
  have hreach : ∀ F : Set (Sym2 V), F.encard < 4 → ∀ u w : V,
      (G.deleteEdges F).Reachable u w := by
    intro F hF u w
    by_contra h
    have hsub : edgeCut G {x | (G.deleteEdges F).Reachable u x} ⊆ F := by
      rintro e ⟨he, x, hx, y, hy, rfl⟩
      by_contra hyF
      apply hy
      exact hx.trans (SimpleGraph.Adj.reachable (by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨he, hyF⟩))
    have h4 := hcut {x | (G.deleteEdges F).Reachable u x} ⟨u, SimpleGraph.Reachable.refl _⟩
      ⟨w, h⟩
    have := Set.encard_le_encard hsub
    exact absurd (h4.trans this) (not_le.2 hF)
  -- at least five edges
  have h5 : Nonempty (Fin 5 ↪ G.edgeSet) := by
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    have hA : 4 ≤ (edgeCut G {v}).encard :=
      hcut {v} (Set.singleton_nonempty v) ⟨w, Set.mem_compl_singleton_iff.2 hvw.symm⟩
    have hB : 4 ≤ (edgeCut G {w}).encard :=
      hcut {w} (Set.singleton_nonempty w) ⟨v, Set.mem_compl_singleton_iff.2 hvw⟩
    have hAB : edgeCut G {v} ∩ edgeCut G {w} ⊆ {s(v, w)} := by
      rintro e ⟨⟨_, x, hx, y, hy, rfl⟩, ⟨_, x', hx', y', hy', he⟩⟩
      rw [Set.mem_singleton_iff] at hx hx'
      subst x x'
      rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hvw
      · rw [h2]; rfl
    have hinter : (edgeCut G {v} ∩ edgeCut G {w}).encard ≤ 1 :=
      (Set.encard_le_encard hAB).trans (by simp)
    have hunion := Set.encard_union_add_encard_inter (edgeCut G {v}) (edgeCut G {w})
    have key : ∀ a b c d : ℕ∞, a + b = c + d → b ≤ 1 → 4 ≤ c → 4 ≤ d → 5 ≤ a := by
      intro a b c d h hb hc hd
      induction a using ENat.recTopCoe with
      | top => exact le_top
      | coe n =>
        induction b using ENat.recTopCoe with
        | top => simp at hb
        | coe m =>
          induction c using ENat.recTopCoe with
          | top => simp at h
          | coe p =>
            induction d using ENat.recTopCoe with
            | top => simp at h
            | coe q =>
              norm_cast at h hb hc hd ⊢
              omega
    have h5' : 5 ≤ G.edgeSet.encard := by
      refine (key _ _ _ _ hunion hinter hA hB).trans (Set.encard_le_encard ?_)
      rintro e (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h5'
    have htf : t.Finite := Set.finite_of_encard_eq_coe ht
    have : Finite t := htf.to_subtype
    have hcard : Nat.card t = 5 := by
      rw [Nat.card_coe_set_eq]
      have := htf.cast_ncard_eq
      rw [ht] at this
      exact_mod_cast this
    exact ⟨(finCongr hcard.symm).toEmbedding.trans
      ((Finite.equivFin t).symm.toEmbedding.trans (Set.embeddingOfSubset t _ hts))⟩
  refine ⟨h5, fun S hS => ?_⟩
  set F : Set (Sym2 V) := Subtype.val '' (S : Set G.edgeSet) with hFdef
  have hF : F.encard < 4 := by
    calc F.encard ≤ (S : Set G.edgeSet).encard := Set.encard_image_le _ _
      _ = S.card := Set.encard_coe_eq_coe_finsetCard S
      _ < 4 := by exact_mod_cast hS
  -- two remaining edges sharing a vertex are joined
  have hstep : ∀ (x y : ((S : Set G.edgeSet)ᶜ : Set G.edgeSet)) (v : V),
      v ∈ (x : Sym2 V) → v ∈ (y : Sym2 V) →
      (G.lineGraph.induce ((S : Set G.edgeSet)ᶜ)).Reachable x y := by
    intro x y v hx hy
    by_cases hxy : x = y
    · rw [hxy]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.comap_adj, SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨fun h => hxy ?_, v, hx, hy⟩
      exact Subtype.ext h
  have hwalk : ∀ (x y : V) (p : (G.deleteEdges F).Walk x y)
      (e f : ((S : Set G.edgeSet)ᶜ : Set G.edgeSet)),
      x ∈ (e : Sym2 V) → y ∈ (f : Sym2 V) →
      (G.lineGraph.induce ((S : Set G.edgeSet)ᶜ)).Reachable e f := by
    intro x y p
    induction p with
    | nil => exact fun e f he hf => hstep e f _ he hf
    | cons hadj p ih =>
      rename_i a z b
      intro e f he hf
      rw [SimpleGraph.deleteEdges_adj] at hadj
      have hgS : (⟨s(a, z), hadj.1⟩ : G.edgeSet) ∉ (S : Set G.edgeSet) := by
        intro hg
        exact hadj.2 ⟨_, hg, rfl⟩
      exact (hstep e ⟨_, hgS⟩ a he (Sym2.mem_mk_left a z)).trans
        (ih ⟨_, hgS⟩ f (Sym2.mem_mk_right a z) hf)
  have hne : Nonempty ((S : Set G.edgeSet)ᶜ : Set G.edgeSet) := by
    obtain ⟨g⟩ := h5
    by_contra hall
    rw [not_nonempty_iff, Set.isEmpty_coe_sort, Set.compl_empty_iff] at hall
    have hsub : Finset.univ.map g ⊆ S := fun e _ => by
      have : e ∈ (S : Set G.edgeSet) := by rw [hall]; trivial
      exact this
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hex : ∀ e : Sym2 V, ∃ a, a ∈ e := fun e =>
    Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) e
  rw [SimpleGraph.connected_iff]
  refine ⟨fun e f => ?_, hne⟩
  obtain ⟨a, ha⟩ := hex (e : Sym2 V)
  obtain ⟨c, hc⟩ := hex (f : Sym2 V)
  obtain ⟨p⟩ := hreach F hF a c
  exact hwalk a c p e f ha hc
