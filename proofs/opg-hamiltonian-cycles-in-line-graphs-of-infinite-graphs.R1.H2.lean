import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

/-- With at most four edges, every singleton cut would contain every edge. -/
private theorem fiveEdges {V : Type} {G : SimpleGraph V} (h : IsFourEdgeConnected G) :
    5 ≤ G.edgeSet.encard := by
  let := h.1
  have cut (v : V) : 4 ≤ (edgeCut G {v}).encard := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact h.2 {v} ⟨v, by simp⟩ ⟨w, by simpa using hw⟩
  by_contra! hsmall
  have hle : G.edgeSet.encard ≤ 4 :=
    (ENat.lt_add_one_iff (by decide : (4 : ℕ∞) ≠ ⊤)).mp hsmall
  have hf : G.edgeSet.Finite := Set.finite_of_encard_le_coe (k := 4) hle
  have subset (v : V) : edgeCut G {v} ⊆ G.edgeSet := fun _ he => he.1
  have cut_eq (v : V) : edgeCut G {v} = G.edgeSet :=
    hf.eq_of_subset_of_encard_le' (subset v) (hle.trans (cut v))
  have contains (v : V) {e : Sym2 V} (he : e ∈ G.edgeSet) : v ∈ e := by
    rw [← cut_eq v] at he
    obtain ⟨x, hx, y, _, hxy⟩ := he.2
    rw [hxy, Set.mem_singleton_iff.mp hx]
    exact Sym2.mem_mk_left _ _
  obtain ⟨v, w, hvw⟩ := exists_pair_ne V
  have only_edge : G.edgeSet ⊆ {s(v, w)} := fun _ he =>
    Set.mem_singleton_iff.mpr ((Sym2.mem_and_mem_iff hvw).mp ⟨contains v he, contains w he⟩)
  have hupper : G.edgeSet.encard ≤ 1 := by simpa using Set.encard_le_encard only_edge
  exact (by decide : ¬ (4 : ℕ∞) ≤ 1) ((cut v).trans ((Set.encard_le_encard (subset v)).trans hupper))

theorem OMA.solution :
    OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1.H2 := by
  classical
  intro V G h
  have card : (5 : ℕ∞) ≤ ENat.card G.edgeSet := fiveEdges h
  obtain ⟨f, _⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (∅ : Set G.edgeSet)) (n := 5) (by simpa using card)
  refine ⟨⟨f⟩, fun S hS => ?_⟩
  let W : Set G.edgeSet := (S : Set G.edgeSet)ᶜ
  let L := G.lineGraph.induce W
  have size : ((S : Set G.edgeSet).ncard : ℕ∞) + 1 ≤ ENat.card G.edgeSet := by
    refine le_trans ?_ card
    have hs : S.card + 1 ≤ 5 := by omega
    exact_mod_cast (show (S : Set G.edgeSet).ncard + 1 ≤ 5 by simpa using hs)
  obtain ⟨w, hw⟩ := Fin.Embedding.exists_embedding_disjoint_range_of_add_le_ENat_card
    (s := (S : Set G.edgeSet)) (n := 1) size
  let e₀ : W := ⟨w 0, fun he => Set.disjoint_left.mp hw he ⟨0, rfl⟩⟩
  change L.Connected
  let _ : Nonempty W := ⟨e₀⟩
  refine ⟨?_⟩
  have touch {a b : W} {v : V} (ha : v ∈ a.val.val) (hb : v ∈ b.val.val) :
      L.Reachable a b := by
    by_cases hEq : a = b
    · subst b
      exact SimpleGraph.Reachable.refl _
    exact SimpleGraph.Adj.reachable
      (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun h => hEq (Subtype.ext h), v, ha, hb⟩ :
        L.Adj a b)
  intro a b
  by_contra hn
  -- A surviving edge that touches this component belongs to it.
  let side : Set V := {x | ∃ e : W, L.Reachable a e ∧ x ∈ e.val.val}
  have leftSide : side.Nonempty :=
    ⟨a.val.val.out.1, a, SimpleGraph.Reachable.refl _, Sym2.out_fst_mem _⟩
  have rightSide : sideᶜ.Nonempty := by
    refine ⟨b.val.val.out.1, ?_⟩
    rintro ⟨e, hre, he⟩
    exact hn (hre.trans (touch he (Sym2.out_fst_mem _)))
  let deleted : Set (Sym2 V) := Subtype.val '' (S : Set G.edgeSet)
  have subset : edgeCut G side ⊆ deleted := by
    rintro _ ⟨heG, x, hx, y, hy, rfl⟩
    by_contra hnDeleted
    let e : G.edgeSet := ⟨s(x, y), heG⟩
    let e' : W := ⟨e, fun hmem => hnDeleted ⟨e, hmem, rfl⟩⟩
    obtain ⟨d, hReach, hdx⟩ := hx
    exact hy ⟨e', hReach.trans (touch hdx (Sym2.mem_mk_left _ _)), Sym2.mem_mk_right _ _⟩
  have bound : (edgeCut G side).encard ≤ (S.card : ℕ∞) := by
    exact (Set.encard_le_encard subset).trans (by simpa [deleted] using
      (Set.encard_image_le Subtype.val (S : Set G.edgeSet)))
  have contra : (4 : ℕ∞) ≤ (S.card : ℕ∞) := (h.2 side leftSide rightSide).trans bound
  exact (not_le_of_gt hS) (by exact_mod_cast contra)
