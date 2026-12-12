import OMAReductions.R_wpc_evasiveness_conjecture_R1

-- Credit: @dogaozden

open OMA.S_wpc_evasiveness_conjecture in
theorem OMA.R_wpc_evasiveness_conjecture_R1.H1_holds :
    OMA.R_wpc_evasiveness_conjecture_R1.H1 := by
  classical
  intro n P _ hP t ht
  -- Along the path followed by the empty graph, the queried pairs form a set `Q` of size at
  -- most the depth; a single-edge graph on any unqueried pair follows the same path.
  have key : ∀ t : DTree n, ∃ Q : Finset (Sym2 (Fin n)), Q.card ≤ t.depth ∧
      ∀ s : Sym2 (Fin n), s ∉ Q →
        t.eval ⊥ = t.eval (SimpleGraph.fromEdgeSet {s}) := by
    intro t
    induction t with
    | leaf b => exact ⟨∅, by simp, fun s _ => by simp [DTree.eval]⟩
    | node s' l r ihl _ =>
      obtain ⟨Q, hQ, hQe⟩ := ihl
      refine ⟨insert s' Q, ?_, ?_⟩
      · calc (insert s' Q).card ≤ Q.card + 1 := Finset.card_insert_le _ _
          _ ≤ l.depth + 1 := by omega
          _ ≤ (DTree.node s' l r).depth := by simp [DTree.depth]
      · intro s hs
        have hne : s' ≠ s := fun h => hs (h ▸ Finset.mem_insert_self _ _)
        have hsQ : s ∉ Q := fun h => hs (Finset.mem_insert_of_mem h)
        have h1 : s' ∉ (⊥ : SimpleGraph (Fin n)).edgeSet := by simp
        have h2 : s' ∉ (SimpleGraph.fromEdgeSet {s} : SimpleGraph (Fin n)).edgeSet := by
          simp [SimpleGraph.edgeSet_fromEdgeSet, hne]
        simp only [DTree.eval, h1, h2, if_false]
        exact hQe s hsQ
  obtain ⟨Q, hQ, hQe⟩ := key t
  by_contra hlt
  push_neg at hlt
  have hcard : (Finset.univ.filter (fun s : Sym2 (Fin n) => ¬ s.IsDiag)).card = n.choose 2 := by
    rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]
  obtain ⟨s, hs, hsQ⟩ : ∃ s ∈ Finset.univ.filter (fun s : Sym2 (Fin n) => ¬ s.IsDiag), s ∉ Q := by
    by_contra hall
    push_neg at hall
    have := Finset.card_le_card (show Finset.univ.filter (fun s : Sym2 (Fin n) => ¬ s.IsDiag) ⊆ Q from hall)
    omega
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hG : (SimpleGraph.fromEdgeSet {s} : SimpleGraph (Fin n)) ≠ ⊥ := by
    intro h
    have : s ∈ (SimpleGraph.fromEdgeSet {s} : SimpleGraph (Fin n)).edgeSet := by
      simp [SimpleGraph.edgeSet_fromEdgeSet, hs]
    rw [h] at this
    simp at this
  have e := hQe s hsQ
  have hb : t.eval ⊥ = false := by
    cases hv : t.eval ⊥
    · rfl
    · exact absurd rfl ((hP ⊥).1 ((ht ⊥).1 hv))
  have hs1 : t.eval (SimpleGraph.fromEdgeSet {s}) = true := (ht _).2 ((hP _).2 hG)
  rw [← e, hb] at hs1
  exact Bool.false_ne_true hs1
