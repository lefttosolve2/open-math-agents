import OMAStatements.S_mo_333608

open SimpleGraph

namespace OMA.PrismThree

private abbrev Vertex := Fin 3 ⊕ Fin 3

private def rung (i : Fin 3) : Sym2 Vertex := s(Sum.inl i, Sum.inr i)

private def rungs : Set (Sym2 Vertex) := {e | ∃ i : Fin 3, e = rung i}

private def prism : SimpleGraph Vertex :=
  ((cycleGraph 3).sum (cycleGraph 3)) ⊔ fromEdgeSet rungs

private theorem rung_mem (i : Fin 3) : rung i ∈ rungs := ⟨i, rfl⟩

private theorem rung_mem_prism (i : Fin 3) : rung i ∈ prism.edgeSet := by
  change s(Sum.inl i, Sum.inr i) ∈ prism.edgeSet
  rw [mem_edgeSet, prism, sup_adj, fromEdgeSet_adj]
  exact Or.inr ⟨rung_mem i, by simp⟩

private theorem cross_is_rung {i j : Fin 3}
    (h : prism.Adj (Sum.inl i) (Sum.inr j)) : j = i := by
  rw [prism, sup_adj, fromEdgeSet_adj] at h
  rcases h with hl | ⟨hr, _⟩
  · simp [SimpleGraph.sum] at hl
  · obtain ⟨k, hk⟩ := hr
    change s(Sum.inl i, Sum.inr j) = s(Sum.inl k, Sum.inr k) at hk
    rcases Sym2.eq_iff.mp hk with ⟨hi, hj⟩ | ⟨hi, _⟩
    · exact (Sum.inr.inj hj).trans (Sum.inl.inj hi).symm
    · cases hi

private theorem no_triangle_partners :
    ∀ a b c : Fin 3, a ≠ 0 → b ≠ 1 → c ≠ 2 →
      (a = 1 ↔ b = 0) → (a = 2 ↔ c = 0) → (b = 2 ↔ c = 1) → False := by
  decide

private theorem matching_uses_rung (M : prism.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ i : Fin 3, rung i ∈ M.edgeSet := by
  classical
  by_contra h
  have hpartner : ∀ i : Fin 3, ∃ j : Fin 3, M.Adj (Sum.inl i) (Sum.inl j) := by
    intro i
    obtain ⟨v, hv, _⟩ := Subgraph.isPerfectMatching_iff.mp hM (Sum.inl i)
    cases v with
    | inl j => exact ⟨j, hv⟩
    | inr j =>
      have hj := cross_is_rung (M.adj_sub hv)
      subst j
      exact (h ⟨i, Subgraph.mem_edgeSet.mpr hv⟩).elim
  choose partner hAdj using hpartner
  have hne (i : Fin 3) : partner i ≠ i := by
    intro hi
    have hloop := M.adj_sub (hAdj i)
    rw [hi] at hloop
    exact (prism.ne_of_adj hloop) rfl
  have hback (i j : Fin 3) (hij : partner i = j) : partner j = i := by
    have hijAdj := hAdj i
    rw [hij] at hijAdj
    obtain ⟨v, _, hv⟩ := Subgraph.isPerfectMatching_iff.mp hM (Sum.inl j)
    exact Sum.inl.inj ((hv _ (hAdj j)).trans (hv _ hijAdj.symm).symm)
  exact no_triangle_partners (partner 0) (partner 1) (partner 2)
    (hne 0) (hne 1) (hne 2)
    ⟨hback 0 1, hback 1 0⟩ ⟨hback 0 2, hback 2 0⟩ ⟨hback 1 2, hback 2 1⟩

private theorem no_cover
    (M : Fin 6 → prism.Subgraph)
    (hM : ∀ k, (M k).IsPerfectMatching)
    (h0 : (M 0).edgeSet = rungs)
    (hcount : ∀ e ∈ prism.edgeSet, {k : Fin 6 | e ∈ (M k).edgeSet}.ncard = 2) :
    False := by
  classical
  have hchoose (i : Fin 5) : ∃ j : Fin 3, rung j ∈ (M i.succ).edgeSet :=
    matching_uses_rung (M i.succ) (hM i.succ)
  choose selected hselected using hchoose
  have hinj : Function.Injective selected := by
    intro i j hij
    by_contra hne
    have hs : i.succ ≠ j.succ := fun hs => hne (Fin.succ_injective _ hs)
    let S : Set (Fin 6) := {k | rung (selected i) ∈ (M k).edgeSet}
    have hS : S.ncard = 2 := hcount _ (rung_mem_prism _)
    have hzero : (0 : Fin 6) ∉ ({i.succ, j.succ} : Set (Fin 6)) := by
      simp [Ne.symm (Fin.succ_ne_zero i), Ne.symm (Fin.succ_ne_zero j)]
    have hsub : ({0, i.succ, j.succ} : Set (Fin 6)) ⊆ S := by
      rintro k (rfl | rfl | rfl)
      · change rung (selected i) ∈ (M 0).edgeSet
        rw [h0]
        exact rung_mem (selected i)
      · exact hselected i
      · change rung (selected i) ∈ (M j.succ).edgeSet
        rw [hij]
        exact hselected j
    have hthree : ({0, i.succ, j.succ} : Set (Fin 6)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hzero ((Set.finite_singleton j.succ).insert i.succ),
        Set.ncard_pair hs]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    omega
  have hle : 5 ≤ 3 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective selected hinj
  omega

theorem no_extension :
    ¬ ∃ M : Fin 6 → prism.Subgraph,
      (∀ i, (M i).IsPerfectMatching) ∧
      (M 0).edgeSet = rungs ∧
      ∀ e ∈ prism.edgeSet, {i : Fin 6 | e ∈ (M i).edgeSet}.ncard = 2 := by
  rintro ⟨M, hM, h0, hcount⟩
  exact no_cover M hM h0 hcount

end OMA.PrismThree

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333608.main) := by
  intro h
  exact OMA.PrismThree.no_extension (h 3 le_rfl (Equiv.refl (Fin 3)))
