import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3

open scoped Classical

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3.H1 := by
  intro t n ht htn
  have hn : 0 < n := lt_of_lt_of_le ht htn
  let c : Fin n := ⟨0, hn⟩
  let H := ((Finset.univ : Finset (Fin n)).powersetCard t).filter ({c} ⊆ ·)
  have hcard : H.card = (n - 1).choose (t - 1) := by
    simpa [H] using Finset.card_filter_powersetCard_subset ({c} : Finset (Fin n))
      Finset.univ t (by simp) (by simpa using ht)
  have hfree : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, _⟩
    have ha : c ∈ A := (Finset.mem_filter.mp hA).2 (by simp)
    have hb : c ∈ B := (Finset.mem_filter.mp hB).2 (by simp)
    exact Finset.disjoint_left.mp hAB ha hb
  rw [← hcard]
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (b := H)
  have hmem : H ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).powerset.filter
      (fun K ↦ ¬ K.HasRepeatedDisjointUnion) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hfree⟩
  simpa using hmem
