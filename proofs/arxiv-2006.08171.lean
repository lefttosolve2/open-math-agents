import OMAStatements.S_arxiv_2006_08171

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08171.main := by
  intro E _ _ a z N hN
  have part1 : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc 1 i, ∑ k ∈ Finset.Icc 1 j, a j k • z k =
        ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← Finset.sum_finset_product ((Finset.Icc 1 i ×ˢ Finset.Icc 1 i).filter
        (fun p => p.2 ≤ p.1)) _ _ (by intro p; simp only [Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]; omega)
        (f := fun p => a p.1 p.2 • z p.2)]
    rw [← Finset.sum_finset_product ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
        (fun p => p.2 ≤ i + 1 - p.1)) _ _ (by intro p; simp only [Finset.mem_filter,
          Finset.mem_product, Finset.mem_Icc]; omega)
        (f := fun p => a (p.1 + p.2 - 1) p.2 • z p.2)]
    symm
    refine Finset.sum_nbij' (fun p => (p.1 + p.2 - 1, p.2)) (fun p => (p.1 - p.2 + 1, p.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      ext <;> simp <;> omega
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hp
      ext <;> simp <;> omega
    · intro p _
      rfl
  refine ⟨part1, ?_⟩
  refine Finset.sup_le (fun i hi => ?_)
  rw [part1 i hi]
  refine (nnnorm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  exact Finset.le_sup (f := fun i => ‖∑ k ∈ Finset.Icc 1 (i + 1 - n), a (n + k - 1) k • z k‖₊) hi
