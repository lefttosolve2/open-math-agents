import OMAStatements.S_arxiv_1903_03998

open OMA.S_arxiv_1903_03998 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  classical
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hS : ∀ f ∈ strict, c f.1 < c f.2
  · by_cases hce : c e.1 < c e.2
    · have hS' : ∀ f ∈ insert e strict, c f.1 < c f.2 := by
        intro f hf
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact hce
        · exact hS f hf
      have hnot : e ∉ ordinary.filter (fun f => c f.1 < c f.2) := by
        simp [he]
      rw [if_pos hS, if_pos hS, if_pos hS', Finset.filter_insert, if_pos hce,
        Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · have hS' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 :=
        fun h => hce (h e (Finset.mem_insert_self _ _))
      rw [if_pos hS, if_pos hS, if_neg hS', Finset.filter_insert, if_neg hce]
      ring
  · have hS' : ¬ ∀ f ∈ insert e strict, c f.1 < c f.2 :=
      fun h => hS (fun f hf => h f (Finset.mem_insert_of_mem hf))
    rw [if_neg hS, if_neg hS, if_neg hS']
    ring
