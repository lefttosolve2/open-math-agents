import OMAStatements.S_arxiv_1903_03998

open OMA.S_arxiv_1903_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have hnot : e ∉ ordinary.filter (fun e => c e.1 < c e.2) := by
    intro h
    exact he (Finset.mem_filter.mp h).1
  by_cases hs : ∀ e ∈ strict, c e.1 < c e.2
  · by_cases hce : c e.1 < c e.2
    · have hs' : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro e' h'
        rcases Finset.mem_insert.mp h' with h'' | h''
        · rw [h'']
          exact hce
        · exact hs e' h''
      rw [if_pos hs, if_pos hs, if_pos hs', Finset.filter_insert, if_pos hce,
        Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · have hs' : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro h
        exact hce (h e (Finset.mem_insert_self e strict))
      rw [if_pos hs, if_pos hs, if_neg hs', Finset.filter_insert, if_neg hce]
      ring
  · have hs' : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
      intro h
      exact hs (fun e' h' => h e' (Finset.mem_insert_of_mem h'))
    rw [if_neg hs, if_neg hs, if_neg hs']
    ring
