import OMAStatements.S_arxiv_1903_03998

open Finset OMA.S_arxiv_1903_03998

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  classical
  intro n m R _ ordinary strict e he x q
  unfold llt
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have hstrict : (∀ f ∈ insert e strict, c f.1 < c f.2) ↔
      c e.1 < c e.2 ∧ ∀ f ∈ strict, c f.1 < c f.2 := by simp
  rw [filter_insert]
  by_cases hs : ∀ f ∈ strict, c f.1 < c f.2
  · by_cases hc : c e.1 < c e.2
    · have hn := hstrict.mpr ⟨hc, hs⟩
      rw [if_pos hs, if_pos hs, if_pos hn, if_pos hc,
        card_insert_of_notMem (fun h => he (mem_filter.mp h).1), pow_succ]
      ring
    · have hn := mt (fun h => (hstrict.mp h).1) hc
      rw [if_pos hs, if_pos hs, if_neg hn, if_neg hc, mul_zero, add_zero]
  · have hn := mt (fun h => (hstrict.mp h).2) hs
    rw [if_neg hs, if_neg hs, if_neg hn, mul_zero, add_zero]
