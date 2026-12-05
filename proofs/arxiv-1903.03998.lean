import OMAStatements.S_arxiv_1903_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hs : ∀ e ∈ strict, c e.1 < c e.2
  · by_cases hc : c e.1 < c e.2
    · have h1 : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | h
        · exact hc
        · exact hs e' h
      rw [if_pos hs, if_pos hs, if_pos h1, Finset.filter_insert, if_pos hc,
        Finset.card_insert_of_notMem (by simp [he])]
      ring
    · have h1 : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro h
        exact hc (h e (Finset.mem_insert_self _ _))
      rw [if_pos hs, if_pos hs, if_neg h1, Finset.filter_insert, if_neg hc]
      simp
  · have h1 : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
      intro h
      exact hs (fun e' he' => h e' (Finset.mem_insert_of_mem he'))
    rw [if_neg hs, if_neg hs, if_neg h1]
    simp
