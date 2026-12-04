import OMAStatements.S_arxiv_2105_08580

open OMA.S_arxiv_2105_08580

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
    decide
  have h2 : H 2 ![[3, 1], [2, 1, 1]] ![0, 2] = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
    decide
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · intro e he
    rw [h1]
    have n1 : ¬ e ∣ 1 := fun h => by have := Int.le_of_dvd (by norm_num) h; omega
    have n2 : ¬ e ∣ 2 := fun h => by have := Int.le_of_dvd (by norm_num) h; omega
    have n3 : ¬ e ∣ 3 := fun h => by have := Int.le_of_dvd (by norm_num) h; omega
    have m1 : ¬ e ∣ -1 := fun h => n1 (Int.dvd_neg.mp h)
    have m2 : ¬ e ∣ -2 := fun h => n2 (Int.dvd_neg.mp h)
    simp [Multiset.filter_cons, n1, n2, n3, m1, m2]
  · rw [h2]; decide
  · rw [h2]; decide
