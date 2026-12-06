import OMAStatements.S_arxiv_2105_08580

open OMA.S_arxiv_2105_08580

namespace OMA.P_arxiv_2105_08580

/-- No integer e > 3 divides a nonzero element of {−2, −1, 1, 2, 3}. -/
lemma no_div (e : ℤ) (he : 3 < e) (h : ℤ)
    (hh : h ∈ ({-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} : Multiset ℤ)) : ¬ e ∣ h := by
  rintro ⟨k, rfl⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hh
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : e * k ≤ -e := by nlinarith
    omega
  · subst hk; simp at hh
  · have : e ≤ e * k := by nlinarith
    omega

end OMA.P_arxiv_2105_08580

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  have h1 : H 3 ![[2], [1], [1, 1]] ![0, 1, 2] =
      {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
    decide +kernel
  have h2 : H 2 ![[3, 1], [2, 1, 1]] ![0, 2] =
      {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
    decide +kernel
  refine ⟨h1, ?_, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [h1]; decide
  · rw [h1]; decide
  · rw [h1]; decide
  · intro e he
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro h hh
    exact OMA.P_arxiv_2105_08580.no_div e he h (h1 ▸ hh)
  · rw [h2]; decide
  · rw [h2]; decide
