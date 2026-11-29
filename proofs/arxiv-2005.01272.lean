import OMAStatements.S_arxiv_2005_01272

open OMA.S_arxiv_2005_01272

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2005_01272.main) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, congruence, _⟩ := h 2
  have measured : rankDifference 1 5 12 + 2 * rankDifference 2 5 12 = -6 := by decide
  have bad := congruence 2 (Or.inr rfl)
  change (5 : ℤ) ∣ rankDifference 1 5 12 + 2 * rankDifference 2 5 12 at bad
  rw [measured] at bad
  exact (by decide : ¬ (5 : ℤ) ∣ -6) bad
