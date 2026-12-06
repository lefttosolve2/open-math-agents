import OMAStatements.S_oeis_a216714

open OMA.S_oeis_a216714

theorem OMA.solution : type_of% @OMA.S_oeis_a216714.main := by
  intro n hn
  simp only [a038360, a216714]
  have h : n + 3 - 5 = n - 2 := by omega
  rw [h]
