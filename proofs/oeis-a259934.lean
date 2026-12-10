import OMAStatements.S_oeis_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a _ hrec k hap
  have h1 := hrec (k + 1) (by omega)
  have h2 := hrec (k + 2) (by omega)
  simp only [Nat.add_sub_cancel] at h1 h2
  have e2 : k + 2 - 1 = k + 1 := by omega
  rw [e2] at h2
  have hd : OMA.S_oeis_a259934.d (a (k + 2)) = OMA.S_oeis_a259934.d (a (k + 1)) := by omega
  have ha : a (k + 2) = a (k + 1) + OMA.S_oeis_a259934.d (a (k + 1)) := by omega
  rw [← ha, hd]
