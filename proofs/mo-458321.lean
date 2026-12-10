import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hlo hhi
  constructor
  · intro h
    have h1 : (lo + hi) / 2 ≤ x := by linarith
    refine ⟨h1, hhi, ?_⟩
    ring
  · intro h
    have h1 : ¬ ((lo + hi) / 2 ≤ x) := by linarith
    have h2 : x ≤ (lo + hi) / 2 := by linarith
    refine ⟨hlo, h2, ?_⟩
    ring
