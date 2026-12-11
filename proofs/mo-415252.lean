import OMAStatements.S_mo_415252

theorem OMA.solution : type_of% @OMA.S_mo_415252.main := fun t ht _ => by
  rw [show {u : ℝ | u ∈ Set.Icc 0 1 ∧ t ≤ min u (1 - u)} = Set.Icc t (1 - t) by ext; simp; grind, Real.volume_Icc]
  ring_nf
