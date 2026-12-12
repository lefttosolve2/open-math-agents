import OMAStatements.S_oeis_a263326

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263326.main) := by
  intro h
  have inj := (h 31 1 (by decide) (by decide)).1
  exact (by decide : 5 ≠ 1829) (inj (show 5 ∈ Set.Ioi 0 by decide)
    (show 1829 ∈ Set.Ioi 0 by decide) (congrArg Int.fract (by decide +kernel)))
