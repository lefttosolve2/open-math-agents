import OMAStatements.S_mo_414165

open OMA.S_mo_414165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414165.main) := by
  intro h
  have hp : IsPartition [1] := by simp [IsPartition]
  have hne : leftCoeff [1] 3 ≠ rightCoeff [1] 3 := by decide +kernel
  exact hne (h [1] hp 3)
