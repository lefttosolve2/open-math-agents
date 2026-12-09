import OMAStatements.S_oeis_a394981

open OMA.S_oeis_a394981

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394981.main) := by
  intro h
  have h1 : count 2 = 4 * count 1 := h 1 le_rfl rfl
  have hval : count 2 ≠ 4 * count 1 := by decide
  exact hval h1
