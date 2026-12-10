import OMAStatements.S_mo_203989

open OMA.S_mo_203989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203989.main) := by
  intro h
  let A : HomologyClass := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  have hp : 0 < intersection A boundaryClass := by decide
  have hn : ¬ (intersection A boundaryClass > intersection A firstChernDual) := by decide
  exact hn (h A hp)
