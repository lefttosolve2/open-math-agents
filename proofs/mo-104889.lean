import OMAStatements.S_mo_104889

open OMA.S_mo_104889

theorem OMA.solution : type_of% @OMA.S_mo_104889.main := by
  intro n
  constructor
  · simp only [Q]
    ring
  · simp only [Q]
    ring
