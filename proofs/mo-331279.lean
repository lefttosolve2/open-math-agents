import OMAStatements.S_mo_331279

-- Problem: MO 331279, the determinant formula for the number of lattice paths below a given path,
-- for the finitely many cases 1 ≤ k ≤ 4, a ≤ 3.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)
-- A finite computation.

open OMA.S_mo_331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  decide +kernel
