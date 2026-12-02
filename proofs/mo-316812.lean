import OMAStatements.S_mo_316812

-- Fermat's infinite descent for x⁴ + y⁴ = z², as proved in Mathlib (`not_fermat_42`).

theorem OMA.solution : type_of% @OMA.S_mo_316812.main := by
  intro x y z hx hy
  exact not_fermat_42 hx hy
