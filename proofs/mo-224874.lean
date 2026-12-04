import OMAStatements.S_mo_224874

-- Problem: Complexity of $\mathsf{gcd}(a,b)\bmod N$
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  exact fun m n => Nat.gcd_rec m n
