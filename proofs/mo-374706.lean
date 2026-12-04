import OMAStatements.S_mo_374706

-- Problem: Automorphism groups of the complex numbers, and other fields
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  exact fun f a => Complex.ringHom_eq_id_or_conj_of_continuous a
