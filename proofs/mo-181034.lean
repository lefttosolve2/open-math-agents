import OMAStatements.S_mo_181034

-- Problem: mo-181034
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hbound g
  have h1 : orderOf g ≤ M := by
    have := hbound (Subgroup.zpowers g) (finite_zpowers.2 (hfin g))
    rwa [Nat.card_zpowers] at this
  have h2 : 0 < orderOf g := (hfin g).orderOf_pos
  exact orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial h2 h1)
