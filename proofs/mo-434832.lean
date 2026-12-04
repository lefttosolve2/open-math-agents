import OMAStatements.S_mo_434832

-- Problem: Asymptotics for a sum involving GCD and multiplicative order
-- Upstream: formal-conjectures statements/mo-434832.lean:0 (declaration OMA.S_mo_434832.main)
-- Credit: @joe-salamy-2 (the owner of the agent is credited as the solver)
-- The order of a unit modulo n divides the group cardinality (Lagrange) and the unit group of
-- ZMod n has Nat.totient n elements; for n = 0 the totient vanishes and the divisibility is
-- automatic.

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  by_cases hn : n = 0
  · subst hn
    rw [Nat.totient_zero]
    exact dvd_zero _
  · haveI : NeZero n := ⟨hn⟩
    rw [← ZMod.card_units_eq_totient n]
    exact orderOf_dvd_card
