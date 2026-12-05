import OMAStatements.S_mo_181034

-- Problem: mo-181034
-- Upstream: formal-conjectures statements/mo-181034.lean (declaration OMA.S_mo_181034.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The order of g is the size of a finite cyclic subgroup, so it is at most M and divides M!.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hcard g
  have hfo := hfin g
  have hle : orderOf g ≤ M := by
    have h := hcard (Subgroup.zpowers g) (finite_zpowers.mpr hfo)
    rwa [Nat.card_zpowers] at h
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hfo.orderOf_pos hle)
