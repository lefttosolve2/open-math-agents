import OMAStatements.S_mo_388982

theorem OMA.solution : type_of% @OMA.S_mo_388982.main := by
  intro M m x hM h
  have hsq : (x : ZMod 8) ^ 2 = (m : ZMod 8) ^ 2 + 2 := by
    simpa using (ZMod.natCast_eq_natCast_iff (x ^ 2) (m ^ 2 + 2) 8).mpr
      (Nat.ModEq.of_dvd hM h)
  exact (by decide : ∀ a b : ZMod 8, a ^ 2 ≠ b ^ 2 + 2) _ _ hsq
