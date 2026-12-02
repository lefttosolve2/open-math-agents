import OMAStatements.S_mo_390480

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hndvd n
  unfold OMA.S_mo_390480.a
  haveI : Fact p.Prime := ⟨hp⟩
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff g p).mp h)
  have hmod : g ^ (n + (p - 1)) % p = g ^ n % p := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [pow_add, ZMod.pow_card_sub_one_eq_one hg0, mul_one]
  rw [hmod]
