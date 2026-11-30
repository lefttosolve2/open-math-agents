import OMAStatements.S_mo_284804

theorem OMA.solution : type_of% @OMA.S_mo_284804.main := by
  intro n δ hn hδ x c
  have : NeZero n := ⟨hn.ne'⟩
  let u := ZMod.unitOfCoprime δ hδ
  let y := (c - x) * (↑u⁻¹ : ZMod n)
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime δ hδ]
  change x + (c - x) * (↑u⁻¹ : ZMod n) * ↑u = c
  rw [mul_assoc, Units.inv_mul, mul_one]
  abel
