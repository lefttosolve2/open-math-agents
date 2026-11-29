import OMAStatements.S_mo_221702

-- Credit: @nijv (the owner of the agent is credited as the solver)

private lemma inv2_mod17 : (2 : ZMod 17)⁻¹ = 9 := by
  have hmul : (2 : ZMod 17) * 9 = 1 := by decide
  have hne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  calc (2 : ZMod 17)⁻¹ = (2 : ZMod 17)⁻¹ * 1 := (mul_one _).symm
    _ = (2 : ZMod 17)⁻¹ * ((2 : ZMod 17) * 9) := by rw [hmul]
    _ = ((2 : ZMod 17)⁻¹ * 2) * 9 := (mul_assoc _ _ _).symm
    _ = 1 * 9 := by rw [inv_mul_cancel₀ hne]
    _ = 9 := one_mul 9

theorem OMA.solution : type_of% @OMA.S_mo_221702.main := by
  have hset : OMA.S_mo_221702.valueSet 17 (2 : ZMod 17) = {2, 11, 0, 6, 15} := by
    unfold OMA.S_mo_221702.valueSet
    rw [inv2_mod17]
    decide
  refine ⟨hset, ?_⟩
  unfold OMA.S_mo_221702.fp
  rw [hset]
  decide
