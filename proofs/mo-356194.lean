import OMAStatements.S_mo_356194

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨M⟩
    letI : Module R ℤ := M
    have hs (r : R) (z : ℤ) : r • z = z * (r • (1 : ℤ)) := by
      have hh := map_zsmul (DistribSMul.toAddMonoidHom ℤ r) 1 z
      simpa [zsmul_eq_mul] using hh
    refine ⟨{ toFun := fun r => r • (1 : ℤ)
              map_zero' := zero_smul R _
              map_one' := one_smul R _
              map_add' := fun a b => add_smul a b _
              map_mul' := fun a b => ?_ }⟩
    rw [mul_smul, hs, mul_comm]
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
