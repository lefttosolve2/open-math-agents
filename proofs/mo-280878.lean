import OMAStatements.S_mo_280878

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  have h1 : i h = h⁻¹ := by
    have h2 := congrArg (fun x : G => x⁻¹) hh
    simpa using h2.symm
  refine ⟨i.trans (MulAut.conj h⁻¹), fun g => ?_, fun g => ?_⟩
  · rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  · rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_apply,
      inv_inv]
    rw [map_mul, map_mul, map_inv, hi, h1]
    group
