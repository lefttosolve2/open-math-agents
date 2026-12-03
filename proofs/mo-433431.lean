import OMAStatements.S_mo_433431

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · intro a b h
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  · exact ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  · intro h
    have he : (2 : ZMod 2) * 0 = 2 * 1 := by decide
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    exact hne (h he)
