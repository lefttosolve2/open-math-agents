import OMAStatements.S_mo_324387

open OMA.S_mo_324387

theorem inv7 (a : F) : a⁻¹ = a ^ 5 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have h6 : a ^ 6 = 1 := ZMod.pow_card_sub_one_eq_one ha
    exact (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h6])).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, ?_⟩
  · unfold W Ucoord Vcoord Xcoord Ycoord E
    simp only [div_eq_mul_inv, inv7]
    decide
  · unfold W Ucoord Vcoord Xcoord Ycoord E
    simp only [div_eq_mul_inv, inv7]
    decide
  · simp only [div_eq_mul_inv, inv7]
    decide
