import OMAStatements.S_mo_377374

open OMA.S_mo_377374

theorem OMA.solution : type_of% @OMA.S_mo_377374.main := by
  intro K inst A F hd hF
  have h00 : F 0 0 ≠ 0 := by
    intro hz
    apply hd
    simp [Matrix.det_fin_two, hz, hF]
  have hmul : (A * F) 1 0 = A 1 0 * F 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hF]
  constructor
  · rintro ⟨V, hv, he⟩
    have ht := congrArg (fun M : Mat K => M 1 0) he
    change V 1 0 + (A * F) 1 0 = 0 at ht
    rw [hv, zero_add, hmul] at ht
    exact (mul_eq_zero.mp ht).resolve_right h00
  · intro ha
    refine ⟨-(A * F), ?_, neg_add_cancel _⟩
    change -((A * F) 1 0) = 0
    simp [hmul, ha]
