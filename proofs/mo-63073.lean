import OMAStatements.S_mo_63073
theorem OMA.solution : type_of% @OMA.S_mo_63073.main := fun n P Q hPQ =>
  iSup_mono fun x => iInf_mono fun y => EReal.coe_le_coe_iff.2 <| Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPQ i j) (x.2.1 i)) (y.2.1 j)
