import OMAStatements.S_mo_280912

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨by norm_num [OMA.S_mo_280912.p], ?_⟩
    unfold OMA.S_mo_280912.q; split_ifs <;> norm_num
  · simp [OMA.S_mo_280912.p, Fin.sum_univ_two]; norm_num
  · simp [OMA.S_mo_280912.q, Fin.sum_univ_two]; norm_num
  · simp [OMA.S_mo_280912.p, OMA.S_mo_280912.q, OMA.S_mo_280912.pm, OMA.S_mo_280912.qm,
      Fin.sum_univ_two]
    norm_num
  · simp [OMA.S_mo_280912.p, OMA.S_mo_280912.q, Fin.sum_univ_two]
    norm_num [abs_of_pos, abs_of_neg]
