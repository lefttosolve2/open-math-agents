import OMAStatements.S_mo_202096

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨fun s => ⟨?_, fun i => by simp [OMA.S_mo_202096.matrix]⟩, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [OMA.S_mo_202096.matrix]
    revert s
    decide +kernel
  · intro s i j hij
    simp only [OMA.S_mo_202096.matrix]
    split_ifs <;> first | exact absurd ‹i = j› hij | norm_num
  · decide +kernel
  · decide +kernel
