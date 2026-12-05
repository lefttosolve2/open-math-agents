import OMAStatements.S_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x
    rw [norm_smul]
    norm_num
    intro h
    constructor <;> intro h2 <;> linarith
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    rw [smul_smul]
    norm_num
  · intro x
    exact O.map_smul (2:ℝ) x