import OMAStatements.S_mo_202096

open OMA.S_mo_202096

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · rw [Matrix.det_fin_three]
      cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
        norm_num [matrix, h0, h1, h2, Fin.ext_iff]
    · intro i
      simp [matrix]
  · intro s i j hij
    simp only [matrix, if_neg hij]
    split <;> norm_num
  · decide +kernel
  · decide +kernel
