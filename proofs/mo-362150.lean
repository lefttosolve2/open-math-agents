import OMAStatements.S_mo_362150

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have h1 : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by ext x; simp [abs_le]
  have h2 : {x : ℝ | |2*x| ≤ 1} = Set.Icc (-1/2) (1/2) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [h1, h2, Real.volume_Icc, Real.volume_Icc]
  constructor <;> norm_num
