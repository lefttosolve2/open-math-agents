import OMAStatements.S_mo_362150

-- Problem: mo-362150
-- Upstream: formal-conjectures statements/mo-362150.lean (declaration OMA.S_mo_362150.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The sets are Icc (-1) 1 and Icc (-1/2) (1/2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  constructor
  · have e : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by
      ext x
      simp [abs_le]
    rw [e, Real.volume_Icc]
    norm_num
  · have e : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-1 / 2) (1 / 2) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [e, Real.volume_Icc]
    norm_num
