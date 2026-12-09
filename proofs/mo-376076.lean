import OMAStatements.S_mo_376076

open OMA.S_mo_376076


theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, (fun _ => 1), (fun _ => 0), rfl, ?_, rfl, rfl⟩
  intro x
  constructor
  · simpa using hasDerivAt_const (x := x) (c := (1 : ℝ))
  · have h : -(-c) * (1 : ℝ) - c * 1 = 0 := by ring
    simpa [h] using hasDerivAt_const (x := x) (c := (0 : ℝ))
