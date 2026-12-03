import OMAStatements.S_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨fun x y => ?_, fun x y hx0 hx1 hy0 hy1 => ?_, ?_⟩
  · simp only [f]
    ring_nf
  · simp only [f]
    rw [max_eq_right (by linarith)]
    norm_num
  · simp only [f]
    norm_num
