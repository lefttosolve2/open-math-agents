import OMAStatements.S_mo_259261

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  constructor
  · intro h
    letI := h
    letI := T.adj.isRightAdjoint
    change (T.free ⋙ T.forget).IsRightAdjoint
    infer_instance
  · intro hc h
    letI := hc
    letI : (T.free ⋙ T.forget).IsRightAdjoint := h
    exact isRightAdjoint_triangle_lift_monadic T.forget
