import OMAStatements.S_mo_434486

theorem OMA.solution : type_of% @OMA.S_mo_434486.main := by
  intro f hf hf' h2
  refine convexOn_of_deriv2_nonneg convex_univ hf.continuous.continuousOn
    (fun x _ => (hf x).differentiableWithinAt) (fun x _ => (hf' x).differentiableWithinAt) ?_
  intro x _
  exact h2 x
