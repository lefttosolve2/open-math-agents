import OMAStatements.S_mo_307750

theorem OMA.solution : type_of% @OMA.S_mo_307750.main := by
  intro y
  refine ⟨by ring, ?_, by simp⟩
  have h1 : deriv (fun x : ℝ => (x + y - 1) ^ 2) = fun x => 2 * (x + y - 1) := by
    funext x
    have := (((hasDerivAt_id' x).add_const y).sub_const 1).pow 2
    rw [show (fun x : ℝ => (x + y - 1) ^ 2) = (fun x => x + y - 1) ^ 2 from rfl, this.deriv]
    push_cast; ring
  rw [h1]
  have := (((hasDerivAt_id' (1 - y)).add_const y).sub_const 1).const_mul 2
  rw [this.deriv]; ring
