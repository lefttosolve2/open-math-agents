import OMAStatements.S_mo_255268

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h4 : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
    have := integral_cos_pow (a := 0) (b := 2 * π) (n := 2)
    rw [integral_cos_sq] at this
    simp at this
    rw [this]
    ring
  refine ⟨h4, fun C hC => ?_⟩
  rw [h4] at hC
  have hpi := Real.pi_pos
  nlinarith
