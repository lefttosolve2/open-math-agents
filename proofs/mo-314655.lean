import OMAStatements.S_mo_314655

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ hU n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, Finset.prod_range_succ, add_assoc]
    congr 1
    have hstep := hU (x - (n : ℝ) * α)
    have hshift : x - (n : ℝ) * α - α = x - ((n + 1 : ℕ) : ℝ) * α := by
      push_cast; ring
    rw [hshift] at hstep
    rw [hstep, mul_add]
    ring
