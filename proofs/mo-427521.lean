import OMAStatements.S_mo_427521

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro k n
  calc
    (∫ x in (0:ℝ)..1, (x+k)^n) = ∫ x in k..k+1, x^n := by
      simpa [add_comm] using (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) (fun x : ℝ => x^n) k)
    _ = ((k+1)^(n+1)-k^(n+1))/(n+1) := by
      simpa using (intervalIntegral.integral_pow (a := k) (b := k+1) (n := n))