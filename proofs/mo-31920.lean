import OMAStatements.S_mo_31920

open OMA.S_mo_31920 in
theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have e0 : (fun u => latitude r h u 0) = fun u => r * Real.cos u := by
    funext u; simp [latitude]
  have e1 : (fun u => latitude r h u 1) = fun u => r * Real.sin u := by
    funext u; simp [latitude]
  have e2 : (fun u => latitude r h u 2) = fun _ => h := by
    funext u; simp [latitude]
  have d0 : deriv (fun u => latitude r h u 0) = fun s => -(r * Real.sin s) := by
    rw [e0]; funext s; simp
  have d1 : deriv (fun u => latitude r h u 1) = fun s => r * Real.cos s := by
    rw [e1]; funext s; simp
  have d2 : deriv (fun u => latitude r h u 2) = fun _ => 0 := by
    rw [e2]; funext s; simp
  have dd0 : deriv (fun s => deriv (fun u => latitude r h u 0) s) t = -(r * Real.cos t) := by
    simp only [d0]; simp
  have dd1 : deriv (fun s => deriv (fun u => latitude r h u 1) s) t = -(r * Real.sin t) := by
    simp only [d1]; simp
  have dd2 : deriv (fun s => deriv (fun u => latitude r h u 2) s) t = 0 := by
    simp only [d2]; simp
  have hc := Real.cos_sq_add_sin_sq t
  have l0 : latitude r h t 0 = r * Real.cos t := by simp [latitude]
  have l1 : latitude r h t 1 = r * Real.sin t := by simp [latitude]
  have l2 : latitude r h t 2 = h := by simp [latitude]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sqNorm, l0, l1, l2]
    linear_combination r ^ 2 * hc + hh
  · funext i
    fin_cases i <;> simp [latitude, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [sqNorm, d0, d1, d2]
    linear_combination r ^ 2 * hc
  · simp only [sqNorm, tangentAcceleration, dd0, dd1, dd2, l0, l1, l2]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (r ^ 4 * (r ^ 2 - 1) ^ 2) * hc + (r ^ 4 * (r ^ 2 - 1)) * hh
