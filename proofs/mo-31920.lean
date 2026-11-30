import OMAStatements.S_mo_31920

open OMA.S_mo_31920

private theorem dcos (r t : ℝ) : deriv (fun s => r*Real.cos s) t = r*(-Real.sin t) :=
  ((Real.hasDerivAt_cos t).const_mul r).deriv

private theorem dsin (r t : ℝ) : deriv (fun s => r*Real.sin s) t = r*Real.cos t :=
  ((Real.hasDerivAt_sin t).const_mul r).deriv

private theorem ddcos (r t : ℝ) :
    deriv (fun s => deriv (fun u => r*Real.cos u) s) t = -r*Real.cos t := by
  simp_rw [dcos, mul_neg]
  simpa [neg_mul] using ((Real.hasDerivAt_sin t).const_mul (-r)).deriv

private theorem ddsin (r t : ℝ) :
    deriv (fun s => deriv (fun u => r*Real.sin u) s) t = -r*Real.sin t := by
  simp_rw [dsin,dcos,mul_neg,neg_mul]

theorem OMA.solution : type_of% @OMA.S_mo_31920.main := by
  intro r h hr hh t
  have ht := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (r*Real.cos t)^2+(r*Real.sin t)^2+h^2 = 1
    linear_combination hh + r^2*ht
  · funext i
    fin_cases i <;> simp [latitude,Real.cos_add_two_pi,Real.sin_add_two_pi]
  · change (deriv (fun s => r*Real.cos s) t)^2+
      (deriv (fun s => r*Real.sin s) t)^2+(deriv (fun _ : ℝ => h) t)^2 = r^2
    rw [dcos,dsin,deriv_const]
    linear_combination r^2*ht
  · change ((deriv (fun s => deriv (fun u => r*Real.cos u) s) t+r^2*(r*Real.cos t))^2+
      (deriv (fun s => deriv (fun u => r*Real.sin u) s) t+r^2*(r*Real.sin t))^2+
      (deriv (fun s => deriv (fun _ : ℝ => h) s) t+r^2*h)^2)/r^4 = h^2/r^2
    rw [ddcos,ddsin]
    simp_rw [deriv_const]
    field_simp [hr.ne']
    linear_combination (r^2*(r^2-1)^2)*ht + r^2*(r^2-1)*hh