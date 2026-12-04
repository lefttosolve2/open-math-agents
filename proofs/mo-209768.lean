import OMAStatements.S_mo_209768

namespace OMA.P_mo_209768

open OMA.S_mo_209768

theorem solution : ∀ a b : ℝ,
    (∀ x : ℝ, deriv (deriv (fun t : ℝ => a * t + b)) x /
      (1 + (deriv (fun t : ℝ => a * t + b) x) ^ 2) ^ (3 / 2 : ℝ) = 0) ∧
    (∀ s : ℝ, ∃! x : ℝ,
      (∫ t in (0 : ℝ)..x, Real.sqrt (1 + (deriv (fun u : ℝ => a * u + b) t) ^ 2)) = s) := by
  intro a b
  have hd1 : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    ext t
    have h : HasDerivAt (fun u : ℝ => a * u + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    exact h.deriv
  constructor
  · intro x
    rw [hd1]
    simp
  · intro s
    simp_rw [hd1]
    have hpos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨s / Real.sqrt (1 + a ^ 2), ?_, ?_⟩
    · dsimp only
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
    · intro x hx
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hx
      rw [eq_div_iff hpos.ne']
      exact hx

end OMA.P_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := OMA.P_mo_209768.solution
