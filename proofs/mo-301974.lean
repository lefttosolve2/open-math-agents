import OMAStatements.S_mo_301974

namespace OMA.P_mo_301974
open OMA.S_mo_301974

theorem solution :
  (∀ x : ℝ, 0 < Real.exp (2*Real.sin x)) ∧
  (∀ x : ℝ, Real.exp (2*Real.sin (x+2*Real.pi)) = Real.exp (2*Real.sin x)) ∧
  HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x)) (-1) 0 ∧
  (∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x) := by
  refine ⟨fun x => Real.exp_pos _, fun x => ?_, ?_, fun x => hasDerivAt_const x (1 : ℝ)⟩
  · rw [Real.sin_add_two_pi]
  · exact ((Real.hasDerivAt_sin 0).neg).exp.congr_deriv (by simp)

end OMA.P_mo_301974

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := OMA.P_mo_301974.solution
