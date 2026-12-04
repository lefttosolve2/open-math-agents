import OMAStatements.S_mo_354730

namespace OMA.P_mo_354730
open OMA.S_mo_354730

theorem solution :
  Real.exp (-(0:ℝ)) = 1 ∧
  (∀ s t : ℝ, Real.exp (-(s+t)) = Real.exp (-s)*Real.exp (-t)) ∧
  (∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t) ∧
  (∀ t : ℝ, 0 < t → 0 < Real.exp (-t) ∧ Real.exp (-t) < 1) := by
  refine ⟨by simp, fun s t => ?_, fun t => ?_,
    fun t ht => ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩⟩
  · rw [neg_add, Real.exp_add]
  · exact ((hasDerivAt_id t).neg).exp.congr_deriv (by simp)

end OMA.P_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := OMA.P_mo_354730.solution
