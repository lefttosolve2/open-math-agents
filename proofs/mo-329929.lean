import OMAStatements.S_mo_329929

open OMA.S_mo_329929

namespace OMA.P_mo_329929
end OMA.P_mo_329929

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M+1)*x, by simp, ?_, ?_⟩
  · intro x y
    refine ⟨?_, ?_, by simp⟩
    · simpa using (hasDerivAt_id x).const_mul (M+1)
    · exact hasDerivAt_const y _
  · rw [intervalIntegral.integral_const, abs_of_nonneg (by linarith : (0:ℝ) ≤ M+1)]
    simp
