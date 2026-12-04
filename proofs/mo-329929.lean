import OMAStatements.S_mo_329929

namespace OMA.P_mo_329929

open OMA.S_mo_329929

theorem solution : ∀ M : ℝ, 0 ≤ M → ∃ p : ℝ → ℝ → ℝ,
    p 0 0 = 0 ∧
    (∀ x y, HasDerivAt (fun z => p z y) (M+1) x ∧
      HasDerivAt (fun z => p x z) 0 y ∧ (0 : ℝ)*(M+1) = 0) ∧
    (∫ _ in (0 : ℝ)..1, |M+1|) > M := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, by simp, fun x y => ?_, ?_⟩
  · refine ⟨?_, hasDerivAt_const y ((M + 1) * x), by ring⟩
    simpa using (hasDerivAt_id x).const_mul (M + 1)
  · rw [intervalIntegral.integral_const, sub_zero, one_smul, abs_of_pos (by linarith)]
    linarith

end OMA.P_mo_329929

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := OMA.P_mo_329929.solution
