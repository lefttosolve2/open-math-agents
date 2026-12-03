import OMAStatements.S_mo_424176

namespace OMA.P_mo_424176
open OMA.S_mo_424176

theorem solution : ∀ c : ℝ, 1 < c →
    (∀ x : ℝ,
      HasDerivAt Real.sin (Real.cos x) x ∧
      HasDerivAt Real.cos (-Real.sin x) x ∧
      0 < (c + Real.sin x) * Real.exp (-Real.sin x) ∧
      -Real.sin x = c - ((c + Real.sin x) * Real.exp (-Real.sin x)) * Real.exp (Real.sin x)) ∧
    Function.Periodic Real.sin (2 * Real.pi) := by
  intro c hc
  refine ⟨fun x => ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_, ?_⟩, Real.sin_periodic⟩
  · have h1 : 0 < c + Real.sin x := by linarith [Real.neg_one_le_sin x]
    exact mul_pos h1 (Real.exp_pos _)
  · rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    ring

end OMA.P_mo_424176

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := OMA.P_mo_424176.solution
