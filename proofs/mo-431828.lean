import OMAStatements.S_mo_431828
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := by linarith
  have hd : 0 < 1 + t*κ := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun t => 1 + t*κ) κ t :=
      (((hasDerivAt_id t).mul_const κ).const_add 1).congr_deriv (by simp)
    exact ((hasDerivAt_const t κ).div h1 hd.ne').congr_deriv (by simp only [OMA.S_mo_431828.parallel]; field_simp <;> ring)
  · simp only [OMA.S_mo_431828.parallel]
    rw [show (t + 1/ε)⁻¹ = ε/(1+t*ε) by field_simp <;> ring]
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_le_mul_of_nonneg_left hεκ ht]
