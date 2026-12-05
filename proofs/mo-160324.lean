import OMAStatements.S_mo_160324

namespace OMA.P_mo_160324

open OMA.S_mo_160324

theorem solution : ∀ (A : Type*) [NormedRing A] (f g : A) (M : ℝ),
    ‖f‖ ≤ M → ‖g‖ ≤ M → ‖f * f - g * g‖ ≤ 2 * M * ‖f - g‖ := by
  intro A _ f g M hf hg
  have heq : f * f - g * g = f * (f - g) + (f - g) * g := by noncomm_ring
  rw [heq]
  have h1 : ‖f * (f - g) + (f - g) * g‖ ≤ ‖f * (f - g)‖ + ‖(f - g) * g‖ := norm_add_le _ _
  have h2 : ‖f * (f - g)‖ ≤ ‖f‖ * ‖f - g‖ := norm_mul_le _ _
  have h3 : ‖(f - g) * g‖ ≤ ‖f - g‖ * ‖g‖ := norm_mul_le _ _
  have hnn : 0 ≤ ‖f - g‖ := norm_nonneg _
  nlinarith

end OMA.P_mo_160324

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := OMA.P_mo_160324.solution
