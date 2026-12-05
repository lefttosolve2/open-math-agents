import OMAStatements.S_mo_286840
open OMA.S_mo_286840
namespace OMAAux_S_mo_286840

theorem main_aux : ∀ p a₁ a₂ b₁ b₂ : ℝ, 0 < p → p < 1 →
    Real.rpow p (a₁-1) * Real.rpow (1-p) (b₁-1) *
      (Real.rpow (1-p) (a₂-1) * Real.rpow p (b₂-1)) =
    Real.rpow p (a₁+b₂-2) * Real.rpow (1-p) (b₁+a₂-2)  := by
  intro p a1 a2 b1 b2 hp hp1
  have h1 : 0 < 1 - p := by linarith
  simp only [Real.rpow_eq_pow]
  rw [show a1 + b2 - 2 = (a1 - 1) + (b2 - 1) by ring,
    show b1 + a2 - 2 = (b1 - 1) + (a2 - 1) by ring,
    Real.rpow_add hp, Real.rpow_add h1]
  ring
end OMAAux_S_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by exact @OMAAux_S_mo_286840.main_aux
