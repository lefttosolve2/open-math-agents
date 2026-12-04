import OMAStatements.S_mo_204702

namespace OMA.P_mo_204702
open OMA.S_mo_204702

theorem solution : ∀ (α : Type) [Fintype α] (f : α → ℂ) (p : ℕ),
    (∀ x, f x = 0) →
    (∑ x : α, Complex.exp ((2 * Real.pi * Complex.I / (p : ℂ)) * f x)) =
      (Fintype.card α : ℂ) := by
  intro α _ f p hf
  simp [hf]

end OMA.P_mo_204702

theorem OMA.solution : type_of% @OMA.S_mo_204702.main := OMA.P_mo_204702.solution
