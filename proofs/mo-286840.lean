import OMAStatements.S_mo_286840

namespace OMA.P_mo_286840

open OMA.S_mo_286840

theorem solution : ∀ p a₁ a₂ b₁ b₂ : ℝ, 0 < p → p < 1 →
    Real.rpow p (a₁-1) * Real.rpow (1-p) (b₁-1) *
      (Real.rpow (1-p) (a₂-1) * Real.rpow p (b₂-1)) =
    Real.rpow p (a₁+b₂-2) * Real.rpow (1-p) (b₁+a₂-2) := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have h1p : 0 < 1 - p := by linarith
  calc
    Real.rpow p (a₁ - 1) * Real.rpow (1 - p) (b₁ - 1) *
        (Real.rpow (1 - p) (a₂ - 1) * Real.rpow p (b₂ - 1))
        = (Real.rpow p (a₁ - 1) * Real.rpow p (b₂ - 1)) *
          (Real.rpow (1 - p) (b₁ - 1) * Real.rpow (1 - p) (a₂ - 1)) := by ring
    _ = Real.rpow p ((a₁ - 1) + (b₂ - 1)) * Real.rpow (1 - p) ((b₁ - 1) + (a₂ - 1)) := by
          change p ^ (a₁ - 1) * p ^ (b₂ - 1) * ((1 - p) ^ (b₁ - 1) * (1 - p) ^ (a₂ - 1)) =
            p ^ ((a₁ - 1) + (b₂ - 1)) * (1 - p) ^ ((b₁ - 1) + (a₂ - 1))
          rw [← Real.rpow_add hp, ← Real.rpow_add h1p]
    _ = Real.rpow p (a₁ + b₂ - 2) * Real.rpow (1 - p) (b₁ + a₂ - 2) := by
          congr 2 <;> ring

end OMA.P_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := OMA.P_mo_286840.solution
