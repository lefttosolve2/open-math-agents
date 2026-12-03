import OMAStatements.S_mo_239833

namespace OMA.P_mo_239833
open OMA.S_mo_239833

theorem solution : ∀ (a : ℤ) (q : ℕ) (x b : ℝ), q ≠ 0 →
    Int.fract (((a : ℝ)/(q : ℝ))*(x+q)+b) =
      Int.fract (((a : ℝ)/(q : ℝ))*x+b) := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h : ((a : ℝ) / (q : ℝ)) * (x + q) + b = (((a : ℝ) / (q : ℝ)) * x + b) + (a : ℤ) := by
    field_simp [hq']
    ring
  rw [h, Int.fract_add_intCast]

end OMA.P_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := OMA.P_mo_239833.solution
