import OMAStatements.S_mo_459869

namespace OMA.P_mo_459869
open OMA.S_mo_459869

theorem solution :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 < u+v →
      (u/(u+v) ≤ 1/4 ↔ u ≤ v/3)) ∧
    (∫ v in (0:ℝ)..1, v/3) = 1/6 ∧ (1/6:ℝ) ≠ 1/4 := by
  refine ⟨fun u v _ _ huv => ?_, ?_, by norm_num⟩
  · rw [div_le_iff₀ huv]
    constructor <;> intro h <;> linarith
  · have h : (∫ v in (0:ℝ)..1, v / 3) = (∫ v in (0:ℝ)..1, (1 / 3 : ℝ) * v) := by
      congr 1; ext v; ring
    rw [h, intervalIntegral.integral_const_mul, integral_id]
    norm_num

end OMA.P_mo_459869

theorem OMA.solution : type_of% @OMA.S_mo_459869.main := OMA.P_mo_459869.solution
