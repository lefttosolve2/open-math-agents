import OMAStatements.S_mo_229904
import Mathlib
open OMA.S_mo_229904
namespace OMAAux_S_mo_229904

theorem main_aux :
    (¬ ∀ a b c : ℂ, a + c ≠ 0 →
        x₁ a * x₂ b * x₁ c = x₂ (b * c / (a + c)) * x₁ (a + b) * x₂ (a * b / (a + c))) ∧
      ∀ a b c : ℂ, a + c ≠ 0 →
        x₁ a * x₂ b * x₁ c = x₂ (b * c / (a + c)) * x₁ (a + c) * x₂ (a * b / (a + c))  := by
  constructor
  · intro h
    have h1 := congrFun (congrFun (h 1 2 1 (by norm_num)) 0) 1
    simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at h1
    all_goals norm_num at h1
  · intro a b c h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> (try ring)
end OMAAux_S_mo_229904

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by exact @OMAAux_S_mo_229904.main_aux
