import OMAStatements.S_mo_203065
import Mathlib

def OMA.R203 : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ
  | (false, false) => 1
  | (true, false) => !![0, 1; 1, 0]
  | (false, true) => !![1, 0; 0, -1]
  | (true, true) => !![0, -1; 1, 0]

theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  refine ⟨OMA.R203, rfl, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> rw [Matrix.isUnit_iff_isUnit_det] <;>
      simp [OMA.R203, Matrix.det_fin_two]
  · rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ <;>
    first
    | (refine ⟨1, one_ne_zero, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [OMA.R203, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two]
       done)
    | (refine ⟨-1, by norm_num, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [OMA.R203, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two]
       done)
  · rintro ⟨s, hs, h⟩
    have h1 := h (true, false) (false, true)
    have h2 := h (false, true) (true, false)
    have e1 := congrFun (congrFun h1 1) 0
    have e2 := congrFun (congrFun h2 1) 0
    simp [OMA.R203, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    have ha := hs (true, false)
    have hb := hs (false, true)
    have h3 : s (true, false) * s (false, true) = 0 := by
      linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact ha h4
    · exact hb h4
