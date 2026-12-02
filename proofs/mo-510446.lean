import OMAStatements.S_mo_510446
import Mathlib

open Matrix OMA.S_mo_510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.star_eq_conjTranspose] at h
  let a := U 0 2
  let b := U 1 2
  let P := trunc U * (trunc U).conjTranspose
  have hP (i j : Fin 2) :
      P i j = (if i = j then 1 else 0) - U i.castSucc 2 * star (U j.castSucc 2) := by
    have he := congrFun (congrFun h i.castSucc) j.castSucc
    simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, one_apply,
      Fin.castSucc_inj] at he
    simp only [P, trunc, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    convert eq_sub_of_add_eq he using 1
    rfl
  have heig (v : Fin 2 → ℂ) (hv : star a * v 0 + star b * v 1 = 0) : P.mulVec v = v := by
    have ha := congrArg (a * ·) hv
    have hb := congrArg (b * ·) hv
    simp only [mul_zero] at ha hb
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
    fin_cases i
    · change (1 - a * star a) * v 0 + (0 - a * star b) * v 1 = v 0
      linear_combination -ha
    · change (0 - b * star a) * v 0 + (1 - b * star b) * v 1 = v 1
      linear_combination -hb
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · refine ⟨![1,0], ?_, heig _ (by simp [ha,hb])⟩
      intro he
      have hh := congrFun he 0
      simpa using hh
    · refine ⟨![star b, 0], ?_, heig _ (by simp [ha])⟩
      intro he
      have hh := congrFun he 0
      exact hb (by simpa using hh)
  · refine ⟨![star b, -star a], ?_, heig _ (by simp; ring)⟩
    intro he
    have hh := congrFun he 1
    exact ha (by simpa using hh)
