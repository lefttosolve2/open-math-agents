import OMAStatements.S_mo_447448
import Mathlib

open OMA.S_mo_447448 in
theorem OMA.solution : type_of% @OMA.S_mo_447448.main := by
  intro M _ _ _ _ c _ surface a ha
  have hfront : ∀ s : Simplex M 2, front 1 1 s = face s 2 := by
    intro s
    unfold front face
    congr 1
    funext i
    fin_cases i <;> rfl
  have hback : ∀ s : Simplex M 2, back 1 1 s = face s 0 := by
    intro s
    unfold back face
    congr 1
    funext i
    fin_cases i <;> rfl
  have key : ∀ s : Simplex M 2, bockstein a s = cup a a s := by
    intro s
    have h := congrFun ha.1 s
    simp only [coboundary, Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.zero_apply] at h
    simp only [bockstein, coboundary, cup, Fin.sum_univ_succ, Fin.sum_univ_zero, hfront, hback]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h ⊢
    generalize a (face s 0) = y at *
    generalize a (face s 1) = z at *
    generalize a (face s 2) = x at *
    revert x y z
    decide
  have : bockstein a = cup a a := funext key
  rw [this]
