import OMAStatements.S_mo_229904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  open OMA.S_mo_229904 Matrix in
  have v₂ {D : Type} (a b c : D) : (![a,b,c] : Fin 3 → D) 2 = c := rfl
  constructor
  · intro h
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1)
      (h 1 0 1 (by norm_num))
    norm_num [x₁,x₂,mul_apply,Fin.sum_univ_three,v₂] at he
  · intro a b c h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁,x₂,mul_apply,Fin.sum_univ_three,v₂] <;> (try field_simp) <;> ring
