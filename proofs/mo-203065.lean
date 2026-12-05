import OMAStatements.S_mo_203065
import Mathlib
open OMA.S_mo_203065
private def R : G → M
  | (false,false) => 1
  | (true,false) => !![(1:ℂ),0;0,-1]
  | (false,true) => !![(0:ℂ),1;1,0]
  | (true,true) => !![(0:ℂ),1;-1,0]
private theorem prodR (g h : G) : R g * R h = (if g.2 && h.1 then (-1:ℂ) else 1) • R (mul g h) := by
  obtain ⟨a,b⟩ := g
  obtain ⟨c,d⟩ := h
  cases a <;> cases b <;> cases c <;> cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [R,mul,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  refine ⟨R,rfl,?_,?_,?_⟩
  · rintro ⟨a,b⟩
    apply (Matrix.isUnit_iff_isUnit_det _).2
    cases a <;> cases b <;> norm_num [R,Matrix.det_fin_two, isUnit_iff_ne_zero]
  · intro g h
    refine ⟨_,?_,prodR g h⟩
    split <;> norm_num
  · rintro ⟨s,hs,H⟩
    have e := (H (true,false) (false,true)).trans (H (false,true) (true,false)).symm
    have t := congrArg (fun A : M => A 0 1) e
    simp [R, Matrix.mul_apply, Fin.sum_univ_two] at t
    have hn := mul_ne_zero (hs (true,false)) (hs (false,true))
    apply hn
    linear_combination t / 2
