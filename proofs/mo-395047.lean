import OMAStatements.S_mo_395047
import Mathlib

open OMA.S_mo_395047
theorem OMA.solution : type_of% @OMA.S_mo_395047.main := by
  refine ⟨fun u v => by ring,by decide +kernel,by decide +kernel,by decide +kernel,?_,by decide +kernel,by decide +kernel,
    by decide +kernel,?_,by omega⟩
  · intro a b ha hb h
    have hm : a*b*(a-b)=0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero ha hb))
  · intro m hm
    rw [← div_pow,show (-2:ℚ)/(-1/2)=4 by norm_num]
    exact (one_lt_pow₀ (by norm_num : (1:ℚ)<4) hm.ne').ne'
