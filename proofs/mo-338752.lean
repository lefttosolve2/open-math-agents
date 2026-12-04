import OMAStatements.S_mo_338752
import Mathlib

open OMA.S_mo_338752


theorem OMA.solution : type_of% @OMA.S_mo_338752.main := by
  intro a b t u ha hb
  refine ⟨⟨fun h => ?_, fun h z => ?_⟩, fun ha1 h => ?_, fun z w => ⟨?_, ?_⟩⟩
  · have := h 0; linear_combination this
  · linear_combination h
  · have h1 : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    have e : t/(1-a)*(1-a) = t := div_mul_cancel₀ t h1
    refine ⟨t/(1-a), ?_, ?_⟩
    · linear_combination -e
    · have e2 : (1-a) * (b*(t/(1-a))+u - t/(1-a)) = 0 := by linear_combination -h - (1-b)*e
      have := (mul_eq_zero.mp e2).resolve_left h1
      linear_combination this
  · rw [dist_eq_norm, dist_eq_norm, show a*z+t-(a*w+t) = a*(z-w) by ring, norm_mul, ha, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, show b*z+u-(b*w+u) = b*(z-w) by ring, norm_mul, hb, one_mul]
