import OMAStatements.S_mo_507818
import Mathlib

open OMA.S_mo_507818
theorem OMA.solution : type_of% @OMA.S_mo_507818.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d h k
    have hb : b = -6*c-9*d := by linear_combination k
    have ha : a = 3*c+6*d := by linear_combination h-k
    exact ⟨ha,hb,by rw [ha,hb]; unfold Q; ring⟩
  · rintro ⟨u,v,h⟩
    have he : u*v=0 := by linear_combination (-1/2:ℂ)*(h 1 1 - h 1 0 - h 0 1)
    rcases mul_eq_zero.mp he with hu|hv
    · have := h 1 0; norm_num [hu] at this
    · have := h 0 1; norm_num [hv] at this
  · intro r s t w a b c d
    have hw : w=0 := by linear_combination (1/6:ℂ)*(d-3*c+2*b)
    have ht : t=0 := by linear_combination (1/2:ℂ)*(c-b-6*hw)
    have hs : s=0 := by linear_combination b-2*ht-3*hw
    exact ⟨by linear_combination a-hs-ht-hw,hs,ht,hw⟩
  · intro x y h; linear_combination h
  · intro c b y h; field_simp; ring
