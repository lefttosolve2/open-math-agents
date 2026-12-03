import OMAStatements.S_mo_275590

namespace OMA.P_mo_275590

theorem solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨by fun_prop, fun x y => ?_, fun x y r hr hxy => ?_⟩
  · constructor
    · simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    · simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  · by_contra h
    push_neg at h
    rcases h with ⟨hx, hy⟩
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    nlinarith

end OMA.P_mo_275590

theorem OMA.solution : type_of% @OMA.S_mo_275590.main :=
  OMA.P_mo_275590.solution
