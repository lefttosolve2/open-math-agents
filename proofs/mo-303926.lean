import OMAStatements.S_mo_303926

namespace OMA.P_mo_303926

open OMA.S_mo_303926

theorem solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ((Real.hasDerivAt_cos t).const_mul a).fun_add ((Real.hasDerivAt_sin t).const_mul b)
    rwa [show a * -Real.sin t + b * Real.cos t = fp a b t by dsimp only [fp]; ring] at h1
  · have h1 := ((Real.hasDerivAt_sin t).const_mul (-a)).fun_add ((Real.hasDerivAt_cos t).const_mul b)
    rwa [show -a * Real.cos t + b * -Real.sin t = -f a b t by dsimp only [f]; ring] at h1
  · dsimp only [f, fp]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith

end OMA.P_mo_303926

theorem OMA.solution : type_of% @OMA.S_mo_303926.main :=
  OMA.P_mo_303926.solution
