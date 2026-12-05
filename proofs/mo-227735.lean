import OMAStatements.S_mo_227735

namespace OMA.P_mo_227735

open OMA.S_mo_227735

theorem solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  refine ⟨by simp [L], ?_, ?_, ?_⟩
  · have h := (hasDerivAt_const t (a * x + b * y)).fun_add
      ((hasDerivAt_id t).mul_const (max a b))
    simpa [L] using h
  · have h := (((hasDerivAt_id x).const_mul a).fun_add
      (hasDerivAt_const x (b * y))).fun_add (hasDerivAt_const x (t * max a b))
    simpa [L] using h
  · have h := ((hasDerivAt_const y (a * x)).fun_add
      ((hasDerivAt_id y).const_mul b)).fun_add (hasDerivAt_const y (t * max a b))
    simpa [L] using h


end OMA.P_mo_227735

theorem OMA.solution : type_of% @OMA.S_mo_227735.main :=
  OMA.P_mo_227735.solution
