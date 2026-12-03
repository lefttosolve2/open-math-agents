import OMAStatements.S_mo_25494

namespace OMA.P_mo_25494

open MeasureTheory Set

theorem solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  constructor
  · have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun y => -du y) (f x) x := fun x _ => by
      simpa using (hdu x).fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf, ha, hb]
    ring
  · intro c x
    exact (hu x).add_const c

end OMA.P_mo_25494

theorem OMA.solution : type_of% @OMA.S_mo_25494.main :=
  OMA.P_mo_25494.solution
