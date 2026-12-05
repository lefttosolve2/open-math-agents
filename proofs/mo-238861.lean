import OMAStatements.S_mo_238861

namespace OMA.P_mo_238861

open Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have h2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      field_simp [h1, h2]
      ring
  · have hderiv : HasDerivAt (fun x : ℝ => f x * g a - f a * g x)
        (deriv f a * g a - f a * deriv g a) a :=
      (hf.hasDerivAt.mul_const (g a)).fun_sub (hg.hasDerivAt.const_mul (f a))
    have htend := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [slope_def_field, sub_self, sub_zero]

end OMA.P_mo_238861

theorem OMA.solution : type_of% @OMA.S_mo_238861.main :=
  OMA.P_mo_238861.solution
