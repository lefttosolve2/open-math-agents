import OMAStatements.S_mo_450524

namespace OMA.P_mo_450524

open OMA.S_mo_450524
open MeasureTheory

theorem solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  have hfn : (fun ω => |(Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω)|) =
      fun _ => Real.exp (-ell * t) * |x - y| := by
    ext ω
    have h1 : (Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω) =
        Real.exp (-ell * t) * (x - y) := by ring
    rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hfn, integral_const]
  simp [Measure.real]


end OMA.P_mo_450524

theorem OMA.solution : type_of% @OMA.S_mo_450524.main :=
  OMA.P_mo_450524.solution
