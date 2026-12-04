import OMAStatements.S_mo_277827

namespace OMA.P_mo_277827
open OMA.S_mo_277827 MeasureTheory

theorem solution : ∀ t c : ℝ, 0 < t →
  (∫ x : ℝ, Real.exp (-t*(x^2+c))) = Real.exp (-t*c)*Real.sqrt (Real.pi/t) := by
  intro t c _
  have hrew : (fun x : ℝ => Real.exp (-t * (x ^ 2 + c))) =
      fun x : ℝ => Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1; ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian t]

end OMA.P_mo_277827

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := OMA.P_mo_277827.solution
