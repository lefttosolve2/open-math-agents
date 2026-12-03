import OMAStatements.S_mo_250647

namespace OMA.P_mo_250647

open OMA.S_mo_250647

theorem solution :
    2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (x - y)^2) = (1 : ℝ)/3 := by
  have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (x - y) ^ 2) = x ^ 2 - x + 1 / 3 := by
    intro x
    have h1 : (fun y : ℝ => (x - y) ^ 2) = fun y => (x ^ 2 - (2 * x) * y) + y ^ 2 := by
      ext y; ring
    have ha1 : Continuous (fun y : ℝ => x ^ 2 - (2 * x) * y) := by fun_prop
    have ha2 : Continuous (fun y : ℝ => y ^ 2) := by fun_prop
    have ha3 : Continuous (fun y : ℝ => (2 * x) * y) := by fun_prop
    rw [h1, intervalIntegral.integral_add (ha1.intervalIntegrable 0 1) (ha2.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (ha3.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_id, integral_pow]
    norm_num
    ring
  simp_rw [hinner]
  have hc1 : Continuous (fun x : ℝ => x ^ 2 - x) := by fun_prop
  have hc2 : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hc3 : Continuous (fun x : ℝ => x) := continuous_id
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_sub (hc2.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)]
  rw [integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

end OMA.P_mo_250647

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := OMA.P_mo_250647.solution
