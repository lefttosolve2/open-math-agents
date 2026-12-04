import OMAStatements.S_mo_250647

open MeasureTheory

lemma OMA.S_mo_250647.integral_unit_quadratic (a b c : ℝ) :
    (∫ t in (0 : ℝ)..1, a * t ^ 2 + b * t + c) = a / 3 + b / 2 + c := by
  have ha : IntervalIntegrable (fun t : ℝ => a * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have hb : IntervalIntegrable (fun t : ℝ => b * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun _ : ℝ => c) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb]
  rw [intervalIntegral.integral_const_mul a (fun t : ℝ => t ^ 2),
    intervalIntegral.integral_const_mul b (fun t : ℝ => t), integral_pow, integral_id,
    intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have inner (x : ℝ) :
      (∫ y in (0 : ℝ)..1, (x - y) ^ 2) = 1 * x ^ 2 + (-1) * x + 1 / 3 := by
    calc
      (∫ y in (0 : ℝ)..1, (x - y) ^ 2) =
          ∫ y in (0 : ℝ)..1, 1 * y ^ 2 + (-2 * x) * y + x ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y _
        ring
      _ = _ := by
        rw [OMA.S_mo_250647.integral_unit_quadratic]
        ring
  simp_rw [inner]
  rw [OMA.S_mo_250647.integral_unit_quadratic]
  norm_num
