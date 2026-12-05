import OMAStatements.S_mo_481487

theorem mo481487_pointwise (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖ =
      ε⁻¹ * (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) (t / ε) := by
  have hc : (-ε : ℂ) = ((-ε : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.norm_add_mul_I]
  have h2 : (t / ε) ^ 2 + 1 = (ε ^ 2 + t ^ 2) / ε ^ 2 := by
    field_simp; ring
  have hpos : 0 < Real.sqrt (ε ^ 2 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  show 1 / Real.sqrt ((-ε) ^ 2 + t ^ 2) = ε⁻¹ * (1 / Real.sqrt ((t / ε) ^ 2 + 1))
  rw [h2, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hε.le, neg_sq]
  field_simp

theorem mo481487_part1 (ε : ℝ) (hε : 0 < ε) :
    (∫ t in (-1 : ℝ)..1, 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖) =
      (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) := by
  calc (∫ t in (-1 : ℝ)..1, 1 / ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖)
      = ∫ t in (-1 : ℝ)..1, ε⁻¹ * (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) (t / ε) :=
        intervalIntegral.integral_congr (fun t _ => mo481487_pointwise ε hε t)
    _ = ε⁻¹ * ∫ t in (-1 : ℝ)..1, (fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) (t / ε) :=
        intervalIntegral.integral_const_mul _ _
    _ = _ := intervalIntegral.inv_smul_integral_comp_div (a := -1) (b := 1)
          (f := fun u : ℝ => 1 / Real.sqrt (u ^ 2 + 1)) ε

theorem mo481487_ftc (a : ℝ) :
    (∫ u in (-a)..a, 1 / Real.sqrt (u ^ 2 + 1)) = Real.arsinh a - Real.arsinh (-a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact (Real.hasDerivAt_arsinh x).congr_deriv (by rw [add_comm, one_div])
  · apply Continuous.intervalIntegrable
    exact Continuous.div continuous_const (by fun_prop)
      (fun u => (Real.sqrt_pos.2 (by positivity)).ne')

theorem mo481487_part2 (ε : ℝ) :
    (∫ u in (-1 / ε)..(1 / ε), 1 / Real.sqrt (u ^ 2 + 1)) =
      2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) := by
  rw [neg_div, mo481487_ftc, Real.arsinh_neg]
  unfold Real.arsinh
  rw [div_pow, one_pow, add_comm (1 / ε)]
  ring

theorem mo481487_part3 (ε : ℝ) (hε : 0 < ε) :
    2 * Real.log (Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε) > 2 * Real.log (2 / ε) := by
  have h1 : 1 / ε < Real.sqrt (1 + 1 / ε ^ 2) := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
    linarith
  have h2 : 2 / ε < Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε := by
    have : 2 / ε = 1 / ε + 1 / ε := by ring
    linarith
  have := Real.log_lt_log (by positivity) h2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_481487.main := by
  intro ε hε
  exact ⟨mo481487_part1 ε hε, mo481487_part2 ε, mo481487_part3 ε hε⟩
