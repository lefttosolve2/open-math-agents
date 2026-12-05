import OMAStatements.S_mo_172547

open OMA.S_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hnorm : h1 (fun _ => 1) = 1 := by simp [h1]
  have hsize : dualSize (fun _ => 1) = 0 := by
    unfold dualSize
    have hset : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
      a = |∫ x in (0 : ℝ)..1, deriv (fun _ : ℝ => (1 : ℝ)) x * deriv v x|} = {0} := by
      ext a
      simp only [Set.mem_setOf_eq, deriv_const, zero_mul, intervalIntegral.integral_zero, abs_zero,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, _, ha⟩ => ha,
        fun ha => ⟨fun _ => 1, ⟨contDiff_const, fun _ => rfl⟩, hnorm.le, ha⟩⟩
    rw [hset, csSup_singleton]
  have hc := h (fun _ => 1) ⟨contDiff_const, fun _ => rfl⟩
  rw [hnorm, hsize, mul_one] at hc
  exact hC.not_ge hc
