import OMAStatements.S_mo_172547

open OMA.S_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have ho : SmoothPeriodic (fun _ => (1 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl⟩
  have hnorm : h1 (fun _ => 1) = 1 := by simp [h1]
  have hd : dualSize (fun _ => 1) = 0 := by
    unfold dualSize
    have he : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv (fun _ => (1 : ℝ)) x * deriv v x|} = {0} := by
      ext a
      simp only [Set.mem_setOf_eq, deriv_const, zero_mul, intervalIntegral.integral_zero,
        abs_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, _, _, ha⟩
        exact ha
      · intro ha
        exact ⟨fun _ => 1, ho, hnorm.le, ha⟩
    rw [he, csSup_singleton]
  have hc := h _ ho
  rw [hnorm, hd, mul_one] at hc
  exact hC.not_ge hc
