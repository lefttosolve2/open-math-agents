import OMAStatements.S_mo_172547

open OMA.S_mo_172547 in
theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hs : SmoothPeriodic (fun _ : ℝ => (1 : ℝ)) := ⟨contDiff_const, fun _ => rfl⟩
  have hh1 : h1 (fun _ : ℝ => (1 : ℝ)) = 1 := by simp [h1]
  have hd : dualSize (fun _ : ℝ => (1 : ℝ)) = 0 := by
    unfold dualSize
    have : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv (fun _ : ℝ => (1 : ℝ)) x * deriv v x|} = {0} := by
      ext a
      simp only [deriv_const', zero_mul, intervalIntegral.integral_zero, abs_zero,
        Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, -, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl⟩, by simp [h1], rfl⟩
    rw [this, csSup_singleton]
  have := h _ hs
  rw [hh1, hd] at this
  linarith
