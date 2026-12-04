import OMAStatements.S_mo_172547

open OMA.S_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, bound⟩
  let u : ℝ → ℝ := fun _ => 1
  have hu : SmoothPeriodic u := ⟨contDiff_const, fun _ => rfl⟩
  have hnorm : h1 u = 1 := by simp [h1, u]
  have hdual : dualSize u = 0 := by
    unfold dualSize
    have tests : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv u x * deriv v x|} = {0} := by
      ext a
      constructor
      · rintro ⟨v, _, _, ha⟩
        simpa [u] using ha
      · intro ha
        have ha0 : a = 0 := ha
        exact ⟨u, hu, hnorm.le, by simp [u, ha0]⟩
    rw [tests, csSup_singleton]
  have h := bound u hu
  rw [hnorm, hdual, mul_one] at h
  exact hC.not_ge h
