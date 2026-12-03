import OMAStatements.S_mo_162458

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hab, rfl, hcover, hnull⟩
  have hempty : A = ∅ := by simpa using hab
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ C := by simpa [hempty] using hcover
  have hvol := measure_mono (μ := volume) hsub
  rw [Real.volume_Icc, hnull] at hvol
  norm_num at hvol
