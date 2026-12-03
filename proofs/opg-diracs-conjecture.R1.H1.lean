import OMAReductions.R_opg_diracs_conjecture_R1

-- Step opg-diracs-conjecture.R1.H1: hypothesis H1 of reduction opg-diracs-conjecture.R1
-- Credit: @simonchenjh98

theorem OMA.solution : OMA.R_opg_diracs_conjecture_R1.H1 := by
  unfold OMA.R_opg_diracs_conjecture_R1.H1
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) / 2, fun P hP => ?_⟩
  obtain ⟨p, hp, hle⟩ := hC P hP
  refine ⟨p, hp, ?_⟩
  have hR := (Nat.cast_le (α := ℝ)).mpr hle
  push_cast at hR
  linarith
