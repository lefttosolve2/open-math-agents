import OMAStatements.S_mo_162458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by

  rintro ⟨A, B, C, hd, rfl, hsub, hC⟩
  have hA : A = ∅ := by simpa using hd
  subst hA
  have h1 : MeasureTheory.volume (Set.Icc (0:ℝ) 1) ≤ MeasureTheory.volume C :=
    MeasureTheory.measure_mono (by simpa using hsub)
  rw [hC, Real.volume_Icc] at h1
  simp at h1
