import OMAStatements.S_mo_162458
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hsub, hC⟩
  have hA : A = ∅ := by simpa using hd
  rw [hA, Set.empty_union, Set.empty_union] at hsub
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hC, Real.volume_Icc] at h
  simp at h
