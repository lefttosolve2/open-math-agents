import OMAStatements.S_mo_162458
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hcover, hC⟩
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ C := by
    intro x hx
    rcases hcover hx with (ha | ha) | hc
    · exact (Set.disjoint_left.mp hd ha ha).elim
    · exact (Set.disjoint_left.mp hd ha ha).elim
    · exact hc
  have h := measure_mono (μ := volume) hsub
  norm_num [Real.volume_Icc, hC] at h
