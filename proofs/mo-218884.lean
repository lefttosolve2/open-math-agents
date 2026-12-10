import OMAStatements.S_mo_218884
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := by
    intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨i, h1, h2⟩ := hcov x 0 (by nlinarith [hx.1, hx.2])
    exact Set.mem_iUnion.mpr ⟨i, h1, h2⟩
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have h2 := MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume (fun i => Set.Icc (a i) (b i))
  simp only [Real.volume_Icc] at h1 h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at h2
  have := h1.trans h2
  rw [ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hab i)))] at this
  linarith
