import OMAStatements.S_mo_266771

namespace OMA.P_mo_266771
open OMA.S_mo_266771 MeasureTheory
open scoped Pointwise

theorem solution : ∀ (Y : Set ℝ) (t : ℝ), MeasurableSet Y →
    0 < volume (Y ∩ Set.Iio t) → 0 < volume (Y ∩ Set.Ioi t) →
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y, ∃ y₄ ∈ Y, y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ y₂-y₁ = y₄-y₃ := by
  intro Y t hY hL hR
  set A : Set ℝ := Y ∩ Set.Iio t
  set B : Set ℝ := Y ∩ Set.Ioi t
  have hAm : MeasurableSet A := hY.inter measurableSet_Iio
  have hBm : MeasurableSet B := hY.inter measurableSet_Ioi
  have hnhdsA : A - A ∈ nhds (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume A hAm hL
  have hnhdsB : B - B ∈ nhds (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hBm hR
  have hnhds : (A - A) ∩ (B - B) ∈ nhds (0 : ℝ) := Filter.inter_mem hnhdsA hnhdsB
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hball⟩ := hnhds
  have hd_mem : δ / 2 ∈ (A - A) ∩ (B - B) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  rcases hd_mem with ⟨⟨y₂, hy₂, y₁, hy₁, hsubA⟩, ⟨y₄, hy₄, y₃, hy₃, hsubB⟩⟩
  have hpos : 0 < δ / 2 := half_pos hδ
  refine ⟨y₁, hy₁.1, y₂, hy₂.1, y₃, hy₃.1, y₄, hy₄.1, by linarith, ?_, by linarith, by linarith⟩
  have hlt1 : y₂ < t := hy₂.2
  have hlt2 : t < y₃ := hy₃.2
  linarith

end OMA.P_mo_266771

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := OMA.P_mo_266771.solution
