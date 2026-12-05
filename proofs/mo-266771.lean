import OMAStatements.S_mo_266771
import Mathlib

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hA hB
  have hAm : MeasurableSet (Y ∩ Set.Iio t) := hY.inter measurableSet_Iio
  have hBm : MeasurableSet (Y ∩ Set.Ioi t) := hY.inter measurableSet_Ioi
  have h1 : (Y ∩ Set.Iio t) - (Y ∩ Set.Iio t) ∈ nhds (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos MeasureTheory.volume _ hAm hA
  have h2 : (Y ∩ Set.Ioi t) - (Y ∩ Set.Ioi t) ∈ nhds (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos MeasureTheory.volume _ hBm hB
  have h3 := Filter.inter_mem h1 h2
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp h3
  have hd : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hdA, hdB⟩ := hsub hd
  obtain ⟨y₂, hy₂, y₁, hy₁, h21⟩ := Set.mem_sub.mp hdA
  obtain ⟨y₄, hy₄, y₃, hy₃, h43⟩ := Set.mem_sub.mp hdB
  have e1 : y₁ < t := hy₁.2
  have e2 : y₂ < t := hy₂.2
  have e3 : t < y₃ := hy₃.2
  have e4 : t < y₄ := hy₄.2
  refine ⟨y₁, hy₁.1, y₂, hy₂.1, y₃, hy₃.1, y₄, hy₄.1, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
