import OMAStatements.S_mo_266771
open OMA.S_mo_266771 MeasureTheory Set Filter
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hL hR
  let L := Y ∩ Iio t
  let R := Y ∩ Ioi t
  have hLn : L - L ∈ nhds (0:ℝ) := Measure.sub_mem_nhds_zero_of_addHaar_pos volume L (hY.inter measurableSet_Iio) hL
  have hRn : R - R ∈ nhds (0:ℝ) := Measure.sub_mem_nhds_zero_of_addHaar_pos volume R (hY.inter measurableSet_Ioi) hR
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hLn hRn)
  have hd : ε/2 ∈ Metric.ball (0:ℝ) ε := by simp [Real.dist_eq, abs_of_pos hε]; linarith
  have hmem := hball hd
  rcases hmem.1 with ⟨y₂, hy₂, y₁, hy₁, he₁⟩
  rcases hmem.2 with ⟨y₄, hy₄, y₃, hy₃, he₂⟩
  have hleft : y₂ < t := hy₂.2
  have hright : t < y₃ := hy₃.2
  refine ⟨y₁, hy₁.1, y₂, hy₂.1, y₃, hy₃.1, y₄, hy₄.1, ?_, ?_, ?_, ?_⟩ <;> dsimp [L,R] at * <;> linarith