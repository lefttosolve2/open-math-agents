import OMAStatements.S_mo_252607

namespace OMA.P_mo_252607
open OMA.S_mo_252607 MeasureTheory

theorem solution : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ) (X : Fin d → Ω → ℝ) (t B : ℝ),
    (∀ i, μ.real {ω | t ≤ |X i ω|} ≤ B) →
    μ.real {ω | ∃ i, t ≤ |X i ω|} ≤ (d:ℝ)*B := by
  intro Ω _ μ _ d X t B hB
  have hset : {ω : Ω | ∃ i : Fin d, t ≤ |X i ω|} = ⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|} := by
    ext ω; simp
  rw [hset]
  have hunion : μ (⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|}) ≤ ∑ i : Fin d, μ {ω : Ω | t ≤ |X i ω|} :=
    measure_iUnion_fintype_le μ _
  have hreal : μ.real (⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|}) ≤
      ∑ i : Fin d, μ.real {ω : Ω | t ≤ |X i ω|} := by
    unfold Measure.real
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top μ _)) hunion
  calc μ.real (⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|})
      ≤ ∑ i : Fin d, μ.real {ω : Ω | t ≤ |X i ω|} := hreal
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum (fun i _ => hB i)
    _ = (d : ℝ) * B := by simp

end OMA.P_mo_252607

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := OMA.P_mo_252607.solution
