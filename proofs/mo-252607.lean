import OMAStatements.S_mo_252607
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B hB
  have hset : {ω : Ω | ∃ i : Fin d, t ≤ |X i ω|} = ⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|} := by
    ext ω
    simp
  rw [hset]
  calc μ.real (⋃ i : Fin d, {ω : Ω | t ≤ |X i ω|})
      ≤ ∑ i : Fin d, μ.real {ω : Ω | t ≤ |X i ω|} := by
        simpa [Measure.real] using
          (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _)
            (measure_iUnion_fintype_le μ fun i : Fin d => {ω : Ω | t ≤ |X i ω|})).trans_eq
            (ENNReal.toReal_sum fun i _ => measure_ne_top μ _)
    _ ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => hB i
    _ = (d : ℝ) * B := by simp
