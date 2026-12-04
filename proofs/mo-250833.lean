import OMAStatements.S_mo_250833
import Mathlib

/-!
Take `F = natural X`. Each generator is a preimage of a measurable set under a measurable map, so
`F t` is below the ambient sigma-algebra. The generating families grow with `t`, which gives
monotonicity. Each `X i t ⁻¹' B` is a generator at time `t`, which gives adaptedness. Finally, for
an adapted filtration `G`, each generator `X i u ⁻¹' B` with `u ≤ t` is in `G u ≤ G t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250833.main := by
  intro Ω ι τ E _ _ _ X hX
  refine ⟨OMA.S_mo_250833.natural X, fun t => rfl, fun t => ?_, fun s t hst => ?_,
    fun i t B hB => ?_, fun G hGf hGa t => ?_⟩
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨i, u, _, B, hB, rfl⟩
    exact hX i u hB
  · apply MeasurableSpace.generateFrom_mono
    rintro A ⟨i, u, hu, B, hB, rfl⟩
    exact ⟨i, u, hu.trans hst, B, hB, rfl⟩
  · exact MeasurableSpace.measurableSet_generateFrom ⟨i, t, le_rfl, B, hB, rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨i, u, hu, B, hB, rfl⟩
    exact hGf hu _ (hGa i u hB)
