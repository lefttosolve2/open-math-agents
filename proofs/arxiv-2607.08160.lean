import OMAStatements.S_arxiv_2607_08160
import Mathlib

/-!
Warm starts push forward along measurable maps: if `w` is a probability measure with `w ≤ B • π`
that is `ε`-close to `μ` on every measurable set, then `T_* w` is a probability measure,
`T_* w ≤ T_* (B • π) = B • T_* π`, and for measurable `s`,
`|T_* μ (s) - T_* w (s)| = |μ (T⁻¹ s) - w (T⁻¹ s)| ≤ ε` since `T⁻¹ s` is measurable.
-/

open MeasureTheory OMA.S_arxiv_2607_08160

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target _ _ B ε h
  obtain ⟨w, hw, hle, hclose⟩ := h
  refine ⟨w.map T, w.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_⟩
  · -- Domination is preserved by the pushforward.
    rw [← Measure.map_smul]
    exact Measure.map_mono hle hT
  · intro s hs
    have := hclose (T ⁻¹' s) (hT hs)
    rw [measureReal_def, measureReal_def, Measure.map_apply hT hs, Measure.map_apply hT hs]
    simpa [measureReal_def] using this
