import OMAStatements.S_arxiv_2607_08160
import Mathlib

/-!
Push the witness forward by `T`. It is still a probability measure, the domination passes to
preimages of measurable sets, and the two real-valued measures of a measurable set `s` are those
of the preimage of `s`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target _ _ B ε h
  obtain ⟨w, hw, hle, hclose⟩ := h
  unfold OMA.S_arxiv_2607_08160.IsWarmStart
  refine ⟨w.map T, MeasureTheory.Measure.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_⟩
  · rw [MeasureTheory.Measure.le_iff]
    intro s hs
    rw [MeasureTheory.Measure.map_apply hT hs, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.map_apply hT hs]
    exact (MeasureTheory.Measure.le_iff'.mp hle _).trans_eq
      (MeasureTheory.Measure.smul_apply _ _ _)
  · intro s hs
    rw [MeasureTheory.map_measureReal_apply hT hs, MeasureTheory.map_measureReal_apply hT hs]
    exact hclose _ (hT hs)
