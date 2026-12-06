import OMAStatements.S_arxiv_2607_08160
import Mathlib

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target hI hP B ε h
  rcases h with ⟨witness, hwprob, hwdom, hwTV⟩
  letI : IsProbabilityMeasure witness := hwprob
  refine ⟨witness.map T, Measure.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_⟩
  · have hm := Measure.map_mono hwdom hT
    simpa [Measure.map_smul] using hm
  · intro s hs
    change |((initial.map T) s).toReal - ((witness.map T) s).toReal| ≤ ε
    rw [Measure.map_apply hT hs, Measure.map_apply hT hs]
    exact hwTV (T ⁻¹' s) (hs.preimage hT)
