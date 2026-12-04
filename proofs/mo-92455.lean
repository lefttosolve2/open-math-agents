import OMAStatements.S_mo_92455
import Mathlib

/- The equivalence is composition with the two projections, with inverse the pairing. -/
theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨⟨fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p),
    fun q => q.1.prodMk q.2, fun p => ?_, fun q => ?_⟩, fun p t => ?_⟩
  · ext t <;> rfl
  · ext t <;> rfl
  · rfl
