import OMAStatements.S_mse_1141526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141526.main := by
  intro G _ _
  unfold OMA.S_mse_1141526.IsCAT0Group OMA.S_mse_1141526.IsCAT0Space
  refine ⟨Empty, inferInstance,
    { smul := fun _ x => x, one_smul := fun x => x.elim, mul_smul := fun _ _ x => x.elim },
    ⟨inferInstance, fun x => x.elim⟩, fun _ x => x.elim, fun x => x.elim,
    ∅, isCompact_empty, fun x => x.elim⟩
