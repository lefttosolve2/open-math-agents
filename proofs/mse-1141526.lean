import OMAStatements.S_mse_1141526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141526.main := by
  intro G _ _
  let inst : MulAction G (∅ : Set ℝ) :=
    { smul := fun _ a => a
      one_smul := fun a => a.2.elim
      mul_smul := fun _ _ a => a.2.elim }
  refine ⟨(∅ : Set ℝ), inferInstance, inst, ⟨isClosed_empty.completeSpace_coe, fun x => x.2.elim⟩,
    fun _ x => x.2.elim, fun x => x.2.elim, ∅, isCompact_empty, fun x => x.2.elim⟩

