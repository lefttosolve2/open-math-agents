import OMAStatements.S_mo_163659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163659.main := by
  unfold OMA.S_mo_163659.Claim
  intro n N _
  refine ⟨fun x A => ?_, fun C A => ?_⟩ <;> rw [Matrix.SpecialLinearGroup.coe_inv]
