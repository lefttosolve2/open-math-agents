import OMAStatements.S_mse_1327800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1327800.main := by
  intro a b hab
  refine ⟨fun x => expNegInvGlue (x - (a + b) / 2), fun x => expNegInvGlue ((a + b) / 2 - x), ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x _
    show expNegInvGlue (x - (a + b) / 2) * expNegInvGlue ((a + b) / 2 - x) = 0
    rcases le_total x ((a + b) / 2) with h | h
    · rw [expNegInvGlue.zero_of_nonpos (by linarith : x - (a + b) / 2 ≤ 0), zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos (by linarith : (a + b) / 2 - x ≤ 0), mul_zero]
  · exact ⟨b, ⟨hab.le, le_rfl⟩, (expNegInvGlue.pos_of_pos (by linarith)).ne'⟩
  · exact ⟨a, ⟨le_rfl, hab.le⟩, (expNegInvGlue.pos_of_pos (by linarith)).ne'⟩
