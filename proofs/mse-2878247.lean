import OMAStatements.S_mse_2878247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2878247.main := by
  refine ⟨⟨Unit, inferInstance, Bool, fun _ _ => true, fun _ _ _ => rfl, false, by decide⟩, ?_⟩
  intro G _ X f hf hinj x
  apply hinj
  rw [← hf, mul_one]
