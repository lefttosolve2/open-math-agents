import OMAStatements.S_mse_433546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_433546.main := by
  refine ⟨Bool, { mul := fun _ y => y, mul_assoc := fun _ _ _ => rfl }, true, fun a => rfl, fun a => ⟨true, rfl⟩, ?_⟩
  rintro ⟨u, hu⟩
  have h := (hu (!u)).2
  cases u
  · exact absurd h (by decide)
  · exact absurd h (by decide)
