import OMAStatements.S_mse_1253049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1253049.main := by
  intro Y _ _ f
  constructor
  · intro hf
    exact ⟨f 0, fun x => PreconnectedSpace.constant inferInstance hf⟩
  · rintro ⟨c, hc⟩
    have hfc : f = fun _ => c := funext hc
    rw [hfc]
    exact continuous_const
