import OMAStatements.S_mse_366614
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_366614.main := by
  refine ⟨fun x => by simp, fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · exact dvd_sub_comm.mp h
  · have h3 := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at h3
