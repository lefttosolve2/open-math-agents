import OMAStatements.S_mse_2177146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2177146.main := by
  intro B C f H x y hxy
  have := H Unit (fun _ => x) (fun _ => y) (funext fun _ => hxy)
  exact congrFun this ()
