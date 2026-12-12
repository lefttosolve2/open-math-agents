import OMAStatements.S_mse_412082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_412082.main := by
  exact ⟨fun z => le_refl _, fun x y z h1 h2 => le_trans h1 h2⟩
