import OMAStatements.S_mo_433591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n N
  refine ⟨(ZMod.natCast_self N).symm, fun i => by push_cast; rfl, ?_⟩
  have : (fun i : Fin N => ((i.val : ℕ) : ZMod N)) = id := by
    funext i; exact Fin.cast_val_eq_self i
  rw [this]; exact Function.bijective_id
