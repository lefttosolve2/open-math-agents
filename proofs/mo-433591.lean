import OMAStatements.S_mo_433591
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨(ZMod.natCast_self _).symm, fun i => by push_cast; rfl, ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro a b hab
  have := congrArg ZMod.val hab
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this
