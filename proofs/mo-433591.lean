import OMAStatements.S_mo_433591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨(ZMod.natCast_self (n + 3)).symm, fun i => Nat.cast_succ i, ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩
  intro i j h
  simp only at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
  exact Fin.ext h
