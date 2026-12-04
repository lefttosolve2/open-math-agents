import OMAStatements.S_mo_433591
import Mathlib

-- Casting N to ZMod N gives 0; casts respect successor; and casting residues below N
-- is injective between two finite types of the same size N, hence bijective.

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n N
  refine ⟨(ZMod.natCast_self N).symm, fun i => by push_cast; rfl, ?_⟩
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j h
    have h1 : ((i.val : ℕ) : ZMod N) = ((j.val : ℕ) : ZMod N) := h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
    exact Fin.ext h1
  · rw [Fintype.card_fin, ZMod.card]
