import OMAStatements.S_mo_433591
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp only
  refine ⟨by simp, fun i => by push_cast; rfl, ?_⟩
  haveI : NeZero (n + 3) := ⟨by omega⟩
  constructor
  · intro i j hij
    have h1 : i.val % (n + 3) = j.val % (n + 3) := by
      have := congr_arg ZMod.val hij
      simpa [ZMod.val_natCast] using this
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h1
    exact Fin.ext h1
  · intro x
    refine ⟨⟨x.val, x.val_lt⟩, ?_⟩
    simp
