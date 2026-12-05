import OMAStatements.S_mse_3252876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3252876.main := by
  intro a b h
  have h9 : (9 : ℤ) ∣ (a * b * (a + b) + 2) * 3 := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [hk]; ring⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr (by exact_mod_cast h9)
  push_cast at hz
  have key : ((a * b * (a + b) + 2 : ℤ) : ZMod 9) = 0 := by
    push_cast
    exact (by decide : ∀ A B : ZMod 9, (A * B * (A + B) + 2) * 3 = 0 → A * B * (A + B) + 2 = 0) _ _ hz
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp key
  exact_mod_cast this
