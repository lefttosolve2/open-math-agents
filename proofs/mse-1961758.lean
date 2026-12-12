import OMAStatements.S_mse_1961758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1961758.main := by
  intro f hf
  obtain ⟨x, hx⟩ := hf 1
  have h1 : f x = x.val • f 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [← nsmul_one, map_nsmul]
  have h6 : (6 : ℕ) • f 1 = 0 := by
    rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  rw [h1] at hx
  clear h1 hf
  generalize f 1 = c at hx h6
  revert c x
  decide
