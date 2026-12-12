import OMAStatements.S_mse_394367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_394367.main := by
  intro x y h
  have h4 : (y : ZMod 4) ^ 3 = (x : ZMod 4) ^ 2 + 2 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h
  have key : ∀ a b : ZMod 4, b ^ 3 = a ^ 2 + 2 → b = 3 := by decide
  have h3 := key _ _ h4
  have h0 : ((y - 3 : ℤ) : ZMod 4) = 0 := by
    push_cast
    rw [h3]
    ring
  have hd : (4 : ℤ) ∣ y - 3 := by
    first
      | exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h0
      | exact_mod_cast (ZMod.intCast_eq_zero_iff_dvd _ 4).1 h0
  obtain ⟨k, hk⟩ := hd
  exact ⟨2 * k + 1, by omega⟩
