import OMAStatements.S_mse_2153527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2153527.main := by
  intro n a b h
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h3 : (a : ZMod 3) ^ 2 + (b : ZMod 3) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) h
    push_cast at this
    have h9 : (9 : ZMod 3) = 0 := by decide
    rw [h9, zero_mul] at this
    exact this.symm
  obtain ⟨ha, hb⟩ := key _ _ h3
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb
  exact ⟨by exact_mod_cast ha', by exact_mod_cast hb'⟩
