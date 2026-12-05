import OMAStatements.S_mse_999854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_999854.main := by
  intro a b c hg h
  have h7 : ¬ (7 : ℤ) ∣ a * b * c := by
    intro hd
    have := Int.dvd_gcd (c := 7) (a := 7) (b := a * b * c) (by norm_num) (by exact_mod_cast hd)
    rw [hg] at this
    norm_num at this
  have key : ∀ x y z : ZMod 7, x * y * z ≠ 0 → x ^ 2 + y ^ 2 = z ^ 2 → x ^ 2 - y ^ 2 = 0 := by decide
  have hz : ((a * b * c : ℤ) : ZMod 7) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h7
  have hc : ((a : ZMod 7)) ^ 2 + (b : ZMod 7) ^ 2 = (c : ZMod 7) ^ 2 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) h
  push_cast at hz
  have h1 : ((a ^ 2 - b ^ 2 : ℤ) : ZMod 7) = 0 := by
    push_cast
    exact key _ _ _ hz hc
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h1
