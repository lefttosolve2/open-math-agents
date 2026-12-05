import OMAStatements.S_mse_1503864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1503864.main := by
  intro a b c _ h
  have h3 : (3 : ℤ) ∣ a * b * c := by
    have hz := congrArg (fun z : ℤ => (z : ZMod 3)) h
    push_cast at hz
    have key : ((a * b * c : ℤ) : ZMod 3) = 0 := by
      push_cast
      exact (by decide : ∀ x y z : ZMod 3, x ^ 2 + y ^ 2 = z ^ 2 → x * y * z = 0) _ _ _ hz
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp key
  have h4 : (4 : ℤ) ∣ a * b * c := by
    have hz := congrArg (fun z : ℤ => (z : ZMod 8)) h
    push_cast at hz
    have key : ((2 * (a * b * c) : ℤ) : ZMod 8) = 0 := by
      push_cast
      exact (by decide : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 = z ^ 2 → 2 * (x * y * z) = 0) _ _ _ hz
    have h8 : (8 : ℤ) ∣ 2 * (a * b * c) := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp key
    obtain ⟨k, hk⟩ := h8
    exact ⟨k, by linarith⟩
  rw [show (12 : ℤ) = 3 * 4 by norm_num]
  exact IsCoprime.mul_dvd ⟨-1, 1, by norm_num⟩ h3 h4
