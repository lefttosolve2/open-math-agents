import OMAStatements.S_mse_1368121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1368121.main := by
  intro n hn ⟨a, b, c, h⟩
  have h8 : (8 : ℤ) ∣ 114 ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [pow_add]
    exact Dvd.dvd.mul_left (by norm_num) _
  have key : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + z ^ 2 ≠ -1 := by decide
  have h0 : (((114 : ℤ) ^ n : ℤ) : ZMod 8) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (by exact_mod_cast h8)
  apply key a b c
  have h1 := congrArg (Int.cast : ℤ → ZMod 8) h
  push_cast at h1 h0
  rw [← h1, h0] <;> ring
