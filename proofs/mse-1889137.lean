import OMAStatements.S_mse_1889137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1889137.main := by
  intro x y h
  have h' := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at h'
  rw [show (1991 : ZMod 11) = 0 from rfl] at h'
  have key : ∀ a b : ZMod 11, 3 * a ^ 10 - b ^ 10 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨ha, hb⟩ := key _ _ h'
  have hx : (11 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 11).mp ha
  have hy : (11 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 11).mp hb
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  have h121 : (121 : ℤ) ∣ 1991 := ⟨3 * 11 ^ 8 * s ^ 10 - 11 ^ 8 * t ^ 10, by rw [← h]; ring⟩
  norm_num at h121
