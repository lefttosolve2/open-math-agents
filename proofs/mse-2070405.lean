import OMAStatements.S_mse_2070405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2070405.main := by
  intro a b h
  have key : ∀ x y : ZMod 10, x ^ 2 + x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have e : ∀ z : ℤ, (10 : ℤ) ∣ z ↔ ((z : ZMod 10) = 0) := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e] at h
  push_cast at h
  obtain ⟨ha, hb⟩ := key _ _ h
  obtain ⟨c, rfl⟩ := (e a).mpr ha
  obtain ⟨d, rfl⟩ := (e b).mpr hb
  exact ⟨c ^ 3 - d ^ 3, by ring⟩
