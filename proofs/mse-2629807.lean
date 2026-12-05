import OMAStatements.S_mse_2629807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2629807.main := by
  rintro ⟨x, y, h⟩
  have h7 : (7 : ℤ) ∣ x ∧ (7 : ℤ) ∣ y := by
    have hz := congrArg (Int.cast : ℤ → ZMod 7) h
    push_cast at hz
    have key : ∀ a b : ZMod 7, a ^ 2 + b ^ 2 = 7000000 → a = 0 ∧ b = 0 := by decide
    obtain ⟨ha, hb⟩ := key _ _ hz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp ha, (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).mp hb⟩
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := h7
  rw [show (7 * u) ^ 2 + (7 * v) ^ 2 = 49 * (u ^ 2 + v ^ 2) by ring] at h
  generalize u ^ 2 + v ^ 2 = s at h
  omega
