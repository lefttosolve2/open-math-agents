import OMAStatements.S_mse_115358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_115358.main := by
  intro n
  have h : (30 : ℤ) ∣ 6 * (n : ℤ) ^ 5 + 15 * (n : ℤ) ^ 4 + 10 * (n : ℤ) ^ 3 - (n : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 30).mp
    push_cast
    have key : ∀ x : ZMod 30, 6 * x ^ 5 + 15 * x ^ 4 + 10 * x ^ 3 - x = 0 := by decide
    exact key _
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hq : ((6 * (n : ℤ) ^ 5 + 15 * (n : ℤ) ^ 4 + 10 * (n : ℤ) ^ 3 - (n : ℤ) : ℤ) : ℚ) = ((30 * k : ℤ) : ℚ) := by
    rw [hk]
  push_cast at hq
  linarith
