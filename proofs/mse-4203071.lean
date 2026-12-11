import OMAStatements.S_mse_4203071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4203071.main := by
  intro k
  have h3 : ((3 : ℕ) : ℤ) ∣ 15 * k ^ 7 + 21 * k ^ 5 + 70 * k ^ 3 - k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    generalize (k : ZMod 3) = y
    revert y
    decide
  have h5 : ((5 : ℕ) : ℤ) ∣ 15 * k ^ 7 + 21 * k ^ 5 + 70 * k ^ 3 - k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    generalize (k : ZMod 5) = y
    revert y
    decide
  have h7 : ((7 : ℕ) : ℤ) ∣ 15 * k ^ 7 + 21 * k ^ 5 + 70 * k ^ 3 - k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    generalize (k : ZMod 7) = y
    revert y
    decide
  push_cast at h3 h5 h7
  have h105 : (105 : ℤ) ∣ 15 * k ^ 7 + 21 * k ^ 5 + 70 * k ^ 3 - k := by omega
  obtain ⟨q, hq⟩ := h105
  refine ⟨q, ?_⟩
  have hq' : (105 : ℚ) * q = 15 * (k : ℚ) ^ 7 + 21 * (k : ℚ) ^ 5 + 70 * (k : ℚ) ^ 3 - k := by exact_mod_cast hq.symm
  linarith
