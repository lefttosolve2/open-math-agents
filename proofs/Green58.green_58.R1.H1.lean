import OMAReductions.R_Green58_green_58_R1
import Mathlib

open scoped Pointwise

theorem OMA.solution : OMA.R_Green58_green_58_R1.H1 := by
  intro hcore
  have key : ∀ (N k : ℕ), (N : ℝ) ^ (0.49 : ℝ) ≤ (k : ℝ) → N ^ 49 ≤ k ^ 100 := by
    intro N k h
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) h 100
    rw [← Real.rpow_natCast ((N : ℝ) ^ (0.49 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg N)] at h1
    have e : (0.49 : ℝ) * ((100 : ℕ) : ℝ) = ((49 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast] at h1
    exact_mod_cast h1
  filter_upwards [hcore] with N hN
  intro A hA B hB hAc hBc
  exact hN A hA B hB (key N A.card hAc) (key N B.card hBc)
