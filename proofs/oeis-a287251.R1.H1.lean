import OMAReductions.R_oeis_a287251_R1
import Mathlib

open OMA.S_oeis_a287251

theorem OMA.solution : OMA.R_oeis_a287251_R1.H1 := by
  rintro ⟨k, hk, C, N, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), N + 1, fun n hn hev => ?_⟩
  have log3le : ∀ m : ℕ, 0 < m → (Nat.log 3 m : ℝ) ≤ Real.log m := by
    intro m hm
    have h3 : 3 ^ Nat.log 3 m ≤ m := Nat.pow_log_le_self 3 hm.ne'
    have h3R : (3 : ℝ) ^ Nat.log 3 m ≤ m := by exact_mod_cast h3
    have := Real.log_le_log (by positivity) h3R
    rw [Real.log_pow] at this
    have hl3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have hL0 : (0 : ℝ) ≤ Nat.log 3 m := Nat.cast_nonneg _
    nlinarith
  rw [Real.rpow_natCast]
  have hR : (preimageCount n : ℝ) ≤ (C : ℝ) * (Nat.log 3 n : ℝ) ^ k := by
    exact_mod_cast h n (by omega) hev
  have hle := pow_le_pow_left₀ (Nat.cast_nonneg _) (log3le n (by omega)) k
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  nlinarith
