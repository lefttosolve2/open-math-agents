import OMAReductions.R_oeis_a287247_R1
import Mathlib

open OMA.S_oeis_a287247

lemma OMA.P_oeis_a287247_R1_H1.natlog_le (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  have hpow : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hpowR : ((3 : ℝ)) ^ Nat.log 3 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem OMA.solution : OMA.R_oeis_a287247_R1.H1 := by
  rintro ⟨k, hk, C, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), fun n he hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hb := h n he hn
  have hbR : (preimCount n : ℝ) ≤ (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := by
    exact_mod_cast hb
  have hl := OMA.P_oeis_a287247_R1_H1.natlog_le n hn1
  rw [Real.rpow_natCast]
  calc (preimCount n : ℝ) ≤ (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := hbR
    _ ≤ (C : ℝ) * (Real.log n) ^ k := by
      gcongr
