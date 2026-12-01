import OMAReductions.R_oeis_a391118_R1
import Mathlib

/-!
# Proof of `oeis-a391118.R1.H1`

Bridge: take the same exponent as a real number. `Nat.log 3 n ≤ logb 3 n = log n / log 3 ≤ log n`
because `log 3 > 1` and `log n ≥ 0`, so `(Nat.log 3 n)^C ≤ (log n)^C`.
-/

open OMA.S_oeis_a391118 in
theorem OMA.solution : OMA.R_oeis_a391118_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun n hn b hb hb'' => ?_⟩
  obtain ⟨b', hb', hlt, hle⟩ := hC n hn b hb hb''
  refine ⟨b', hb', hlt, ?_⟩
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have key : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
    have h := Real.natLog_le_logb n 3
    rw [Real.logb] at h
    push_cast at h
    exact h.trans (div_le_self hl hlog3.le)
  rw [Real.rpow_natCast]
  calc ((b' - b : ℕ) : ℝ) ≤ ((Nat.log 3 n ^ C : ℕ) : ℝ) := by exact_mod_cast hle
    _ = ((Nat.log 3 n : ℕ) : ℝ) ^ C := by push_cast; ring
    _ ≤ Real.log n ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) key C
