import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1
import Mathlib

/-!
# Grid incidence conversion to quotient-crossing and real-log width bounds

Using `1 ≤ Real.log 3`, we have `(Nat.log 3 n : ℝ) ≤ Real.log n` for `1 ≤ n`, transferring
`B ≤ (Nat.log 3 n) ^ C` to `(B : ℝ) ≤ (Real.log n) ^ C`. Given `m = B * t` with
`B < m / (n + 1)` and `m + B ≤ n ^ 2 - 1`, any grid point `(q, d)` with `0 < q < n`,
`n < d ≤ 2 * n - 1`, and `B * t < q * d ≤ B * t + B` satisfies
`max n (m / q) < d ≤ min (2 * n - 1) ((m + B) / q)`.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  obtain ⟨B, hB3, hBle, hgrid⟩ := hn
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hnatlog : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 (by omega : n ≠ 0)
    have h1 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 n)]
  have hBR : (B : ℝ) ≤ (Real.log (n : ℝ)) ^ C := by
    have h1 : (B : ℝ) ≤ ((Nat.log 3 n : ℕ) : ℝ) ^ C := by exact_mod_cast hBle
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog C)
  refine ⟨B, hB3, hBR, fun m hmB hdiv hmle => ?_⟩
  obtain ⟨t, rfl⟩ := hmB
  have hBt_ge : (B + 1) * (n + 1) ≤ B * t :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp (by omega : B + 1 ≤ B * t / (n + 1))
  obtain ⟨q, d, hq0, hqn, hnd, hd2n, hlo, hhi⟩ := hgrid t hBt_ge hmle
  refine ⟨q, hq0, hqn, ?_⟩
  have hdiv_lt : B * t / q < d := by
    have hmul : q * (B * t / q) ≤ B * t := Nat.mul_div_le (B * t) q
    nlinarith
  have hd_le_div : d ≤ (B * t + B) / q :=
    (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm]; exact hhi)
  omega
