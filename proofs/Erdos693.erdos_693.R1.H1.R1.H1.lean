import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1
import Mathlib

/-!
# Erdos693.erdos_693.R1.H1.R1.H1: grid crossings give the quotient window

Same C. For m = B t the hypotheses become those of the grid statement, which gives q, d with
n < d ≤ 2n - 1 and m < q d ≤ m + B; then m / q < d ≤ (m + B) / q. Also Nat.log 3 n ≤ log n.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
  obtain ⟨B, hB3, hBC, hgrid⟩ := hn
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hL : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
    have h1 : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
    have h2 : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    have h0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨B, hB3, ?_, ?_⟩
  · have h1 : (B : ℝ) ≤ ((Nat.log 3 n : ℕ) : ℝ) ^ C := by exact_mod_cast hBC
    exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hL C)
  · intro m hBm hlt hle
    obtain ⟨t, rfl⟩ := hBm
    have h1 : (B + 1) * (n + 1) ≤ B * t := by
      have : B + 1 ≤ B * t / (n + 1) := hlt
      have := (Nat.le_div_iff_mul_le (by omega)).mp this
      exact this
    obtain ⟨q, d, hq0, hqn, hnd, hd2, hlo, hhi⟩ := hgrid t h1 hle
    refine ⟨q, hq0, hqn, ?_⟩
    have hdiv1 : B * t / q < d := (Nat.div_lt_iff_lt_mul hq0).mpr (by rw [mul_comm d q]; exact hlo)
    have hdiv2 : d ≤ (B * t + B) / q := (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm d q]; exact hhi)
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    omega
