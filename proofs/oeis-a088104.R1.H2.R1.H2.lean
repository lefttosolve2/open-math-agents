import OMAReductions.R_oeis_a088104_R1_H2_R1
import Mathlib

/-!
prime(n) <= 100 (n-1)^2 for n >= 2. With m = n - 1 and N = 100 m^2, Chebyshev's lower bound
pi(N) >= (N log 2 - log (N+1)) / log N from Mathlib gives pi(N) >= m + 1 (using log m <= m - 1 and
log (N+1) <= log (128 m^2) = 7 log 2 + 2 log m), so the m-th prime (0-indexed) is at most N.
-/

namespace OMA.P_oeis_a088104_R1_H2_R1_H2

open Real

theorem key (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) + 1 ≤ Nat.primeCounting (100 * m ^ 2) := by
  have hpi := Chebyshev.pi_ge (100 * m ^ 2)
  refine le_trans ?_ hpi
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have ht0 : 0 ≤ Real.log m := Real.log_nonneg hm'
  have ht1 : Real.log m ≤ m - 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < m); linarith
  have hmpos : (0:ℝ) < m := by linarith
  have hN : ((100 * m ^ 2 : ℕ) : ℝ) = 100 * (m:ℝ) ^ 2 := by push_cast; ring
  rw [hN]
  -- log (100 m^2) ≤ 7 log 2 + 2 log m
  have hlogN : Real.log (100 * (m:ℝ) ^ 2) ≤ 7 * Real.log 2 + 2 * Real.log m := by
    have : Real.log (128 * (m:ℝ) ^ 2) = 7 * Real.log 2 + 2 * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; ring
    rw [← this]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogN1 : Real.log (100 * (m:ℝ) ^ 2 + 1) ≤ 7 * Real.log 2 + 2 * Real.log m := by
    have : Real.log (128 * (m:ℝ) ^ 2) = 7 * Real.log 2 + 2 * Real.log m := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; push_cast; ring
    rw [← this]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlogpos : 0 < Real.log (100 * (m:ℝ) ^ 2) := Real.log_pos (by nlinarith)
  rw [le_div_iff₀ hlogpos]
  have h1 : ((m:ℝ) + 1) * Real.log (100 * (m:ℝ) ^ 2) ≤ ((m:ℝ) + 1) * (7 * Real.log 2 + 2 * Real.log m) :=
    mul_le_mul_of_nonneg_left hlogN (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left ht1 (by linarith : (0:ℝ) ≤ m + 2)]

theorem H2' : ∀ n : ℕ, 2 ≤ n → Nat.nth Nat.Prime (n - 1) ≤ 100 * (n - 1) ^ 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hk := key m (by omega)
  have hk' : m + 1 ≤ Nat.primeCounting (100 * m ^ 2) := by exact_mod_cast hk
  have : m < Nat.count Nat.Prime (100 * m ^ 2 + 1) := by
    have : Nat.primeCounting (100 * m ^ 2) = Nat.count Nat.Prime (100 * m ^ 2 + 1) := rfl
    omega
  have := Nat.nth_lt_of_lt_count this
  omega

end OMA.P_oeis_a088104_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a088104_R1_H2_R1.H2 :=
  OMA.P_oeis_a088104_R1_H2_R1_H2.H2'
