import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
import Mathlib

-- Credit: @wqty123

open scoped Asymptotics
open Filter

lemma natlog2_le_two_log (p : ℕ) (hp : 1 < p) :
    (Nat.log 2 p : ℝ) ≤ 2 * Real.log p := by
  have hp0 : p ≠ 0 := by omega
  have hbase : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp0
  have hbaseR : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by exact_mod_cast hbase
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 p) hbaseR
  rw [Real.log_pow] at hlog
  have hhalf : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : 0 ≤ (Nat.log 2 p : ℝ) := Nat.cast_nonneg _
  have hhalfle : (Nat.log 2 p : ℝ) / 2 ≤ (Nat.log 2 p : ℝ) * Real.log 2 := by nlinarith
  have hle : (Nat.log 2 p : ℝ) / 2 ≤ Real.log p := hhalfle.trans hlog
  nlinarith

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  rintro ⟨C, N, h⟩
  refine Asymptotics.IsBigO.of_bound (4 * (C : ℝ) + 1) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hpg : 0 ≤ (primeGap n : ℝ) := Nat.cast_nonneg _
  have hg : 0 ≤ (Real.log (Nat.nth Nat.Prime n)) ^ 2 := sq_nonneg _
  rw [abs_of_nonneg hpg, abs_of_nonneg hg]
  set p := Nat.nth Nat.Prime n
  have hpprime : Nat.Prime p := Nat.prime_nth_prime n
  have hp : 1 < p := hpprime.one_lt
  have hnat := h n hn
  have hnatR : (primeGap n : ℝ) ≤ (C * Nat.log 2 p ^ 2 : ℕ) := by exact_mod_cast hnat
  have hnatR' : (primeGap n : ℝ) ≤ (C : ℝ) * (Nat.log 2 p : ℝ) ^ 2 := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hnatR
  have hl := natlog2_le_two_log p hp
  have hlpos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hlnn : 0 ≤ (Nat.log 2 p : ℝ) := Nat.cast_nonneg _
  have hsq : (Nat.log 2 p : ℝ) ^ 2 ≤ 4 * (Real.log (p : ℝ)) ^ 2 := by nlinarith [hl, hlnn, hlpos.le]
  have hscale : (C : ℝ) * (Nat.log 2 p : ℝ) ^ 2 ≤
      (4 * (C : ℝ) + 1) * (Real.log (p : ℝ)) ^ 2 := by
    have hc : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
    nlinarith [hsq, sq_nonneg (Real.log (p : ℝ)), hc]
  exact hnatR'.trans hscale
