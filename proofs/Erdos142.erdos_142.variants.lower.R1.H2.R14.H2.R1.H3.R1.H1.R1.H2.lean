import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# A scale N with N ≤ exp(2^j) and (log₂ 4N)^3 ≥ 4 · 2^(2j)

Step H2 of reduction R1.H2.R14.H2.R1.H3.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for every
B, eventually in j, there is N > 0 with B ≤ 4N, N ≤ exp(2^j) and 4 · 2^(2j) ≤ (⌊log₂(4N)⌋)^3.
Elementary.

Proof. take N = 2^(2^j). Then N ≤ e^(2^j), ⌊log₂(4N)⌋ = 2^j + 2 and (2^j + 2)^3 ≥ 2^(3j) ≥ 4 ·
2^(2j) for j ≥ 2; and 4N > 2^j > j ≥ B.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1.H2 := by
  intro B
  filter_upwards [Filter.eventually_ge_atTop 2, Filter.eventually_ge_atTop B] with j hj hjB
  refine ⟨2 ^ (2 ^ j), by positivity, ?_, ?_, ?_⟩
  · have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 ^ j < 2 ^ (2 ^ j) := Nat.pow_lt_pow_right (by norm_num) h1
    omega
  · have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    push_cast
    calc (2 : ℝ) ^ (2 ^ j) ≤ Real.exp 1 ^ (2 ^ j) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp ((2 : ℝ) ^ j) := by
        rw [← Real.exp_nat_mul, mul_one]
        norm_num
  · have hlog : Nat.log 2 (4 * 2 ^ (2 ^ j)) = 2 ^ j + 2 := by
      rw [show 4 * 2 ^ (2 ^ j) = 2 ^ (2 ^ j + 2) by ring]
      exact Nat.log_pow (by norm_num) _
    rw [hlog]
    have h4 : 4 ≤ 2 ^ j :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    calc 4 * 2 ^ (2 * j) = 4 * (2 ^ j * 2 ^ j) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ j * (2 ^ j * 2 ^ j) := Nat.mul_le_mul_right _ h4
      _ = (2 ^ j) ^ 3 := by ring
      _ ≤ (2 ^ j + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
