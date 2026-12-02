import OMAReductions.R_mo_91375_R1
import Mathlib

open OMA.S_mo_91375

theorem OMA.solution : OMA.R_mo_91375_R1.H1 := by
  intro hcore
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hjR : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj0 : 0 < j := by exact_mod_cast hjR
  have hjε : 2 ≤ ε * j := by rw [div_lt_iff₀ hε] at hj; linarith
  filter_upwards [hcore j hj0, Filter.eventually_ge_atTop 1] with k hk hk1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlog0 : 0 ≤ Real.log k := Real.log_nonneg hkR
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (mul_nonneg (by linarith) hlog0)]
  have h2 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2R : (2 : ℝ) ^ Nat.log 2 k ≤ k := by exact_mod_cast h2
  have hl := Real.log_le_log (by positivity) h2R
  rw [Real.log_pow] at hl
  have hl2 := Real.log_two_gt_d9
  have hL0 : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
  have hL : (Nat.log 2 k : ℝ) ≤ 2 * Real.log k := by nlinarith
  have hR : (j : ℝ) * (leastTerms k : ℝ) ≤ (k : ℝ) * (Nat.log 2 k : ℝ) := by exact_mod_cast hk
  have hkL : (k : ℝ) * (Nat.log 2 k : ℝ) ≤ (k : ℝ) * (2 * Real.log k) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hT0 : (0 : ℝ) ≤ leastTerms k := Nat.cast_nonneg _
  have hkl0 : 0 ≤ (k : ℝ) * Real.log k := mul_nonneg (by linarith) hlog0
  nlinarith
