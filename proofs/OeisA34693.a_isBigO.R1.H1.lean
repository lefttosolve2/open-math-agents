import OMAReductions.R_OeisA34693_a_isBigO_R1
import Mathlib

/-!
# Proof of `OeisA34693.a_isBigO.R1.H1`

Bridge: for `n ≥ 16`, `L(n) ≤ 2 log n` and `L(L(n)) ≤ 4 log log n` (with `L = Nat.log 2`),
so `a(n) ≤ 8C log n log log n` eventually.
-/

namespace A34693Bridge

lemma natlog_le (m : ℕ) (hm : m ≠ 0) : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
  have h := Nat.pow_log_le_self 2 hm
  have h' : ((2:ℝ)) ^ (Nat.log 2 m) ≤ (m:ℝ) := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow] at this

end A34693Bridge

open Filter in
theorem OMA.solution : OMA.R_OeisA34693_a_isBigO_R1.H1 := by
  rintro ⟨C, N, hC⟩
  have l2 := Real.log_two_gt_d9
  have e1 := Real.exp_one_lt_d9
  apply Asymptotics.IsBigO.of_bound (8 * (C:ℝ))
  filter_upwards [eventually_ge_atTop (max N 16)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn16 : 16 ≤ n := le_of_max_le_right hn
  set A := Nat.log 2 n with hA
  set B := Nat.log 2 A with hB
  have hA4 : 4 ≤ A := by
    rw [hA]
    exact Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlogn : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn16)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hLpos : 0 < Real.log n := by linarith
  have hexp : Real.exp 1 ≤ Real.log n := by linarith
  have hll : 1 ≤ Real.log (Real.log n) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have a1 := A34693Bridge.natlog_le n (by omega)
  have b1 := A34693Bridge.natlog_le A (by omega)
  have hApos : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hAle : (A:ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]; exact a1
  have hlogA : Real.log A ≤ Real.log (Real.log n) - Real.log (Real.log 2) := by
    rw [← Real.log_div hLpos.ne' (by linarith)]
    exact Real.log_le_log hApos hAle
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log 2 by linarith)
    have hinv : (Real.log 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hA2 : (A:ℝ) ≤ 2 * Real.log n := by nlinarith
  have hB4 : (B:ℝ) ≤ 4 * Real.log (Real.log n) := by
    have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
    nlinarith
  have hc := hC n hnN
  have hcR : (OeisA34693.a n : ℝ) ≤ (C:ℝ) * A * B := by exact_mod_cast hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity)]
  have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have hB0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
  calc (OeisA34693.a n : ℝ) ≤ (C:ℝ) * A * B := hcR
    _ ≤ (C:ℝ) * (2 * Real.log n) * (4 * Real.log (Real.log n)) := by gcongr
    _ = 8 * C * (Real.log n * Real.log (Real.log n)) := by ring
