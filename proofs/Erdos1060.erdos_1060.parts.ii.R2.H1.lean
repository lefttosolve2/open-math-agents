import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R2

open Filter Asymptotics Finset Real

open scoped ArithmeticFunction.sigma

namespace A7E1060

lemma natlog_le (n : ℕ) (hn : 2 ≤ n) : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 3 * Real.log n := by
  set L : ℕ := Nat.log 2 n with hL
  have hL1 : 1 ≤ L := by
    rw [hL]
    exact Nat.log_pos (by norm_num) hn
  have hpow : ((2 : ℕ) ^ L : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr
  have h2 := Real.log_two_gt_d9
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  nlinarith

end A7E1060

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R2.H1 := by
  rintro ⟨C, K, h⟩
  refine ⟨(C : ℝ), ?_⟩
  apply Asymptotics.IsBigO.of_bound ((K : ℝ) * 3 ^ C)
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have h1 := h n
  have h1r : ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℝ) + 1) ^ C := by
    exact_mod_cast h1
  have h2 := A7E1060.natlog_le n hn
  calc ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℝ) + 1) ^ C := h1r
    _ ≤ (K : ℝ) * (3 * Real.log n) ^ C := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) h2 C
    _ = (K : ℝ) * 3 ^ C * Real.log n ^ C := by rw [mul_pow]; ring
