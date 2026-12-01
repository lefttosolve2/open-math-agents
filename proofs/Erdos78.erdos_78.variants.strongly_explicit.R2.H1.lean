import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2

open Filter Real ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2.H1 := by
  rintro ⟨C, hC, adj, hadj, N, hN⟩
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / ((C : ℝ) * Real.log 2), by positivity, adj, hadj, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  apply hN n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  set L : ℕ := Nat.log 2 n
  have hpow : ((2 : ℕ) ^ L : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr
  set x : ℝ := 1 / ((C : ℝ) * Real.log 2) * Real.log n
  have hx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hCx : (C : ℝ) * x = Real.log n / Real.log 2 := by
    simp only [x]; field_simp
  have hL : (L : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hl2]; exact hlog
  have : (L : ℝ) ≤ (C : ℝ) * (⌈x⌉₊ : ℝ) := by
    calc (L : ℝ) ≤ (C : ℝ) * x := by rw [hCx]; exact hL
      _ ≤ (C : ℝ) * (⌈x⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hx hCr.le
  exact_mod_cast this
