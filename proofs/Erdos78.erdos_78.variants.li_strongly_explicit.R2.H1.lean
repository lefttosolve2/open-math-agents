import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2

open Filter Real ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2.H1 := by
  rintro ⟨C, hC, adj, hadj, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hadj, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  set L : ℕ := Nat.log 3 n
  have hpow : ((3 : ℕ) ^ L : ℕ) ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hpowr : (3 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : (L : ℝ) * Real.log 3 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowr
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hL : (L : ℝ) ≤ Real.log n := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hle : ((L ^ C : ℕ) : ℝ) ≤ (⌈(Real.log n) ^ (C : ℝ)⌉₊ : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg L) hL C) (Nat.le_ceil _)
  have hle' : L ^ C ≤ ⌈(Real.log n) ^ (C : ℝ)⌉₊ := by exact_mod_cast hle
  exact ⟨hn.1.mono hle', hn.2.mono hle'⟩
