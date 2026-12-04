import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

open Filter Erdos853

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  set M : ℕ := Nat.ceil (max 0 C)
  obtain ⟨N, hN⟩ := h M
  refine eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
  dsimp only
  intro hpos heven hfirst hprev
  have hgnat : M * (Nat.log 2 n + 1) ≤ primeGap (n + 1) :=
    hN n (le_trans (le_max_left _ _) hn) hpos heven hfirst hprev
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_real : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast le_of_lt hlt
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) hlt_real
  rw [Real.log_pow] at hlog_le
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog_bound : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have h1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le_one (Nat.cast_nonneg _)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC_le_M : C ≤ (M : ℝ) := le_trans (le_max_right 0 C) (Nat.le_ceil _)
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hcast : ((M * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ (primeGap (n + 1) : ℝ) := by
    exact_mod_cast hgnat
  push_cast at hcast
  calc
    C * Real.log (n : ℝ) ≤ (M : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le_M hlog_nonneg
    _ ≤ (M : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
      have : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by simpa using hlog_bound
      exact mul_le_mul_of_nonneg_left this hM_nonneg
    _ ≤ (primeGap (n + 1) : ℝ) := hcast
