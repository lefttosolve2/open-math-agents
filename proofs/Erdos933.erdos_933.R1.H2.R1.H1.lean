import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro h C hC hinf
  set M : ℕ := Nat.floor C
  have hM_le : (M : ℝ) ≤ C := Nat.floor_le (le_of_lt hC)
  have hC_lt : C < (M : ℝ) + 1 := Nat.lt_floor_add_one C
  have hlog3 : ∀ n : ℕ, 2 ≤ n → (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    intro n hn
    have hpow : (3 : ℕ) ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 (by omega)
    have hpow_r : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog
    have h1 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    have h2 : (Nat.log 3 n : ℝ) * 1 ≤ (Nat.log 3 n : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  have hlog2 : ∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlt_r : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast le_of_lt hlt
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hlt_r
    rw [Real.log_pow] at hlog
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
    linarith
  have hpre : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (max N 2)
    have hn2 : 2 ≤ n := by omega
    refine ⟨n, by omega, ?_⟩
    have hn_ineq : C * (n : ℝ) * Real.log (n : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hn_mem
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hstep : ((M * n * Nat.log 3 n : ℕ) : ℝ) <
        ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      calc
        (M : ℝ) * (n : ℝ) * (Nat.log 3 n : ℝ)
            ≤ (M : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left (hlog3 n hn2) (by positivity)
        _ ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
              have h1 : (M : ℝ) * (n : ℝ) ≤ C * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg n)
              exact mul_le_mul_of_nonneg_right h1 hlog_nonneg
        _ < ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hn_ineq
    exact_mod_cast hstep
  have hpost := h M hpre
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn_ge, hn_lt⟩ := hpost (max (N + 1) 2)
  have hn2 : 2 ≤ n := by omega
  refine ⟨n, ?_, by omega⟩
  have hn_lt_r : (((M + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by
    exact_mod_cast hn_lt
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC2 : C + 1 ≤ ((M + 2 : ℕ) : ℝ) := by
    push_cast
    linarith
  calc
    (C + 1) * (n : ℝ) * Real.log (n : ℝ)
        ≤ ((M + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
          have h1 : (C + 1) * (n : ℝ) ≤ ((M + 2 : ℕ) : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_right h1 hlog_nonneg
    _ ≤ ((M + 2 : ℕ) : ℝ) * (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hlog2 n hn2) (by positivity)
    _ = (((M + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
          push_cast
          ring
    _ < ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := hn_lt_r
