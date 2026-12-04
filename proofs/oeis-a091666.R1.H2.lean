import OMAReductions.R_oeis_a091666_R1

-- Step oeis-a091666.R1.H2: hypothesis H2 of reduction oeis-a091666.R1

/-! RESEARCH ATTEMPT (local). Take K = 4. Mathlib Chebyshev bounds give N log 2 - log(N+1) <= psi(N) <= pi(N) log N. At N = n^4 this forces pi(n^4) >= n for n >= 4, so the (n-1)-th prime (0-based) is at most n^4 and log(primeAt n) <= 4 log n. -/

theorem OMA.solution : OMA.R_oeis_a091666_R1.H2 := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hlogN : Real.log ((n ^ 4 : ℕ) : ℝ) = 4 * Real.log n := by
    push_cast; rw [Real.log_pow]; norm_num
  have key : n ≤ Nat.primeCounting (n ^ 4) := by
    by_contra h0
    have h := not_le.mp h0
    have h1 := Chebyshev.psi_ge (n ^ 4)
    have h2 := Chebyshev.psi_le_primeCounting_mul_log (n ^ 4)
    have hlogN0 : 0 ≤ Real.log ((n ^ 4 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have h3 : ((Nat.primeCounting (n ^ 4) : ℕ) : ℝ) ≤ n := by exact_mod_cast h.le
    have h4 : ((Nat.primeCounting (n ^ 4) : ℕ) : ℝ) * Real.log ((n ^ 4 : ℕ) : ℝ)
        ≤ n * Real.log ((n ^ 4 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h3 hlogN0
    have hlogn : Real.log n ≤ n := Real.log_le_self (by positivity)
    have hlogn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    have hlog1 : Real.log (((n ^ 4 : ℕ) : ℝ) + 1) ≤ Real.log 2 + 4 * Real.log n := by
      have hpos : (0:ℝ) < ((n ^ 4 : ℕ) : ℝ) := by
        have : 0 < n ^ 4 := by positivity
        exact_mod_cast this
      have hle : ((n ^ 4 : ℕ) : ℝ) + 1 ≤ 2 * ((n ^ 4 : ℕ) : ℝ) := by
        have : (1:ℝ) ≤ ((n ^ 4 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        linarith
      calc Real.log (((n ^ 4 : ℕ) : ℝ) + 1) ≤ Real.log (2 * ((n ^ 4 : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log 2 + 4 * Real.log n := by
            rw [Real.log_mul (by norm_num) hpos.ne', hlogN]
    have hl2 := Real.log_two_gt_d9
    have hl2' := Real.log_two_lt_d9
    rw [hlogN] at h4 h2
    have h7 : ((n ^ 4 : ℕ) : ℝ) * Real.log 2 - Real.log (((n ^ 4 : ℕ) : ℝ) + 1)
        ≤ (n : ℝ) * (4 * Real.log n) := by
      have := Chebyshev.psi_ge (n ^ 4)
      linarith
    have hN : ((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 4 := by push_cast; ring
    rw [hN] at h7 hlog1
    have h5 : (n : ℝ) * (4 * Real.log n) ≤ (n : ℝ) * (4 * n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h9 : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h6 : (n : ℝ) ^ 2 * 16 ≤ (n : ℝ) ^ 4 := by
      have : (16:ℝ) ≤ (n:ℝ) ^ 2 := by nlinarith
      nlinarith
    have h8 : (n : ℝ) ^ 4 * 0.6931471803 ≤ (n : ℝ) ^ 4 * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2.le (by positivity)
    have h10 : (0:ℝ) ≤ (n : ℝ) ^ 4 := by positivity
    nlinarith
  have hcount : Nat.primeCounting (n ^ 4) = Nat.count Nat.Prime (n ^ 4 + 1) := rfl
  have hlt : Nat.nth Nat.Prime (n - 1) < n ^ 4 + 1 :=
    Nat.nth_lt_of_lt_count (by omega)
  have hp := (Nat.prime_nth_prime (n - 1)).pos
  show Real.log ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ≤ 4 * Real.log n
  calc Real.log ((Nat.nth Nat.Prime (n - 1) : ℕ) : ℝ) ≤ Real.log ((n ^ 4 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp)
          (by exact_mod_cast (by omega : Nat.nth Nat.Prime (n - 1) ≤ n ^ 4))
    _ = 4 * Real.log n := hlogN
