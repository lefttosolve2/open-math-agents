import OMAReductions.R_erdos_222_R1

theorem OMA.solution : OMA.R_erdos_222_R1.H2 := by
  refine ⟨5, fun n hn => ?_⟩
  set x := Nat.sqrt n
  have hx_le : x ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hx_lt : n < (x + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  set r := n - x ^ 2
  have hr_eq : x ^ 2 + r = n := by omega
  have hr_le : r ≤ 2 * x := by
    have : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
    omega
  set a := Nat.sqrt r
  have ha_le : a ^ 2 ≤ r := by simpa [sq] using Nat.sqrt_le r
  have ha_lt : r < (a + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt r
  refine ⟨x, a + 1, ?_, ?_⟩
  · omega
  · have hnat_le : x ^ 2 + (a + 1) ^ 2 ≤ n + 2 * a + 1 := by
      have : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
      omega
    have hreal_le : ((x ^ 2 + (a + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) + (2 * (a : ℝ) + 1) := by
      have hcast : ((x ^ 2 + (a + 1) ^ 2 : ℕ) : ℝ) ≤ ((n + 2 * a + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      push_cast at hcast ⊢
      linarith
    have ha4_nat : a ^ 4 ≤ 4 * n := by
      have h1 : a ^ 4 = (a ^ 2) ^ 2 := by ring
      have h2 : (a ^ 2) ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left (le_trans ha_le hr_le) 2
      have h3 : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      nlinarith
    have ha4 : (a : ℝ) ^ 4 ≤ 4 * (n : ℝ) := by exact_mod_cast ha4_nat
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow4 : (2 * (a : ℝ) + 1) ^ 4 ≤ (5 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
      have hrhs : (5 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 625 * (n : ℝ) := by
        rw [mul_pow]
        have hrp : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          norm_num
        rw [hrp]
        ring
      rw [hrhs]
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      by_cases ha1 : (a : ℝ) ≤ 1
      · have hle3 : 2 * (a : ℝ) + 1 ≤ 3 := by linarith
        have h34 : (2 * (a : ℝ) + 1) ^ 4 ≤ (3 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hle3 4
        linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
      · push_neg at ha1
        have hle3a : 2 * (a : ℝ) + 1 ≤ 3 * (a : ℝ) := by linarith
        have h3a4 : (2 * (a : ℝ) + 1) ^ 4 ≤ (3 * (a : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hle3a 4
        have : (3 * (a : ℝ)) ^ 4 = 81 * (a : ℝ) ^ 4 := by ring
        linarith
    have hbound : 2 * (a : ℝ) + 1 ≤ 5 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) ?_ hpow4
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith
