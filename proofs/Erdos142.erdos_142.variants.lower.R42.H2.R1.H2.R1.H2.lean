import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R42.H2.R1.H2.R1.H2
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1_H2_R1.H2 := by
  intro C
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ C / 2 ^ L < 2 / 10 ^ C :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (L0 + 1), fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow hj
  have hL : L0 + 1 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  have hjlt : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have hjge : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hlog : Nat.log 2 (4 * j ^ 2 * (j + 1)) ≤ 3 * Nat.log 2 j + 5 := by
    have h1 : 4 * j ^ 2 * (j + 1) < 2 ^ (3 * Nat.log 2 j + 6) := by
      have h2 : j + 1 ≤ 2 ^ (Nat.log 2 j + 1) := hjlt
      have h3 : j ^ 2 ≤ (2 ^ (Nat.log 2 j + 1)) ^ 2 := Nat.pow_le_pow_left hjlt.le 2
      calc 4 * j ^ 2 * (j + 1) ≤ 4 * (2 ^ (Nat.log 2 j + 1)) ^ 2 * 2 ^ (Nat.log 2 j + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h3) h2
        _ = 2 ^ (3 * Nat.log 2 j + 5) := by ring
        _ < 2 ^ (3 * Nat.log 2 j + 6) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hne : 4 * j ^ 2 * (j + 1) ≠ 0 :=
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hj1 2)) (Nat.succ_pos j)).ne'
    have h4 := Nat.log_lt_of_lt_pow hne h1
    omega
  have hreal := hL0 (Nat.log 2 j) (by omega)
  have h10 : ((10 * Nat.log 2 j) ^ C : ℝ) ≤ 2 ^ (Nat.log 2 j + 1) := by
    have h2pos : (0 : ℝ) < 2 ^ Nat.log 2 j := by positivity
    have h10pos : (0 : ℝ) < 10 ^ C := by positivity
    rw [div_lt_div_iff₀ h2pos h10pos] at hreal
    rw [mul_pow, pow_succ]
    nlinarith [hreal]
  have hnat : (10 * Nat.log 2 j) ^ C ≤ 2 ^ (Nat.log 2 j + 1) := by exact_mod_cast h10
  calc (Nat.log 2 (4 * j ^ 2 * (j + 1)) + 2) ^ C ≤ (10 * Nat.log 2 j) ^ C :=
        Nat.pow_le_pow_left (by omega) C
    _ ≤ 2 ^ (Nat.log 2 j + 1) := hnat
    _ = 2 * 2 ^ Nat.log 2 j := by ring
    _ ≤ 2 * j := Nat.mul_le_mul_left 2 hjge
