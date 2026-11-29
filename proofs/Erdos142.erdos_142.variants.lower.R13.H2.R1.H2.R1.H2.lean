import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Take m = M + 3 (log2 j + 1): then 2 to the m exceeds j cubed, and m to the C is at most 4 to the C times (log2 j) to the C, which is eventually below 2 to the log2 j, hence below j.

lemma oma_poly_le_two_pow (C : ℕ) : ∃ L : ℕ, ∀ l : ℕ, L ≤ l → 4 ^ C * l ^ C ≤ 2 ^ l := by
  have h3 : (0 : ℝ) < 1 / (4 : ℝ) ^ C := by positivity
  have hA := (tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds h3)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hA
  refine ⟨L, fun l hl => ?_⟩
  have h := hL l hl
  have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  rw [div_lt_iff₀ h2] at h
  have h4 : (0 : ℝ) < (4 : ℝ) ^ C := by positivity
  have h5 : (4 : ℝ) ^ C * (l : ℝ) ^ C < (2 : ℝ) ^ l := by
    have := mul_lt_mul_of_pos_left h h4
    have e : (4 : ℝ) ^ C * (1 / (4 : ℝ) ^ C * (2 : ℝ) ^ l) = (2 : ℝ) ^ l := by
      field_simp
    linarith
  exact_mod_cast h5.le

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2 := by
  intro C M
  obtain ⟨L, hL⟩ := oma_poly_le_two_pow C
  refine Filter.eventually_atTop.mpr ⟨2 ^ (L + M + 3), fun j hj => ?_⟩
  have hj0 : j ≠ 0 := by
    have : 0 < 2 ^ (L + M + 3) := by positivity
    omega
  have hl : L + M + 3 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  refine ⟨M + 3 * (Nat.log 2 j + 1), by omega, ?_, ?_⟩
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j
    have h2 : j ^ 3 < (2 ^ (Nat.log 2 j).succ) ^ 3 :=
      Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : (2 ^ (Nat.log 2 j).succ) ^ 3 = 2 ^ (3 * (Nat.log 2 j + 1)) := by
      rw [← pow_mul, Nat.succ_eq_add_one, mul_comm]
    have h4 : 2 ^ (3 * (Nat.log 2 j + 1)) ≤ 2 ^ (M + 3 * (Nat.log 2 j + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h1 := hL (Nat.log 2 j) (by omega)
    have h2 := Nat.pow_log_le_self 2 hj0
    have h3 : (M + 3 * (Nat.log 2 j + 1)) ^ C ≤ (4 * Nat.log 2 j) ^ C :=
      Nat.pow_le_pow_left (by omega) C
    rw [mul_pow] at h3
    omega
