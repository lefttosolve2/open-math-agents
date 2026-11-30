import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R1_H1_R2.H2 := by
  intro C
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (C + 1)
    (show (1 : ℝ) < 2 by norm_num)).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨max N (max C (4 ^ C)), fun m hm => ?_⟩
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hmC : max C (4 ^ C) ≤ m := le_trans (le_max_right _ _) hm
  have hC : C ≤ m := le_trans (le_max_left _ _) hmC
  have hfour : 4 ^ C ≤ m := le_trans (le_max_right _ _) hmC
  have hr := (div_lt_iff₀ (show (0 : ℝ) < 2 ^ m by positivity)).mp (hN m hmN)
  have hpow : m ^ (C + 1) ≤ 2 ^ m := by
    exact_mod_cast (by simpa using hr.le : (m : ℝ) ^ (C + 1) ≤ 2 ^ m)
  calc
    (3 * m + C) ^ C ≤ (4 * m) ^ C := Nat.pow_le_pow_left (by omega) _
    _ = 4 ^ C * m ^ C := mul_pow _ _ _
    _ ≤ m * m ^ C := Nat.mul_le_mul_right _ hfour
    _ = m ^ (C + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ m := hpow
