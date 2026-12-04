import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1

open Filter Asymptotics

lemma OMA.key142 (C : ℕ) : ∀ᶠ L : ℕ in atTop, (3 * L + 3) ^ C ≤ 2 ^ L := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (show (1:ℝ) < 2 by norm_num)
  have hb := h.bound (show (0:ℝ) < 1 / 6 ^ C by positivity)
  filter_upwards [hb, eventually_ge_atTop 1] with L hL hL1
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, abs_two] at hL
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have : ((3 * L + 3 : ℕ) : ℝ) ^ C ≤ (2:ℝ) ^ L := by
    calc ((3 * L + 3 : ℕ) : ℝ) ^ C ≤ (6 * L : ℝ) ^ C := by
          gcongr; push_cast; linarith
      _ = 6 ^ C * (L : ℝ) ^ C := by rw [mul_pow]
      _ ≤ 6 ^ C * (1 / 6 ^ C * 2 ^ L) := by gcongr
      _ = 2 ^ L := by field_simp
  exact_mod_cast this

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1.H2 := by
  intro C J
  obtain ⟨K, hK⟩ := eventually_atTop.mp (OMA.key142 C)
  filter_upwards [eventually_ge_atTop (2 ^ (max K J))] with m hm
  have hm0 : m ≠ 0 := by have := Nat.one_le_two_pow (n := max K J); omega
  have hL : max K J ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  set L := Nat.log 2 m
  have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
  refine ⟨3 * L + 3, by omega, ?_, ?_⟩
  · calc m ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left hlt.le 3
      _ = 2 ^ (3 * L + 3) := by rw [← pow_mul]; ring_nf
  · exact (hK L (by omega)).trans hle
