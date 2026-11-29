import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R3.H3.R1
-- Credit: @josusanmartin
-- If every element of S exceeds a bound depending on K, each factor is at most 1 + 1 / (1000 K), and by Bernoulli the product of at most K such factors is at most 1000 / 999.

lemma oma_factor (x c K : ℚ) (hK : 1 ≤ K) (hc0 : 0 ≤ c) (hc : c ≤ K) (hx : 2000 * K * (K + 3) + K + 201 ≤ x) :
    (x + 1) / (x - 2 - c) ≤ 1 + 1 / (1000 * K) := by
  have hpos : 0 < x - 2 - c := by nlinarith
  have hK0 : 0 < 1000 * K := by linarith
  have h1 : (c + 3) * (1000 * K) ≤ x - 2 - c := by nlinarith
  have h2 : c + 3 ≤ (x - 2 - c) / (1000 * K) := (le_div_iff₀ hK0).mpr h1
  rw [div_le_iff₀ hpos]
  have e : (1 + 1 / (1000 * K)) * (x - 2 - c) = (x - 2 - c) + (x - 2 - c) / (1000 * K) := by ring
  rw [e]
  linarith

lemma oma_bern (K : ℕ) (hK : 1 ≤ K) : (1 + 1 / (1000 * (K : ℚ))) ^ K ≤ 1000 / 999 := by
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  set d : ℚ := 1 / (1000 * (K : ℚ)) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 1000 := by
    rw [hd]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hKd : (K : ℚ) * d = 1 / 1000 := by
    rw [hd]
    field_simp
  have hb := one_add_mul_le_pow (a := -d) (by linarith) K
  have hprod : (1 + d) ^ K * (1 + -d) ^ K ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  have hA : 0 ≤ (1 + d) ^ K := by positivity
  have hb' : (999 : ℚ) / 1000 ≤ (1 + -d) ^ K := by nlinarith
  nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H1 := by
  intro K
  refine ⟨2000 * K * (K + 3) + K + 200, ?_⟩
  intro S hne hcard hnot
  by_contra hall
  push_neg at hall
  apply hnot
  have hK : 1 ≤ K := by
    have := Finset.card_pos.mpr hne
    omega
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK
  have hcq : ((S.card : ℕ) : ℚ) ≤ K := by exact_mod_cast hcard
  have hbig : ∀ q ∈ S, (2000 * (K : ℚ) * (K + 3) + K + 201) ≤ (q : ℚ) := by
    intro q hq
    have h := hall q hq
    have h' : 2000 * K * (K + 3) + K + 201 ≤ q := by omega
    exact_mod_cast h'
  refine ⟨fun q hq => ⟨?_, ?_⟩, ?_⟩
  · have h := hall q hq
    nlinarith
  · have h := hall q hq
    nlinarith
  · calc ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))
        ≤ ∏ q ∈ S, (1 + 1 / (1000 * (K : ℚ))) := by
          apply Finset.prod_le_prod
          · intro q hq
            have hb := hbig q hq
            apply div_nonneg
            · positivity
            · nlinarith
          · intro q hq
            exact oma_factor _ _ _ hKq (by positivity) hcq (hbig q hq)
      _ = (1 + 1 / (1000 * (K : ℚ))) ^ S.card := Finset.prod_const _
      _ ≤ (1 + 1 / (1000 * (K : ℚ))) ^ K := pow_le_pow_right₀ (by
          have : (0 : ℚ) ≤ 1 / (1000 * (K : ℚ)) := by positivity
          linarith) hcard
      _ ≤ 1000 / 999 := oma_bern K hK
      _ ≤ 2101 / 2097 := by norm_num
