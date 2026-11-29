import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R2
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H2 := by
  intro n hn
  dsimp only
  intro hS4 hrat
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2_pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2.1
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hS_dvd_all : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have h16_dvd : 2 ^ 4 ∣ 2 * n :=
    dvd_trans (pow_dvd_pow 2 hS4) (dvd_trans h2_pow_dvd hS_dvd_all)
  have h8_dvd : 2 ^ 3 ∣ n := by
    obtain ⟨k, hk⟩ := h16_dvd
    exact ⟨k, by omega⟩
  have h3_le : 3 ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h8_dvd
  have hR_le : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have h1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) := by
      refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_ne1 : n.factorization q ≠ 1 := (Finset.mem_filter.mp hq).2.2
      have hq_pos : 1 ≤ n.factorization q :=
        hq_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
      have hq_ge2 : 2 ≤ n.factorization q := by omega
      have hq_qpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_prime.pos
      have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_prime.one_lt.le
      have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q :=
        pow_le_pow_right₀ hq_ge1 hq_ge2
      have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hq_qpos) hpow
      linarith
    have h2 : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 1 + (2 * (3 : ℚ) - 3)⁻¹ := by
      refine odd_square_tail R 3 (by decide) fun q hq => ?_
      have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_ne2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
      have hq_ge3 : 3 ≤ q := by
        have := hq_prime.two_le
        omega
      exact ⟨hq_ge3, hq_prime.odd_of_ne_two hq_ne2⟩
    have h3 : (1 : ℚ) + (2 * (3 : ℚ) - 3)⁻¹ = 4 / 3 := by norm_num
    linarith
  have h2_le : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) ≤ 9 / 8 := by
    have hpow : (2 : ℚ) ^ 3 ≤ (2 : ℚ) ^ n.factorization 2 :=
      pow_le_pow_right₀ (by norm_num) h3_le
    have hinv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    linarith [show (1 : ℚ) + ((2 : ℚ) ^ 3)⁻¹ = 9 / 8 by norm_num]
  have hS_ge : (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    have hR_nn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hS_nn : 0 ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h2R : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ (9 / 8) * (4 / 3) :=
      mul_le_mul h2_le hR_le hR_nn (by norm_num)
    nlinarith
  exact ⟨h3_le, hR_le, hS_ge⟩
