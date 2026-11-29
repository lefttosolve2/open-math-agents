import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R3
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H2 := by
  intro n hn
  dsimp only
  intro hS4 hRpr hbal
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  have hrad : (∏ q ∈ R, q) ^ 2 ≤ c := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q hq => Nat.pow_le_pow_right (hRpr q hq).1.pos (hRpr q hq).2.2
  have hR_le : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have h1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) := by
      refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
      obtain ⟨hq_prime, _, hq_ge2⟩ := hRpr q hq
      have hq_qpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq_prime.pos
      have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_prime.one_lt.le
      have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q :=
        pow_le_pow_right₀ hq_ge1 hq_ge2
      have hinv : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ ((q : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hq_qpos) hpow
      linarith
    have h2 : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 1 + (2 * (3 : ℚ) - 3)⁻¹ := by
      refine odd_square_tail R 3 (by decide) fun q hq => ?_
      obtain ⟨hq_prime, hq_ge3, _⟩ := hRpr q hq
      have hq_ne2 : q ≠ 2 := by omega
      exact ⟨hq_ge3, hq_prime.odd_of_ne_two hq_ne2⟩
    have h3 : (1 : ℚ) + (2 * (3 : ℚ) - 3)⁻¹ = 4 / 3 := by norm_num
    linarith
  have hu_pos : (0 : ℚ) < (u : ℚ) := by
    have hu_nat : 0 < u :=
      Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    exact Nat.cast_pos.mpr hu_nat
  have hc_pos : (0 : ℚ) < (c : ℚ) := by
    have hc_nat : 0 < c := Finset.prod_pos fun q hq => pow_pos (hRpr q hq).1.pos _
    exact Nat.cast_pos.mpr hc_nat
  have hb_pos : (0 : ℚ) < (b : ℚ) := by
    have hb_nat : 0 < b := Nat.mul_pos (by positivity) (by exact_mod_cast hc_pos)
    exact Nat.cast_pos.mpr hb_nat
  have hS_prod_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hrat_eq : (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    have hterm : ∀ p ∈ S, (1 : ℚ) + (p : ℚ)⁻¹ = ((1 + p : ℕ) : ℚ) / (p : ℚ) := by
      intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      push_cast
      field_simp [hp_pos.ne']
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hbal_q :
        (u : ℚ) * (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = (2 * (b : ℚ)) * (∏ p ∈ S, (p : ℚ)) := by
      have h := congrArg (fun x : ℕ => (x : ℚ)) hbal
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_ofNat] using h
    rw [div_eq_div_iff hu_pos.ne' hS_prod_pos.ne']
    linarith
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
  have h2_le : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) ≤ 9 / 8 := by
    have hpow : (2 : ℚ) ^ 3 ≤ (2 : ℚ) ^ n.factorization 2 :=
      pow_le_pow_right₀ (by norm_num) h3_le
    have hinv : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    linarith [show (1 : ℚ) + ((2 : ℚ) ^ 3)⁻¹ = 9 / 8 by norm_num]
  have hub_eq :
      (u : ℚ) / (b : ℚ) =
        ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
          (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) := by
    have hRterm : ∀ q ∈ R,
        (1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹ =
          ((1 + q ^ n.factorization q : ℕ) : ℚ) / ((q ^ n.factorization q : ℕ) : ℚ) := by
      intro q hq
      have hq_pos : (0 : ℚ) < (q : ℚ) ^ n.factorization q :=
        pow_pos (Nat.cast_pos.mpr (hRpr q hq).1.pos) _
      push_cast
      field_simp [hq_pos.ne']
      ring
    rw [Finset.prod_congr rfl hRterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n.factorization 2 := by positivity
    dsimp only [u, b, c]
    push_cast
    field_simp [h2pos.ne', hc_pos.ne']
    ring
  have h43_le : (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) := by
    have hR_nn : 0 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hub_le : (u : ℚ) / (b : ℚ) ≤ 3 / 2 := by
      rw [hub_eq]
      have hmul := mul_le_mul h2_le hR_le hR_nn (by norm_num)
      linarith
    have h2u_le : 2 * (u : ℚ) ≤ 3 * (b : ℚ) := by
      have := (div_le_iff₀ hb_pos).mp hub_le
      linarith
    rw [le_div_iff₀ hu_pos]
    linarith
  exact ⟨hrad, hR_le, hrat_eq, h43_le⟩
