import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2.H1 := by
  intro x q hx3 hxodd hq hq2 h
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqxplus : q ∣ x + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : ((1 + x ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h1 ⊢; rw [ZMod.pow_card] at h1; linear_combination h1
  have hqx : ¬ q ∣ x := fun hd => hq.not_dvd_one ((Nat.dvd_add_right hd).mp hqxplus)
  obtain ⟨G, hG⟩ : x + 1 ∣ 1 + x ^ q := by
    simpa [add_comm] using hqodd.nat_add_dvd_pow_add_pow x 1
  have hG0 : G ≠ 0 := by rintro rfl; simp at hG
  have hLTE : padicValNat q (1 + x ^ q) = padicValNat q (x + 1) + 1 := by
    have := padicValNat.pow_add_pow hqodd hqxplus hqx hqodd
    simpa [add_comm, padicValNat_self] using this
  have hq2xq : q ^ 2 ∣ 1 + x ^ q := by
    rw [padicValNat_dvd_iff_le (by positivity)]
    have : 1 ≤ padicValNat q (x + 1) := (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hqxplus)
    omega
  have hval : padicValNat q G = 1 := by
    have hmul : padicValNat q (1 + x ^ q) = padicValNat q (x + 1) + padicValNat q G := by
      rw [hG]; exact padicValNat.mul (by omega) hG0
    omega
  obtain ⟨G', hG'⟩ : q ∣ G := by
    simpa using (padicValNat_dvd_iff_le hG0).mpr (by omega : 1 ≤ padicValNat q G)
  have hqG' : ¬ q ∣ G' := by
    rintro ⟨c, rfl⟩
    have := (padicValNat_dvd_iff_le (n := 2) hG0).mp ⟨c, by rw [hG']; ring⟩
    omega
  have hG'ne : G' ≠ 1 := by
    intro h1
    have hle : q ≤ x + 1 := Nat.le_of_dvd (by omega) hqxplus
    have hpow : x ^ 3 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    rw [h1, mul_one] at hG'; rw [hG'] at hG
    nlinarith [Nat.mul_le_mul_left (x + 1) hle, show x ^ 3 = x * x * x by ring]
  obtain ⟨p, hp, hpG'⟩ := Nat.exists_prime_and_dvd hG'ne
  have hpG : p ∣ G := hG' ▸ dvd_mul_of_dvd_right hpG' q
  have hpq : p ≠ q := fun h => hqG' (h ▸ hpG')
  have hpG1 : p ∣ 1 + x ^ q := hG ▸ dvd_mul_of_dvd_right hpG (x + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hgeom : (G : ℤ) = ∑ i ∈ Finset.range q, (x : ℤ) ^ i * (-1) ^ (q - 1 - i) := by
    have hg := geom_sum₂_mul (x : ℤ) (-1) q
    rw [hqodd.neg_one_pow] at hg
    have hGz : ((x : ℤ) + 1) * G = (x : ℤ) ^ q + 1 := by exact_mod_cast hG.symm.trans (add_comm 1 _)
    linarith [mul_left_cancel₀ (by positivity : (x : ℤ) + 1 ≠ 0) (by linarith : ((x : ℤ) + 1) * G = ((x : ℤ) + 1) * _)]
  have hp_s : ¬ p ∣ x + 1 := by
    intro hps
    have hxm : (x : ZMod p) = -1 := by
      have h1 : ((x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hps
      push_cast at h1; linear_combination h1
    have hqe : Even (q - 1) := by obtain ⟨k, rfl⟩ := hqodd; exact ⟨k, by omega⟩
    have hGq : (G : ZMod p) = q := by
      have h1 := congrArg (Int.cast (R := ZMod p)) hgeom
      simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, hxm] at h1
      rw [h1]
      trans ∑ _ ∈ Finset.range q, (1 : ZMod p)
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)),
          hqe.neg_one_pow]
      · simp
    have hpq' : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp (hGq ▸ (ZMod.natCast_eq_zero_iff G p).mpr hpG)
    exact hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one)
  have hp2 : p ≠ 2 := fun h2 => hp_s (h2 ▸ by obtain ⟨k, rfl⟩ := hxodd; exact ⟨k + 1, by omega⟩)
  set u : ZMod p := (x : ZMod p)
  have hneg : (-1 : ZMod p) ≠ 1 := fun hc => hp2 <| (Nat.prime_two.eq_one_or_self_of_dvd p <|
    (ZMod.natCast_eq_zero_iff 2 p).mp (by linear_combination -hc)).resolve_left hp.ne_one
  have huq : u ^ q = -1 := by
    have h1 : ((1 + x ^ q : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpG1
    push_cast at h1; linear_combination h1
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_pow hq.ne_zero] at huq; exact one_ne_zero (by linear_combination huq)
  have hmdvd : orderOf u ∣ 2 * q := orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm, pow_mul, huq]; norm_num)
  have hmnq : ¬ orderOf u ∣ q := fun hd => hneg (huq ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
  have hm_eq : orderOf u = 2 * q := by
    rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right (orderOf u) q) with h1 | h1
    · have h2 : orderOf u ∣ 2 := (Nat.Coprime.dvd_of_dvd_mul_right h1 hmdvd)
      rcases (Nat.dvd_prime Nat.prime_two).mp h2 with hm1 | hm2
      · exact absurd (hm1 ▸ one_dvd q) hmnq
      · have hu2 : u ^ 2 = 1 := hm2 ▸ pow_orderOf_eq_one u
        rcases mul_eq_zero.mp (by linear_combination hu2 : (u - 1) * (u + 1) = 0) with h | h
        · exact absurd (by rw [show u = 1 by linear_combination h, one_pow] at huq; exact huq.symm) hneg
        · exact absurd ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)) hp_s
    · obtain ⟨e, he⟩ : q ∣ orderOf u := h1 ▸ Nat.gcd_dvd_left _ _
      have he2 : e ∣ 2 := by
        obtain ⟨c, hc⟩ := hmdvd
        exact ⟨c, Nat.eq_of_mul_eq_mul_left hq.pos (by rw [mul_comm, hc, he, mul_assoc])⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp he2 with rfl | rfl
      · exact absurd (by simp [he]) hmnq
      · omega
  exact ⟨p, hp, hm_eq ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hu0),
    (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left 2).mul_dvd_of_dvd_of_dvd hq2xq hpG1⟩
