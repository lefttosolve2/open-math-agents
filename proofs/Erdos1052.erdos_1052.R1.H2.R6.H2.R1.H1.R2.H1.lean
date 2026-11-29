import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2

/-! A prime divisor of the alternating geometric quotient gives the required order. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R2.H1 := by
  intro x q hx _ hq hq2 hd
  let : Fact q.Prime := ⟨hq⟩
  have ho := hq.odd_of_ne_two hq2
  rw [add_comm] at hd ⊢
  have hbase : q ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa [ZMod.pow_card] using h
  have hn : ¬ q ∣ x := by
    intro h
    have := (Nat.dvd_add_iff_right h).mpr hbase
    exact hq.not_dvd_one this
  obtain ⟨s, hs⟩ : x + 1 ∣ x ^ q + 1 := by
    simpa using ho.nat_add_dvd_pow_add_pow x 1
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hv := padicValNat.pow_add_pow ho hbase hn ho
  simp only [one_pow, hs, padicValNat.mul (Nat.succ_ne_zero x) hs0,
    padicValNat_self, Nat.add_left_cancel_iff] at hv
  obtain ⟨t, ht⟩ := dvd_of_one_le_padicValNat (p := q) (n := s) (by omega)
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; contradiction
  have htq : ¬ q ∣ t := by
    intro h
    have hpos := one_le_padicValNat_of_dvd ht0 h
    rw [ht, padicValNat.mul hq.ne_zero ht0, padicValNat_self] at hv
    omega
  have hg (k : ℕ) : (x+1)*(k+3) < x^(k+3) := by
    induction k with
    | zero => norm_num; nlinarith [sq_nonneg (x-3 : ℤ), Nat.mul_le_mul_right (x*x) hx, Nat.mul_le_mul_right x hx]
    | succ k =>
      rw [show k+1+3 = (k+3)+1 by omega, pow_succ]
      nlinarith [Nat.mul_le_mul_right (x^(k+3)) hx]
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hgq := hg (q-3)
  rw [Nat.sub_add_cancel hq3] at hgq
  have ht1 : t ≠ 1 := by intro h; simp [h] at ht; rw [ht] at hs; omega
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
  let : Fact p.Prime := ⟨hp⟩
  have hpq : p ≠ q := by rintro rfl; exact htq hpt
  have hps : p ∣ s := ht ▸ dvd_mul_of_dvd_right hpt _
  have hsum : (∑ i ∈ Finset.range q, (-(x : ℤ))^i) = (s : ℤ) := by
    have h := geom_sum_mul (-(x : ℤ)) q
    rw [ho.neg_pow] at h
    have hcast : (x : ℤ)^q + 1 = (x+1)*s := by exact_mod_cast hs
    have hxpos : (0 : ℤ) < x+1 := by positivity
    apply mul_right_cancel₀ (ne_of_gt hxpos)
    linarith
  have hred := congrArg (Int.castRingHom (ZMod p)) hsum
  simp only [map_sum, map_pow, map_neg, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hps] at hred
  have ha : -(x : ZMod p) ≠ 1 := by
    intro h
    simp [h] at hred
    exact hpq ((Nat.dvd_prime hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp hred) |>.resolve_left hp.ne_one)
  have hpow := geom_sum_mul (-(x : ZMod p)) q
  rw [hred, zero_mul] at hpow
  have hpow' : (-(x : ZMod p))^q = 1 := by linear_combination -hpow
  have ha0 : -(x : ZMod p) ≠ 0 := by
    intro h
    simp [h, zero_pow hq.ne_zero] at hpow'
  have hord := ZMod.orderOf_dvd_card_sub_one ha0
  rw [orderOf_eq_prime hpow' ha] at hord
  have hp2 : p ≠ 2 := by rintro rfl; simp at hord; omega
  refine ⟨p, hp, (Nat.coprime_primes Nat.prime_two hq |>.mpr (Ne.symm hq2)).mul_dvd_of_dvd_of_dvd ?_ hord, ?_⟩
  · obtain ⟨a, ha'⟩ := hp.odd_of_ne_two hp2
    exact ⟨a, by omega⟩
  · obtain ⟨a, hqa⟩ := hbase
    obtain ⟨b, hpb⟩ := hpt
    exact ⟨a*b, by rw [hs, ht, hqa, hpb]; ring⟩
