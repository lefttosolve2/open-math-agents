import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R4.H2 := by
  intro k p q hp ho hq hd
  let a : ℕ := 2 ^ (2 ^ k)
  rw [pow_mul] at hd
  change q ∣ (a ^ p + 1) / (a + 1) at hd
  let t := (a ^ p + 1) / (a + 1)
  have he : t * (a + 1) = a ^ p + 1 :=
    Nat.div_mul_cancel (by simpa using ho.nat_add_dvd_pow_add_pow a 1)
  have hz : (t : ℤ) * ((a : ℤ) + 1) = (a : ℤ) ^ p + 1 := by exact_mod_cast he
  have hs : (∑ i ∈ Finset.range p, (-(a : ℤ)) ^ i) = (t : ℤ) := by
    have h := geom_sum_mul (-(a : ℤ)) p
    rw [ho.neg_pow] at h
    apply mul_right_cancel₀ (show (a : ℤ) + 1 ≠ 0 by positivity)
    linear_combination -h - hz
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let b : ZMod q := -(a : ZMod q)
  have ht : (t : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hsum : (∑ i ∈ Finset.range p, b ^ i) = 0 := by
    simpa [b, ht] using congrArg (fun z : ℤ => (z : ZMod q)) hs
  by_cases hb : b = 1
  · have hp0 : (p : ZMod q) = 0 := by simpa [hb] using hsum
    exact le_of_eq ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hp0) |>.resolve_left hq.ne_one).symm
  · have hpow := geom_sum_mul b p
    rw [hsum, zero_mul] at hpow
    have hbpow : b ^ p = 1 := sub_eq_zero.mp hpow.symm
    have hn : b ≠ 0 := by
      intro h
      simp [h, zero_pow hp.ne_zero] at hbpow
    have hd' := ZMod.orderOf_dvd_card_sub_one hn
    rw [orderOf_eq_prime hbpow hb] at hd'
    have := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hd'
    omega
