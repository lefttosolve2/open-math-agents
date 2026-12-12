import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1.R1.H3.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ p a : ℕ, p.Prime → Odd a →     a.factorization 3 ≤       (((1 + p ^ a).primeFactors.filter fun q => q % 9 = 1).card + 1)  -- Bound the number of prime divisors congruent to 1 modulo 9 that -- receive a contribution from the same odd-exponent prime power.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p a hp ha
  let T := (1 + p ^ a).primeFactors.filter fun q => q % 9 = 1
  have count : (Finset.range (a.factorization 3 - 1)).card ≤ T.card := by
    refine Finset.card_le_card_of_surjOn
      (fun q : ℕ => Nat.log 3 (orderOf (-(p : ZMod q))) - 2) ?_
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have ha0 : a ≠ 0 := by obtain ⟨t, ht⟩ := ha; omega
    have hda : 3 ^ (k + 2) ∣ a :=
      (Nat.prime_three.pow_dvd_iff_le_factorization ha0).mpr (by omega)
    let x := p ^ (3 ^ (k + 1))
    have hx : 8 ≤ x := by
      have h : 3 ≤ 3 ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_left 1 k)
      exact (Nat.pow_le_pow_left hp.two_le 3).trans (Nat.pow_le_pow_right hp.pos h)
    let y := x - 1
    have hxy : x = y + 1 := by dsimp [y]; omega
    let m := (y + 1) * y + 1
    have hm : 3 < m := by
      have hy : 7 ≤ y := by omega
      exact lt_of_lt_of_le (by decide : 3 < 8 * 7 + 1)
        (Nat.add_le_add_right (Nat.mul_le_mul (Nat.succ_le_succ hy) hy) 1)
    -- The cyclotomic factor x² - x + 1 contains at most one factor of 3.
    have h9 : ¬ 9 ∣ m := by
      have hyr := Nat.mod_lt y (by decide : 0 < 9)
      dsimp [m]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.add_mod y]
      interval_cases y % 9 <;> decide
    obtain ⟨q, hq, hqm, hq3⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 3 := by
      by_cases h3 : 3 ∣ m
      · obtain ⟨b, hb⟩ := h3
        obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
        refine ⟨q, hq, hb.symm ▸ dvd_mul_of_dvd_right hqb 3, ?_⟩
        rintro rfl
        apply h9
        rw [hb]
        exact Nat.mul_dvd_mul_left 3 hqb
      · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        exact ⟨q, hq, hqm, fun h => h3 (h ▸ hqm)⟩
    let _ : Fact q.Prime := ⟨hq⟩
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hpow : p ^ (3 ^ (k + 2)) + 1 = (x + 1) * m := by
      rw [pow_succ 3 (k + 1), pow_mul]
      change x ^ 3 + 1 = _
      rw [hxy]
      dsimp [m]
      ring
    have hqd : q ∣ p ^ (3 ^ (k + 2)) + 1 := by rw [hpow]; exact dvd_mul_of_dvd_right hqm _
    have hfull : (-(p : ZMod q)) ^ (3 ^ (k + 2)) = 1 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      push_cast at h
      rw [((show Odd 3 by decide).pow).neg_pow, eq_neg_of_add_eq_zero_left h, neg_neg]
    have hsmall : (-(p : ZMod q)) ^ (3 ^ (k + 1)) ≠ 1 := by
      rw [((show Odd 3 by decide).pow).neg_pow]
      intro he
      have hcast : -(x : ZMod q) = 1 := by simpa [x] using he
      rw [hxy, Nat.cast_add, Nat.cast_one] at hcast
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hqm
      dsimp [m] at hz
      push_cast at hz
      have h3 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination hz + ((y : ZMod q) - 1) * hcast
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp h3))
    have hord : orderOf (-(p : ZMod q)) = 3 ^ (k + 2) :=
      orderOf_eq_prime_pow hsmall hfull
    have hnon : -(p : ZMod q) ≠ 0 := by
      intro he
      rw [he, zero_pow (by positivity)] at hfull
      exact zero_ne_one hfull
    have hd := ZMod.orderOf_dvd_card_sub_one hnon
    rw [hord] at hd
    have hs : 9 ∣ q - 1 := (pow_dvd_pow 3 (by omega : 2 ≤ k + 2)).trans hd
    have hr : q % 9 = 1 := (Nat.modEq_of_dvd' hq.one_lt.le hs).symm
    have ht : q ∣ 1 + p ^ a := by
      obtain ⟨b, rfl⟩ := hda
      rw [add_comm, pow_mul]
      apply hqd.trans
      simpa using (Nat.odd_mul.mp ha).2.nat_add_dvd_pow_add_pow (p ^ (3 ^ (k + 2))) 1
    have hmem : q ∈ T := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hq, ht, by omega⟩, hr⟩
    refine ⟨q, hmem, ?_⟩
    simp only [hord, Nat.log_pow (by decide : 1 < 3), Nat.add_sub_cancel]
  rw [Finset.card_range] at count
  change a.factorization 3 ≤ T.card + 1
  omega
