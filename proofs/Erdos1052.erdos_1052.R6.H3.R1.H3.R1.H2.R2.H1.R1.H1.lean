import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R6.H3.R1.H3.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R6.H3.R1.H3.R1.H2.R2.H1.R1
-- Credit: @NathanNT
-- H1 := ∀ x q : ℕ, 2 ≤ x → Even x → q.Prime → x + 1 < q →     ∃ p : ℕ, p.Prime ∧ p ∣ x ^ q + 1 ∧ p % (2 * x) ≠ 1 ∧ q ≤ p  -- Bound only the prime divisors of the shifted two-part which differ from -- 1 modulo twice the base associated to its exponent valuation.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro x q hx he hq hlarge
  have ho : Odd q := hq.odd_of_ne_two (by omega)
  have hd : x + 1 ∣ x ^ q + 1 := by simpa using ho.nat_add_dvd_pow_add_pow x 1
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at hM
  -- The product of prime factors all congruent to one would be one modulo 2x.
  have hbad : ¬ M ≡ 1 [MOD 2 * x] := by
    intro h
    have hd2 : 2 * x ∣ x ^ q := by
      apply dvd_trans _ (pow_dvd_pow x hq.two_le)
      rw [pow_two]
      exact Nat.mul_dvd_mul_right (even_iff_two_dvd.mp he) x
    have h0 := Nat.modEq_zero_iff_dvd.mpr hd2
    have hcong : x + 1 ≡ 1 [MOD 2 * x] := by
      calc
        x + 1 ≡ (x + 1) * M [MOD 2 * x] := by simpa using (h.mul_left (x + 1)).symm
        _ = x ^ q + 1 := hM.symm
        _ ≡ 1 [MOD 2 * x] := by simpa using h0.add_right 1
    change (x + 1) % (2 * x) = 1 % (2 * x) at hcong
    rw [Nat.mod_eq_of_lt (by omega : x + 1 < 2 * x),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * x)] at hcong
    omega
  have hprime : ∃ p ∈ M.primeFactorsList, p % (2 * x) ≠ 1 := by
    by_contra! h
    apply hbad
    rw [← Nat.prod_primeFactorsList hM0]
    suffices ∀ L : List ℕ, (∀ p ∈ L, p % (2 * x) = 1) → L.prod ≡ 1 [MOD 2 * x] from
      this _ h
    intro L
    induction L with
    | nil => exact fun _ => Nat.ModEq.refl _
    | cons a t ih =>
      intro ht
      have ha : a ≡ 1 [MOD 2 * x] := (ht a (by simp)).trans
        (Nat.mod_eq_of_lt (by omega : 1 < 2 * x)).symm
      simpa using ha.mul (ih (fun r hr => ht r (by simp [hr])))
  obtain ⟨p, hpM, hres⟩ := hprime
  obtain ⟨hp, hdiv⟩ := (Nat.mem_primeFactorsList hM0).mp hpM
  have hfull : p ∣ x ^ q + 1 := hM.symm ▸ hdiv.trans (dvd_mul_left M (x + 1))
  refine ⟨p, hp, hfull, hres, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  -- In the prime field the order of -x is q, unless -x is one.
  have hpow : (-(x : ZMod p)) ^ q = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hfull
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
    rw [ho.neg_pow, eq_neg_of_add_eq_zero_left h, neg_neg]
  by_cases heq : -(x : ZMod p) = 1
  · -- The alternating sum defining M then reduces to q.
    have hs : (∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i) = M := by
      have hm : (x : ℤ) ^ q + 1 = (x + 1 : ℤ) * M := by exact_mod_cast hM
      apply mul_right_cancel₀ (by omega : -(x : ℤ) - 1 ≠ 0)
      rw [geom_sum_mul, ho.neg_pow]
      linear_combination -hm
    have hs' := congrArg (Int.cast : ℤ → ZMod p) hs
    push_cast at hs'
    have hzero : (q : ZMod p) = 0 := by
      simpa [heq, (ZMod.natCast_eq_zero_iff M p).mpr hdiv] using hs'
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      ((ZMod.natCast_eq_zero_iff q p).mp hzero)).ge
  · have hn : -(x : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hq.ne_zero] at hpow
      exact zero_ne_one hpow
    have horder := ZMod.orderOf_dvd_card_sub_one hn
    rw [orderOf_eq_prime hpow heq] at horder
    exact (Nat.le_of_dvd (by have := hp.two_le; omega) horder).trans (Nat.sub_le _ _)
