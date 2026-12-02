import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R4.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R4.H2.R3
-- Credit: @josusanmartin
-- For an odd prime p, 1 + 2 ^ a divides (4 ^ (p - 1)) ^ a - 1, whose p-adic valuation is that of 4 ^ (p - 1) - 1 plus that of a by lifting the exponent, so a B-smooth divisor d of 1 + 2 ^ a divides a times the product of 4 ^ (p - 1) - 1 over primes p up to B.

lemma oma_vp (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    padicValNat p (1 + 2 ^ a) ≤ padicValNat p (4 ^ (p - 1) - 1) + padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h4 : 1 < 4 ^ (p - 1) := Nat.one_lt_pow (by have := hp.two_le; omega) (by norm_num)
  have hnd4 : ¬ p ∣ 4 := by
    intro h
    have h' : p ∣ 2 ^ 2 := by norm_num; exact h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
  have hfer : p ∣ 4 ^ (p - 1) - 1 := by
    have h40 : ((4 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hnd4
    have h5 := ZMod.pow_card_sub_one_eq_one h40
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub h4.le]
    push_cast
    push_cast at h5
    rw [h5]
    ring
  have hnd : ¬ p ∣ 4 ^ (p - 1) := fun h => hnd4 (hp.dvd_of_dvd_pow h)
  have hlte := padicValNat.pow_sub_pow (p := p) (x := 4 ^ (p - 1)) (y := 1) hodd h4 hfer hnd ha.ne'
  rw [one_pow] at hlte
  have hdvd : 1 + 2 ^ a ∣ (4 ^ (p - 1)) ^ a - 1 := by
    have e1 : (4 ^ (p - 1)) ^ a = ((2 ^ a) ^ 2) ^ (p - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [e1]
    have hA : 1 + 2 ^ a ∣ (2 ^ a) ^ 2 - 1 := by
      obtain ⟨z, hz⟩ : ∃ z, 2 ^ a = z + 1 := ⟨2 ^ a - 1, by have := Nat.one_le_two_pow (n := a); omega⟩
      rw [hz]
      refine ⟨z, ?_⟩
      have e : (z + 1) ^ 2 = (1 + (z + 1)) * z + 1 := by ring
      omega
    have hB := Nat.sub_dvd_pow_sub_pow ((2 ^ a) ^ 2) 1 (p - 1)
    rw [one_pow] at hB
    exact hA.trans hB
  have hne : (4 ^ (p - 1)) ^ a - 1 ≠ 0 := by
    have : 1 < (4 ^ (p - 1)) ^ a := Nat.one_lt_pow ha.ne' h4
    omega
  have h6 := (padicValNat_dvd_iff_le (p := p) hne).mp ((pow_padicValNat_dvd (p := p)).trans hdvd)
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3.H1 := by
  intro B
  refine ⟨∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (4 ^ (p - 1) - 1), ?_⟩
  intro a d ha hd hB
  have hC0 : (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, (4 ^ (p - 1) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
    have hpp := (Finset.mem_filter.mp hp).2
    have h4 : 1 < 4 ^ (p - 1) := Nat.one_lt_pow (by have := hpp.two_le; omega) (by norm_num)
    omega
  have hY0 : 1 + 2 ^ a ≠ 0 := by positivity
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hY0 (zero_dvd_iff.mp hd)
  have hCa := mul_ne_zero hC0 ha.ne'
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero hCa)
  rw [← Nat.factorization_le_iff_dvd hd0 hCa]
  intro p
  by_cases hpd : p ∈ d.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hpd
    have hpB := hB p hpd
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2 := (Nat.dvd_of_mem_primeFactors hpd).trans hd
      have h3 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
      omega
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul hC0 ha.ne', Finsupp.add_apply, Nat.factorization_def _ hp,
      Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    have h1 : padicValNat p d ≤ padicValNat p (1 + 2 ^ a) :=
      (padicValNat_dvd_iff_le (p := p) hY0).mp ((pow_padicValNat_dvd (p := p)).trans hd)
    have h2 := oma_vp p a hp hp2 ha
    have hmem : p ∈ (Finset.range (B + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have h3 := (padicValNat_dvd_iff_le (p := p) hC0).mp ((pow_padicValNat_dvd (p := p)).trans (Finset.dvd_prod_of_mem
      (fun p => 4 ^ (p - 1) - 1) hmem))
    omega
  · rw [Nat.mem_primeFactors] at hpd
    have h0 : d.factorization p = 0 := (Nat.factorization_eq_zero_iff d p).mpr (by tauto)
    rw [h0]
    exact Nat.zero_le _
