import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R3
-- Credit: @AdrianNO1
-- H1 := ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,     let b := 2 ^ a * c     let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)     5 ≤ a → S ⊆ Finset.Icc 3 u →     (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →     u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →     (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R3.H1 := by
  intro c hc a S b u ha hSu hS heq
  have hb : b = 2 ^ a * c := rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hu0 : u ≠ 0 := by
    show ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hP0 : ∀ p ∈ S, p ≠ 2 := fun p hp h =>
    (hS p hp).2 (by rw [h, hb]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hoddP : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    exact hP0 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 h2).symm
  have hprod0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hX0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hodd : ¬ 2 ∣ c * ∏ p ∈ S, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.1 h with h | h
    · exact (Nat.not_even_iff_odd.2 hc) (even_iff_two_dvd.2 h)
    · exact hoddP h
  have hR : (2 * b * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    have e : 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by rw [hb]; ring
    rw [e, Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hprod0), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  have hX : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply]
  have hL : (u * ∏ p ∈ S, (1 + p)).factorization 2
      = u.factorization 2 + ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_mul hu0 hX0, Finsupp.add_apply, hX]
  rw [heq, hR] at hL
  have hsum : ∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1 := by omega
  refine ⟨hsum, ?_⟩
  have hcard : S.card ≤ ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨m, hm⟩ := (hS t ht).1.odd_of_ne_two (hP0 t ht)
    have h2 : 2 ∣ 1 + t := ⟨m + 1, by omega⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 h2
  omega

