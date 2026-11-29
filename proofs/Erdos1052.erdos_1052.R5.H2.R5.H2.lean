import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5

-- Step Erdos1052.erdos_1052.R5.H2.R5.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R5.H2.R5
-- Credit: @ChristFollower873461

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H2 := by
  intro n hn hcard q hq
  have hne : ((n.primeFactors.erase 2).erase q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq]; omega)
  obtain ⟨r, hr⟩ := hne
  have hrq : q ≠ r := (Finset.ne_of_mem_erase hr).symm
  have hr2 : r ∈ n.primeFactors.erase 2 := Finset.mem_of_mem_erase hr
  have hqP : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hrP : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr2
  have hrne2 : r ≠ 2 := Finset.ne_of_mem_erase hr2
  have hr_odd : Odd r := (Nat.prime_of_mem_primeFactors hrP).eq_two_or_odd'.resolve_left hrne2
  have h2_dvd_r : 2 ∣ 1 + r ^ n.factorization r :=
    even_iff_two_dvd.mp (odd_one.add_odd hr_odd.pow)
  have hqr_er : r ∈ n.primeFactors.erase q := Finset.mem_erase.mpr ⟨hrq.symm, hrP⟩
  have hprod_dvd : (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    refine ⟨∏ p ∈ (n.primeFactors.erase q).erase r, (1 + p ^ n.factorization p), ?_⟩
    rw [← OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn, mul_assoc,
      Finset.mul_prod_erase (n.primeFactors.erase q) (fun p => 1 + p ^ n.factorization p) hqr_er,
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqP]
  have hmul2 : 2 * (1 + q ^ n.factorization q) ∣ 2 * n :=
    (mul_comm 2 (1 + q ^ n.factorization q) ▸
      Nat.mul_dvd_mul_left (1 + q ^ n.factorization q) h2_dvd_r).trans hprod_dvd
  have hdvd_n : 1 + q ^ n.factorization q ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hmul2
  have hsplit : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
  have hcop : Nat.Coprime (1 + q ^ n.factorization q) (q ^ n.factorization q) :=
    Nat.coprime_of_dvd fun p hp h1 h2 => by
      have hsub : (1 + q ^ n.factorization q) - q ^ n.factorization q = 1 := by omega
      exact hp.not_dvd_one (hsub ▸ Nat.dvd_sub h1 h2)
  have hdvd_mul : 1 + q ^ n.factorization q ∣ q ^ n.factorization q * (n / q ^ n.factorization q) := by
    rw [hsplit]
    exact hdvd_n
  exact hcop.dvd_of_dvd_mul_left hdvd_mul
