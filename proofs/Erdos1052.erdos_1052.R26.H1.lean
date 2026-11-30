import OMAReductions.R_Erdos1052_erdos_1052_R26

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R26.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R26.H1
  intro n hn ha hprod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 (by omega)
  rw [← Finset.mul_prod_erase _ _ h2mem] at hprod
  set a := n.factorization 2 with ha_def
  set U := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hU
  set m := n / 2 ^ a with hm
  have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm0 : 0 < m := Nat.ordCompl_pos 2 hn.ne'
  have hmodd : Odd m := by
    have hcop := Nat.coprime_ordCompl Nat.prime_two hn.ne'
    exact Nat.coprime_two_left.1 hcop
  have hpf : m.primeFactors = n.primeFactors.erase 2 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hpm, _⟩
      refine ⟨?_, hp, hpm.trans (Nat.ordCompl_dvd n 2), hn.ne'⟩
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hmodd) (even_iff_two_dvd.2 hpm)
    · rintro ⟨hp2, hp, hpn, _⟩
      refine ⟨hp, ?_, hm0.ne'⟩
      rw [← hnm] at hpn
      exact (Nat.Coprime.pow_right a ((Nat.coprime_primes hp Nat.prime_two).2 hp2)).dvd_of_dvd_mul_left hpn
  have hodd1 : Odd (1 + 2 ^ a) := Even.one_add (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right (a + 1) (Nat.coprime_two_right.2 hodd1)
  have hmain : (1 + 2 ^ a) * U = 2 ^ (a + 1) * m := by
    rw [hprod, ← hnm, pow_succ]
    ring
  have hdiv1 : 1 + 2 ^ a ∣ m := by
    have : 1 + 2 ^ a ∣ 2 ^ (a + 1) * m := ⟨U, hmain.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hdiv2 : 2 ^ (a + 1) ∣ U := by
    have : 2 ^ (a + 1) ∣ (1 + 2 ^ a) * U := ⟨m, hmain⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  set q := m / (1 + 2 ^ a) with hq_def
  have hq : (1 + 2 ^ a) * q = m := Nat.mul_div_cancel' hdiv1
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq
      omega
    · exact h
  have hqodd : Odd q := by
    rw [← hq] at hmodd
    exact Nat.Odd.of_mul_right hmodd
  have hUq : U = 2 ^ (a + 1) * q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 1 + 2 ^ a by positivity)
    rw [hmain, ← hq]
    ring
  have hgcd : Nat.gcd m U = q := by
    rw [hUq, ← hq, Nat.gcd_mul_right, hcop, one_mul]
  refine ⟨hnm, hmodd, hpf, hdiv1, hdiv2, hqpos, hqodd, hq, hUq, hgcd, ?_⟩
  rw [hUq, ← hq, pow_succ]
  ring
