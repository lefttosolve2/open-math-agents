import OMAReductions.R_Erdos1052_erdos_1052_R26

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R26.H1 := by
  intro n hn ha hprod
  set a : ℕ := n.factorization 2
  set m : ℕ := n / 2 ^ a
  set U : ℕ := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  set q : ℕ := m / (1 + 2 ^ a)
  have hn0 : n ≠ 0 := hn.ne'
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 ^ a * m = n := Nat.mul_div_cancel' h2a_dvd
  have hnot2m : ¬ 2 ∣ m := by
    change ¬ 2 ∣ n / 2 ^ n.factorization 2
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hmodd : Odd m := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hnot2m ⟨k, by omega⟩)
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hn0 hmul.symm
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have h21 : 2 ^ 1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
    exact (by simpa using h21 : 2 ∣ 2 ^ a).trans h2a_dvd
  have hpf : m.primeFactors = n.primeFactors.erase 2 := by
    have hmul_pf : (2 ^ a * m).primeFactors = (2 ^ a).primeFactors ∪ m.primeFactors :=
      Nat.primeFactors_mul (pow_ne_zero a (by decide)) hm0
    rw [hmul] at hmul_pf
    have h2a_pf : (2 ^ a).primeFactors = {2} := by
      rw [Nat.primeFactors_pow _ (by omega), Nat.Prime.primeFactors Nat.prime_two]
    rw [h2a_pf] at hmul_pf
    have h2notm : 2 ∉ m.primeFactors := fun h => hnot2m (Nat.dvd_of_mem_primeFactors h)
    ext p
    rw [Finset.mem_erase, hmul_pf, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro hp
      exact ⟨fun h => h2notm (h ▸ hp), Or.inr hp⟩
    · rintro ⟨hpne, hp2 | hpm⟩
      · exact absurd hp2 hpne
      · exact hpm
  have hU_eq : (1 + 2 ^ a) * U = 2 ^ (a + 1) * m := by
    have hsplit : (1 + 2 ^ a) * U = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hsplit, hprod, ← hmul, pow_succ]
    ring
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    have h2even : 2 ∣ 2 ^ a := by
      have : 2 ^ 1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
      simpa using this
    have hcop2 : Nat.Coprime (1 + 2 ^ a) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro hdiv
      have : 2 ∣ 1 := (Nat.dvd_add_left h2even).mp hdiv
      exact absurd this (by decide)
    exact hcop2.pow_right (a + 1)
  have hdvd_m : 1 + 2 ^ a ∣ m :=
    hcop.dvd_of_dvd_mul_left ⟨U, by linarith [hU_eq]⟩
  have hdvd_U : 2 ^ (a + 1) ∣ U :=
    hcop.symm.dvd_of_dvd_mul_left ⟨m, by linarith [hU_eq]⟩
  have hqm : (1 + 2 ^ a) * q = m := Nat.mul_div_cancel' hdvd_m
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hq0, mul_zero] at hqm
    exact hm0 hqm.symm
  have hq_odd : Odd q := by
    by_contra hne
    have hqeven : Even q := Nat.not_odd_iff_even.mp hne
    obtain ⟨r, hr⟩ := hqeven
    have hmeven : Even m := ⟨(1 + 2 ^ a) * r, by rw [← hqm, hr]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hmodd) hmeven
  have hU_val : U = 2 ^ (a + 1) * q := by
    have h1 : (1 + 2 ^ a) * U = (1 + 2 ^ a) * (2 ^ (a + 1) * q) := by
      rw [hU_eq, ← hqm]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 1 + 2 ^ a) h1
  have hgcd : Nat.gcd m U = q := by
    rw [← hqm, hU_val, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hdef : U + 2 * q = 2 * m := by
    rw [hU_val, ← hqm, pow_succ]
    ring
  exact ⟨hmul, hmodd, hpf, hdvd_m, hdvd_U, hq_pos, hq_odd, hqm, hU_val, hgcd, hdef⟩
