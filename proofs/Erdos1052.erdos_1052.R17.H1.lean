import OMAReductions.R_Erdos1052_erdos_1052_R17

namespace A7E1052R17

lemma feeder (n : ℕ) (hn : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (r : ℕ) (hr : r ∈ n.primeFactors) :
    ∃ s ∈ n.primeFactors, s ≠ r ∧ r ∣ 1 + s ^ n.factorization s := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors hr
  have hr2n : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]; exact dvd_mul_of_dvd_right hrn 2
  obtain ⟨s, hs, hrs⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp hr2n
  refine ⟨s, hs, ?_, hrs⟩
  rintro rfl
  have he : 1 ≤ n.factorization s :=
    (hrp.dvd_iff_one_le_factorization hn.ne').mp hrn
  have h1 : s ∣ s ^ n.factorization s := dvd_pow_self s (by omega)
  have h2 : s ∣ 1 := (Nat.dvd_add_iff_left h1).mpr hrs
  exact hrp.one_lt.ne' (Nat.dvd_one.mp h2)

lemma odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

lemma two_dvd_one_add_pow {s e : ℕ} (hs : s % 2 = 1) : 2 ∣ 1 + s ^ e := by
  have : (s ^ e) % 2 = 1 := by
    simp [Nat.pow_mod, hs]
  omega

end A7E1052R17

open A7E1052R17 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R17.H1 := by
  intro n hn ha hprod hpow
  have hn0 : n ≠ 0 := by omega
  have h2n : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hsplit : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase _ _ h2mem).symm
  have hodd_mem : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p % 2 = 1 ∧ p ∈ n.primeFactors ∧
      1 ≤ n.factorization p := by
    intro p hp
    have hp2 := (Finset.mem_erase.mp hp).1
    have hpf := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpf
    exact ⟨hpp, odd_of_prime_ne_two hpp hp2, hpf,
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)⟩
  have hne : (n.primeFactors.erase 2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    rw [hE, Finset.prod_empty, mul_one] at hsplit
    have h2a : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  -- universal ceiling
  have hceil : ∀ d, ∀ r ∈ n.primeFactors, n - r = d →
      (r ≤ 1 + 2 ^ n.factorization 2 ∨
        ∃ q ∈ n.primeFactors.erase 2,
          2 ≤ n.factorization q ∧ 2 * r ≤ 1 + q ^ n.factorization q) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro r hr hd
      have hrp := Nat.prime_of_mem_primeFactors hr
      by_cases hr2 : r = 2
      · left
        have : 1 ≤ 2 ^ n.factorization 2 := Nat.one_le_two_pow
        omega
      have hrodd := odd_of_prime_ne_two hrp hr2
      obtain ⟨s, hs, hsr, hrs⟩ := feeder n hn hprod r hr
      by_cases hs2 : s = 2
      · subst hs2
        left
        exact Nat.le_of_dvd (by positivity) hrs
      have hsE : s ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hs2, hs⟩
      obtain ⟨hsp, hsodd, _, hes⟩ := hodd_mem s hsE
      by_cases he1 : n.factorization s = 1
      · rw [he1, pow_one] at hrs
        have hle : r ≤ 1 + s := Nat.le_of_dvd (by omega) hrs
        have hrs' : r < s := by
          have : r ≠ 1 + s := by omega
          omega
        have hsn : s ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hs)
        rcases ih (n - s) (by omega) s hs rfl with h | ⟨q, hq, hq2, hqle⟩
        · left; omega
        · right; exact ⟨q, hq, hq2, by omega⟩
      · right
        refine ⟨s, hsE, by omega, ?_⟩
        have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrp).mpr (Ne.symm hr2)
        have h2r : 2 * r ∣ 1 + s ^ n.factorization s :=
          Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (two_dvd_one_add_pow hsodd) hrs
        exact Nat.le_of_dvd (by positivity) h2r
  have hceil' : ∀ r ∈ n.primeFactors,
      (r ≤ 1 + 2 ^ n.factorization 2 ∨
        ∃ q ∈ n.primeFactors.erase 2,
          2 ≤ n.factorization q ∧ 2 * r ≤ 1 + q ^ n.factorization q) :=
    fun r hr => hceil (n - r) r hr rfl
  refine ⟨?_, hceil', ?_⟩
  · -- apex
    set pm := (n.primeFactors.erase 2).max' hne with hpm
    have hpmE : pm ∈ n.primeFactors.erase 2 := Finset.max'_mem _ hne
    obtain ⟨hpmp, hpmodd, hpmf, _⟩ := hodd_mem pm hpmE
    have hpm3 : 3 ≤ pm := by
      have := hpmp.two_le
      omega
    refine ⟨pm, hpmE, hpm3, ?_, ?_⟩
    · intro r hr
      by_cases hr2 : r = 2
      · omega
      · exact Finset.le_max' _ r (Finset.mem_erase.mpr ⟨hr2, hr⟩)
    · obtain ⟨s, hs, hsr, hrs⟩ := feeder n hn hprod pm hpmf
      by_cases hs2 : s = 2
      · subst hs2
        left; exact hrs
      · right
        have hsE : s ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hs2, hs⟩
        obtain ⟨_, hsodd, _, hes⟩ := hodd_mem s hsE
        have hsle : s ≤ pm := Finset.le_max' _ s hsE
        have hslt : s < pm := lt_of_le_of_ne hsle hsr
        have he2 : 2 ≤ n.factorization s := by
          by_contra hlt
          have he1 : n.factorization s = 1 := by omega
          rw [he1, pow_one] at hrs
          have := Nat.le_of_dvd (by omega) hrs
          omega
        refine ⟨s, hsE, hslt, he2, ?_⟩
        have hcop : Nat.Coprime 2 pm :=
          (Nat.coprime_primes Nat.prime_two hpmp).mpr (by omega)
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop (two_dvd_one_add_pow hsodd) hrs
  · -- odd-squarefree factorial ceiling
    intro hsq
    have hsmall : ∀ q ∈ n.primeFactors.erase 2, q ≤ 1 + 2 ^ n.factorization 2 := by
      intro q hq
      rcases hceil' q (Finset.mem_erase.mp hq).2 with h | ⟨q', hq', hq'2, _⟩
      · exact h
      · have := hsq q' hq'
        omega
    have hpsplit : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      (Finset.mul_prod_erase _ _ h2mem).symm
    have hodd_prod : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors.erase 2, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hsq p hp, pow_one]
    have hdvd : ∏ p ∈ n.primeFactors.erase 2, p ∣ (1 + 2 ^ n.factorization 2).factorial := by
      apply Finset.prod_primes_dvd
      · intro p hp
        exact (hodd_mem p hp).1.prime
      · intro p hp
        exact Nat.dvd_factorial (hodd_mem p hp).1.pos (hsmall p hp)
    have hle := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
    have hn_eq : n = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p := by
      rw [← hodd_prod, ← hpsplit, hpow]
    have hfin := Nat.mul_le_mul_left (2 ^ n.factorization 2) hle
    rw [← hn_eq] at hfin
    exact hfin
