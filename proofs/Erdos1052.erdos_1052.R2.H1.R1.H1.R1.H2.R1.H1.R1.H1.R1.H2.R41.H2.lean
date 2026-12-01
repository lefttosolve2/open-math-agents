import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R41.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R41
-- Credit: @emmanuel-atuobi
-- H2 := ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

/-!
Proof of Graham's smallest odd prime factor lemma for unitary perfect numbers:
if the smallest odd prime factor `p` of `n` divides `n` exactly once, then `p + 1`
is a power of `2`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0).symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hp1_dvd : p + 1 ∣ 2 * n := by
    have hd : 1 + p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hprod, hfac, pow_one, Nat.add_comm] at hd
    exact hd
  have h2_dvd_p1 : 2 ∣ p + 1 := by omega
  have hpf_eq : (p + 1).primeFactors = {2} := by
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_p1 : r ∣ p + 1 := Nat.dvd_of_mem_primeFactors hr
      by_contra hr2
      have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd_p1 hp1_dvd
      have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr_prime).mpr (Ne.symm hr2)
      have hr_dvd_n : r ∣ n := hcop.symm.dvd_of_dvd_mul_left hr_dvd_2n
      have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hn0⟩
      have hpr : p ≤ r := hmin r hr_mem hr2
      have h2r_dvd : 2 * r ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hr_dvd_p1
      have h2r_le : 2 * r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2r_dvd
      have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
      omega
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_p1, Nat.succ_ne_zero p⟩
  refine ⟨(p + 1).factorization 2, ?_⟩
  have hself := Nat.factorization_prod_pow_eq_self (Nat.succ_ne_zero p)
  rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hself
  exact hself.symm
