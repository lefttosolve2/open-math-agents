import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R3.H2
-- Credit: @dogaozden

namespace OpusE_U

theorem u_eq (c a : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
      = (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hpa : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpa hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Finset.insert_eq]
  have h2nm : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac : ∀ p, (2 ^ a * c).factorization p = (Finsupp.single 2 a) p + c.factorization p := by
    intro p
    rw [Nat.factorization_mul hpa hc0, Finsupp.add_apply, Nat.factorization_pow,
      Nat.prime_two.factorization]
    simp
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [hpf, Finset.prod_insert h2nm, hfac 2, hc2, Finsupp.single_eq_same, add_zero,
    add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : p ≠ 2 := fun h => h2nm (h ▸ hp)
  rw [hfac p]
  simp [Finsupp.single_apply, Ne.symm hp2]

theorem prime_dvd_rhs_mem {c a : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hc0 : 0 < c) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hpc : c < p)
    (h : p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q) : p ∈ S := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · exfalso
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
      · have := Nat.le_of_dvd hc0 h3; omega
  · obtain ⟨s, hs, hps⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h1
    have := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
    exact this ▸ hs

end OpusE_U

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := by
  intro c0 hc _ a S
  dsimp only
  intro ha _ hS heq t ht htc
  have hc0 : 0 < c0 := by obtain ⟨k, hk⟩ := hc; omega
  have hu := OpusE_U.u_eq c0 a hc (by omega)
  have h2b : 2 ∣ 2 ^ a * c0 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c0
  obtain ⟨htp, htb⟩ := hS t ht
  have ht2 : t ≠ 2 := fun h => htb (h ▸ h2b)
  have hrdvd : t ∣ (2 ^ a + 1) * (∏ p ∈ c0.primeFactors, (1 + p ^ c0.factorization p)) *
      ∏ q ∈ S, (1 + q) := by
    rw [← hu, heq]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ht) _
  rcases (Nat.Prime.dvd_mul htp).mp hrdvd with h | h
  · rcases (Nat.Prime.dvd_mul htp).mp h with h' | h'
    · exact Or.inl h'
    · exfalso
      obtain ⟨p, hp, htp'⟩ := (Prime.dvd_finset_prod_iff htp.prime _).mp h'
      have hpc : p ^ c0.factorization p ∣ c0 := Nat.ordProj_dvd c0 p
      have hple : p ^ c0.factorization p ≤ c0 := Nat.le_of_dvd hc0 hpc
      have hpo : Odd (p ^ c0.factorization p) := hc.of_dvd_nat hpc
      have h2 : 2 ∣ 1 + p ^ c0.factorization p := by
        obtain ⟨k, hk⟩ := hpo
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two htp).mpr (Ne.symm ht2)
      have h2t := hcop.mul_dvd_of_dvd_of_dvd h2 htp'
      have := Nat.le_of_dvd (by omega) h2t
      omega
  · exact Or.inr ((Prime.dvd_finset_prod_iff htp.prime _).mp h)
