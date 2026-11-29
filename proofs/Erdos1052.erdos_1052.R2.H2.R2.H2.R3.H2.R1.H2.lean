import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H2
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1.H2 := by
  intro c0 hc _ a S
  dsimp only
  intro ha _ hS heq q hq p r hp hr hpr hmin
  have hc0 : 0 < c0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2b : 2 ∣ 2 ^ a * c0 := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c0
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmin (min_le_left _ _))
  have hpc : c0 < p := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmin (min_le_left _ _))
  have hr2 : 2 < r := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmin (min_le_right _ _))
  have hrc : c0 < r := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmin (min_le_right _ _))
  obtain ⟨hqp, hqb⟩ := hS q hq
  have hq2 : q ≠ 2 := fun h => hqb (h ▸ h2b)
  have h1q : 1 + q ∣ 2 * (2 ^ a * c0) * ∏ s ∈ S, s := by
    rw [← heq]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) _
  have hpS : p ∈ S :=
    OpusE_U.prime_dvd_rhs_mem hS hc0 hp hp2 hpc (((Dvd.intro r rfl).trans hpr).trans h1q)
  have hrS : r ∈ S :=
    OpusE_U.prime_dvd_rhs_mem hS hc0 hr hr2 hrc (((Dvd.intro_left p rfl).trans hpr).trans h1q)
  have hqo : Odd q := hqp.odd_of_ne_two hq2
  have h2q : 2 ∣ 1 + q := by
    obtain ⟨k, hk⟩ := hqo
    exact ⟨k + 1, by omega⟩
  have hpo : Odd (p * r) := (hp.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega))
  have hcop : Nat.Coprime 2 (p * r) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hpo.not_two_dvd_nat
  refine ⟨hpS, hrS, hcop.mul_dvd_of_dvd_of_dvd h2q hpr, ?_⟩
  have h2c : ¬ 2 ∣ c0 := by obtain ⟨k, hk⟩ := hc; omega
  have hu := OpusE_U.u_eq c0 a hc (by omega)
  have hne : ∀ s ∈ S, 1 + s ≠ 0 := fun _ _ => by omega
  have hU0 : (∏ p ∈ (2 ^ a * c0).primeFactors, (1 + p ^ (2 ^ a * c0).factorization p)) ≠ 0 := by
    rw [hu]; positivity
  have hP0 : (∏ s ∈ S, (1 + s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hPs : ¬ 2 ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s, hs, h2s⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS s hs).1).mp h2s
    exact (hS s hs).2 (this ▸ h2b)
  have hodd : ¬ 2 ∣ c0 * ∏ s ∈ S, s := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h1 | h1
    · exact h2c h1
    · exact hPs h1
  have hodd0 : c0 * ∏ s ∈ S, s ≠ 0 := fun h => hodd (h ▸ dvd_zero 2)
  have hL : ((∏ p ∈ (2 ^ a * c0).primeFactors, (1 + p ^ (2 ^ a * c0).factorization p)) *
      ∏ s ∈ S, (1 + s)).factorization 2 =
      (∏ p ∈ (2 ^ a * c0).primeFactors, (1 + p ^ (2 ^ a * c0).factorization p)).factorization 2
        + ∑ s ∈ S, (1 + s).factorization 2 := by
    rw [Nat.factorization_mul hU0 hP0, Finsupp.add_apply, Nat.factorization_prod hne,
      Finsupp.finsetSum_apply]
  have hR : (2 * (2 ^ a * c0) * ∏ s ∈ S, s).factorization 2 = a + 1 := by
    have e1 : 2 * (2 ^ a * c0) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c0 * ∏ s ∈ S, s) := by ring
    rw [e1, Nat.factorization_mul (by positivity) hodd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.prime_two.factorization_self]
    simp
  have hv : ((∏ p ∈ (2 ^ a * c0).primeFactors, (1 + p ^ (2 ^ a * c0).factorization p)) *
      ∏ s ∈ S, (1 + s)).factorization 2 = (2 * (2 ^ a * c0) * ∏ s ∈ S, s).factorization 2 := by
    rw [heq]
  rw [hL, hR] at hv
  omega
