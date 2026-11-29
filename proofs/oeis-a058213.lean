import OMAStatements.S_oeis_a058213
import Mathlib

namespace OMA.A058213Proof

open OMA.S_oeis_a058213

/-- The five known Fermat primes. -/
def S5 : Finset ℕ := {3, 5, 17, 257, 65537}

lemma S5_sub : (S5 : Set ℕ) ⊆ FermatPrimes := by
  intro p hp
  simp only [S5, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 0, by norm_num⟩
  · exact ⟨by norm_num, 1, by norm_num⟩
  · exact ⟨by norm_num, 2, by norm_num⟩
  · exact ⟨by norm_num, 3, by norm_num⟩
  · exact ⟨by norm_num, 4, by norm_num⟩

lemma F_eq (h : FermatPrimes.ncard = 5) : FermatPrimes = (S5 : Set ℕ) := by
  have hfin : FermatPrimes.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hS : (S5 : Set ℕ).ncard = 5 := by
    rw [Set.ncard_coe_finset]; rfl
  exact (Set.eq_of_subset_of_ncard_le S5_sub (by omega) hfin).symm

/-- An odd prime factor of a number whose totient is a power of 2 is a Fermat prime. -/
lemma fermat_of_dvd {m j p : ℕ} (hm : Nat.totient m = 2 ^ j) (hp : p.Prime) (hpm : p ∣ m)
    (h2 : p ≠ 2) : p ∈ FermatPrimes := by
  have hd : Nat.totient p ∣ 2 ^ j := hm ▸ Nat.totient_dvd_of_dvd hpm
  rw [Nat.totient_prime hp, Nat.dvd_prime_pow Nat.prime_two] at hd
  obtain ⟨i, -, hi⟩ := hd
  have hp2 := hp.two_le
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
    omega
  have hpe : p = 2 ^ i + 1 := by omega
  obtain ⟨k, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hi0 (hpe ▸ hp)
  exact ⟨hp, k, hpe⟩

/-- An odd prime cannot divide such a number twice. -/
lemma not_sq {m j p : ℕ} (hm : Nat.totient m = 2 ^ j) (hp : p.Prime) (hpm : p * p ∣ m)
    (h2 : p ≠ 2) : False := by
  have hd : Nat.totient (p ^ 2) ∣ 2 ^ j := hm ▸ Nat.totient_dvd_of_dvd (by rw [sq]; exact hpm)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at hd
  have : p ∣ 2 ^ j := dvd_trans (dvd_mul_right p _) hd
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))

lemma totient_N : Nat.totient (2 ^ 32 - 1) = 2 ^ 31 := by
  have e : 2 ^ 32 - 1 = 3 * (5 * (17 * (257 * 65537))) := by norm_num
  rw [e, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
    Nat.totient_prime (by norm_num)]
  norm_num

theorem main_proof : FermatPrimes.ncard = 5 →
    {m | ∃ x, 0 < x ∧ (∃ n, Nat.totient x = 2 ^ n) ∧ oddPart x = m} = {d | d ∣ 2 ^ 32 - 1} := by
  intro hF
  have hFS := F_eq hF
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, ⟨n, hn⟩, rfl⟩
    have hx0 : x ≠ 0 := by omega
    have hdvd : oddPart x ∣ x := Nat.ordCompl_dvd x 2
    have hodd : ¬ 2 ∣ oddPart x := Nat.not_dvd_ordCompl Nat.prime_two hx0
    have hpos : 0 < oddPart x := Nat.ordCompl_pos 2 hx0
    have ht : Nat.totient (oddPart x) ∣ 2 ^ n := hn ▸ Nat.totient_dvd_of_dvd hdvd
    rw [Nat.dvd_prime_pow Nat.prime_two] at ht
    obtain ⟨j, -, hj⟩ := ht
    have hsq : Squarefree (oddPart x) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      by_cases h2 : p = 2
      · subst h2; exact hodd (dvd_trans (dvd_mul_right 2 2) hpp)
      · exact not_sq hj hp hpp h2
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    have hsub : (oddPart x).primeFactors ⊆ S5 := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have h2 : p ≠ 2 := by rintro rfl; exact hodd hpm
      have := fermat_of_dvd hj hp' hpm h2
      rw [hFS] at this
      exact_mod_cast this
    have hprod : ∏ p ∈ S5, p = 2 ^ 32 - 1 := by rfl
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  · intro hd
    have hm0 : m ≠ 0 := by rintro rfl; simp at hd
    refine ⟨m, Nat.pos_of_ne_zero hm0, ?_, ?_⟩
    · have ht : Nat.totient m ∣ 2 ^ 31 := totient_N ▸ Nat.totient_dvd_of_dvd hd
      rw [Nat.dvd_prime_pow Nat.prime_two] at ht
      obtain ⟨i, -, hi⟩ := ht
      exact ⟨i, hi⟩
    · have hodd : ¬ 2 ∣ m := by
        intro h2
        have : 2 ∣ 2 ^ 32 - 1 := dvd_trans h2 hd
        omega
      unfold oddPart
      rw [Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero, Nat.div_one]

end OMA.A058213Proof

open OMA.A058213Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a058213.main := main_proof
