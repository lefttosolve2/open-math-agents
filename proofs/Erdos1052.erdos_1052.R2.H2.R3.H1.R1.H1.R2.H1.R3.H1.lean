import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3

open scoped BigOperators Classical

-- A prime of S occurs once on the right of the balance, so its square does not.
private theorem sq_not_dvd_rhs (a c : ℕ) (S : Finset ℕ) (ha : 0 < a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (p : ℕ) (hpS : p ∈ S) :
    ¬ p * p ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
  have hp := (hS p hpS).1
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (hS 2 hpS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hsplit : ∏ q ∈ S, q = p * ∏ q ∈ S.erase p, q :=
    (Finset.mul_prod_erase S (fun q => q) hpS).symm
  rw [hsplit]
  intro h
  have h1 : p * p ∣ p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) := by
    rw [show p * (2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q) =
      2 * (2 ^ a * c) * (p * ∏ q ∈ S.erase p, q) by ring]
    exact h
  have h' : p ∣ 2 * (2 ^ a * c) * ∏ q ∈ S.erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
  rcases hp.dvd_mul.mp h' with h2b | hrest
  · rcases hp.dvd_mul.mp h2b with h2 | hb
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact (hS p hpS).2 hb
  · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrest
    have hqS := Finset.mem_of_mem_erase hq
    have hne := Finset.ne_of_mem_erase hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (hS q hqS).1).mp hpq).symm

-- A seed prime has already used its one factor of the balance on 2^a+1.
private theorem seed_root (a c : ℕ) (S : Finset ℕ) (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (p : ℕ) (hpS : p ∈ S) (hseed : p ∣ 2 ^ a + 1) :
    ¬ p ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∧ ∀ y ∈ S, ¬ p ∣ 1 + y := by
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc
  have key : ¬ p * p ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      ∏ q ∈ S, (1 + q) := by
    rw [← hu, hbal]
    exact sq_not_dvd_rhs a c S ha hS p hpS
  refine ⟨fun h => key (dvd_mul_of_dvd_left (mul_dvd_mul hseed h) _), fun y hyS h => ?_⟩
  have hyprod : 1 + y ∣ ∏ q ∈ S, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hyS
  apply key
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left (mul_dvd_mul hseed (h.trans hyprod)) _

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R3.H1 := by
  intro a c S b u ha hc hS hbal p hpS hseed
  exact seed_root a c S ha hc hS hbal p hpS hseed
