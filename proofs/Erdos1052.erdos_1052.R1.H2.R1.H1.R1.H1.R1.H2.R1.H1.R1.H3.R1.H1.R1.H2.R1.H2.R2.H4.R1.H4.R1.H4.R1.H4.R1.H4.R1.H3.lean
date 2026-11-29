import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1
-- Credit: @quenzburn
-- Structure adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H2 (credit there: @ReSparkOS, PR #59289); new forced-prime chains.
-- Each class is empty, so A = 0 works: a is an odd multiple of d = 8k, so 2^d + 1 divides 2^a + 1,
-- and the balance-equation facts force simple primes that give a contradiction.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `a` is not an odd multiple of `11416` when a power of `3` is the only repeated odd prime power. -/
theorem k_d11416 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 11416 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 11416 = (2 ^ 200) ^ 57 * 2 ^ 16 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 16 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g593633 : 593633 ∈ P :=
    S2 593633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 593633 (by norm_num))
  have g98939 : 98939 ∈ P :=
    S1 98939 (by norm_num) (by norm_num) (hnz (by norm_num)) 593633 g593633 (by norm_num)
  have g97 : 97 ∈ P :=
    S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 98939 g98939 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)

/-- `a` is not an odd multiple of `11864` when a power of `3` is the only repeated odd prime power. -/
theorem k_d11864 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 11864 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 11864 = (2 ^ 200) ^ 59 * 2 ^ 64 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 64 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g379649 : 379649 ∈ P :=
    S2 379649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379649 (by norm_num))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379649 g379649 (by norm_num)

/-- `a` is not an odd multiple of `11992` when a power of `3` is the only repeated odd prime power. -/
theorem k_d11992 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 11992 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 11992 = (2 ^ 200) ^ 59 * 2 ^ 192 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 192 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47969 : 47969 ∈ P :=
    S2 47969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47969 (by norm_num))
  have g13 : 13 ∈ P :=
    S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 47969 g47969 (by norm_num)
  have g41 : 41 ∈ P :=
    S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 47969 g47969 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num)
    (by norm_num)) (by norm_num)

/-- `a` is not an odd multiple of `12424` when a power of `3` is the only repeated odd prime power. -/
theorem k_d12424 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 12424 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 12424 = (2 ^ 200) ^ 62 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 24 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g49697 : 49697 ∈ P :=
    S2 49697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 49697 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 49697 g49697 43 g43 (by norm_num)
    (by norm_num)) (by norm_num)

/-- `a` is not an odd multiple of `12472` when a power of `3` is the only repeated odd prime power. -/
theorem k_d12472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 12472 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 12472 = (2 ^ 200) ^ 62 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g498881 : 498881 ∈ P :=
    S2 498881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 498881 (by norm_num))
  have g67 : 67 ∈ P :=
    S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 498881 g498881 (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 498881 g498881 67 g67 (by norm_num)
    (by norm_num)) (by norm_num)

/-- `a` is not an odd multiple of `12536` when a power of `3` is the only repeated odd prime power. -/
theorem k_d12536 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 12536 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 12536 = (2 ^ 200) ^ 62 * 2 ^ 136 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 136 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g702017 : 702017 ∈ P :=
    S2 702017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 702017 (by norm_num))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 702017 g702017 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  refine ⟨0, fun n h hiff hk => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  obtain ⟨k, hkS, hcls⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkS
  rcases hkS with rfl | rfl | rfl | rfl | rfl | rfl
  · have hD : n.factorization 2 % (2 * 11416) = 11416 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d11416 hP E (two_pow_add_one_dvd_of_odd_mul (d := 11416) hD)
  · have hD : n.factorization 2 % (2 * 11864) = 11864 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d11864 hP E (two_pow_add_one_dvd_of_odd_mul (d := 11864) hD)
  · have hD : n.factorization 2 % (2 * 11992) = 11992 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d11992 hP E (two_pow_add_one_dvd_of_odd_mul (d := 11992) hD)
  · have hD : n.factorization 2 % (2 * 12424) = 12424 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d12424 hP E (two_pow_add_one_dvd_of_odd_mul (d := 12424) hD)
  · have hD : n.factorization 2 % (2 * 12472) = 12472 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d12472 hP E (two_pow_add_one_dvd_of_odd_mul (d := 12472) hD)
  · have hD : n.factorization 2 % (2 * 12536) = 12536 := by
      rw [ha]; norm_num at hcls ⊢; omega
    exact OMA.Helpers.k_d12536 hP E (two_pow_add_one_dvd_of_odd_mul (d := 12536) hD)
