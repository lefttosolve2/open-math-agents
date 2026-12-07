import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H1.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 2776, so 2^2776 + 1 divides 2^a + 1.
-- Forced simple primes of n: 199 <- 48953 <- 5316192419977633 (prime factor of 2^2776 + 1).
-- Contradiction: 5 ^ 2 divides 199 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem pne {p q e x : ℕ} {a : ZMod p} (he : (p - 1) / q = e := by norm_num)
    (h2 : a ^ e = ((x : ℕ) : ZMod p) := by (push_cast; reduce_mod_char)) (hx : x % p ≠ 1 % p := by norm_num) :
    a ^ ((p - 1) / q) ≠ 1 := by
  rw [he, h2]; exact zmod_ne_one hx

theorem prime_5316192419977633 : Nat.Prime 5316192419977633 := by
  refine lucas_primality 5316192419977633 (5 : ZMod 5316192419977633) ?_ (fun q hq hd => ?_)
  · rw [show 5316192419977633 - 1 = 5316192419977632 from by norm_num]
    reduce_mod_char
  · have e : 5316192419977633 - 1 = [2 ^ 5, 3 ^ 1, 41 ^ 1, 347 ^ 1, 709 ^ 1, 1009 ^ 1, 5441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 2658096209988816) (x := 5316192419977632)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 1772064139992544) (x := 902442951554924)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 129663229755552) (x := 3275437257245793)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 15320439250656) (x := 2698411418713221)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 7498155740448) (x := 2305806829866545)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 5268773458848) (x := 182251946207850)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      exact pne (e := 977061646752) (x := 4687575345113969)

/-- `a` is not an odd multiple of `2776` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2776 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2776 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2776 = (2 ^ 200) ^ 13 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5316192419977633 : 5316192419977633 ∈ P :=
    S2 5316192419977633 prime_5316192419977633 (by norm_num) (hnz (by norm_num)) (R 5316192419977633 (by norm_num))
  have g48953 : 48953 ∈ P :=
    S1 48953 (by norm_num) (by norm_num) (hnz (by norm_num)) 5316192419977633 g5316192419977633 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 48953 g48953 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H1_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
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
  have hD : n.factorization 2 % (2 * 2776) = 2776 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2776 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2776) hD)
