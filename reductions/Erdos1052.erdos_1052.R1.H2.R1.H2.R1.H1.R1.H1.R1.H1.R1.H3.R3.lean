import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1

Splits step H3 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1 (the 128 | a thick
kernel branch with 223, 607 | n and Y > 5001/5000) into two sub-families: a = 128 mod 256 (H1)
and 256 | a (H2).

Unconditionally proved in main:
1. Every kernel prime z in S satisfies 2101 * S.card + 6299 <= 4 * z (from the admissibility
   product bound applied to the singleton subset {z} of S).
2. The kernel has size S.card <= 44 (combining Y > 5001/5000 with prod_one_add_mul_le at
   scale c = 5 / (S.card + 3) <= 1 since 2 <= S.card, against the admissibility product
   bound 2101/2097).
3. When a = 128 mod 256, 2^128 + 1 = 59649589127497217 * 5704689200685129054721 divides
   2^a + 1. Both prime factors of F_7 are certified prime via the Lucas test and proved to
   lie in the kernel S (59649589127497217 + 1 is divisible by 3, colliding with the simple
   parent 5 of 3; 5704689200685129054721 + 1 is divisible by 7, colliding with the simple
   parent 223 of 7), yielding 59649589127497217^2 | n and 5704689200685129054721^2 | n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

-- H1: the 2-adic valuation is bounded over the family of parent step H3 with S.card <= 44,
-- 2101 * S.card + 6299 <= 4 * z for every z in S, a = 128 mod 256, and both prime factors of
-- F_7 = 2^128 + 1 lying in the kernel S.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 2 ∣ n → 5704689200685129054721 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

-- H2: the 2-adic valuation is bounded over the family of parent step H3 with S.card <= 44,
-- 2101 * S.card + 6299 <= 4 * z for every z in S, and 256 | a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    256 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 =
          ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 =
          ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 =
          ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 =
          ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 =
          ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 =
          ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 =
          ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 =
          ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 =
          ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 =
          ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_
    (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 =
        [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 =
          ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 =
          ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 =
          ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 =
          ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 =
          ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin

theorem kernel_card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : 2 ≤ S.card) :
    S.card ≤ 44 := by
  have hcq : (2 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hspos : (0 : ℚ) < (S.card : ℚ) + 3 := by linarith
  have hc0 : (0 : ℚ) ≤ 5 / ((S.card : ℚ) + 3) := div_nonneg (by norm_num) hspos.le
  have hc1 : 5 / ((S.card : ℚ) + 3) ≤ 1 := (div_le_one hspos).mpr (by linarith)
  have hstep1 : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤
      ∏ z ∈ S, (1 + (5 / ((S.card : ℚ) + 3)) * (((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    have hcancel : (5 / ((S.card : ℚ) + 3)) * (((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))) =
        5 / ((z : ℚ) - 2 - (S.card : ℚ)) := by
      have hsne : (S.card : ℚ) + 3 ≠ 0 := hspos.ne'
      field_simp
    rw [hcancel]
    have hdiv : 5 / (z : ℚ) ≤ 5 / ((z : ℚ) - 2 - (S.card : ℚ)) :=
      div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
    linarith
  have hstep2 : ∏ z ∈ S,
      (1 + (5 / ((S.card : ℚ) + 3)) * (((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
      1 + (5 / ((S.card : ℚ) + 3)) *
        (∏ z ∈ S, (1 + ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))) - 1) :=
    prod_one_add_mul_le S (fun z => ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ)))
      (5 / ((S.card : ℚ) + 3)) hc0 hc1 (fun z hz => by
        have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
        exact div_nonneg hspos.le (by linarith))
  have hprod_eq : ∏ z ∈ S, (1 + ((S.card : ℚ) + 3) / ((z : ℚ) - 2 - (S.card : ℚ))) =
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hden : (z : ℚ) - 2 - (S.card : ℚ) ≠ 0 := by linarith
    rw [one_add_div hden]
    congr 1
    ring
  rw [hprod_eq] at hstep2
  have hstep3 : 1 + (5 / ((S.card : ℚ) + 3)) *
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) - 1) ≤
      1 + (5 / ((S.card : ℚ) + 3)) * (2101 / 2097 - 1) := by
    have hsub_le : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) - 1 ≤
        2101 / 2097 - 1 := by linarith [hadm2]
    linarith [mul_le_mul_of_nonneg_left hsub_le hc0]
  have hlt : (5001 : ℚ) / 5000 < 1 + (5 / ((S.card : ℚ) + 3)) * (2101 / 2097 - 1) :=
    hthick.trans_le (hstep1.trans (hstep2.trans hstep3))
  have hlt2 : (1 : ℚ) / 5000 < 20 / (2097 * ((S.card : ℚ) + 3)) := by
    have heq : (5 / ((S.card : ℚ) + 3)) * ((2101 : ℚ) / 2097 - 1) =
        20 / (2097 * ((S.card : ℚ) + 3)) := by
      have hsne : (S.card : ℚ) + 3 ≠ 0 := hspos.ne'
      field_simp
      norm_num
    linarith
  have hmul := (div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 5000) (by positivity)).mp hlt2
  have hcardlt : (S.card : ℚ) < 45 := by linarith
  have hnat : S.card < 45 := by exact_mod_cast hcardlt
  omega

theorem fermat7_kernel {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h223 : 223 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hm : padicValNat 2 n % 256 = 128) :
    59649589127497217 ^ 2 ∣ n ∧ 5704689200685129054721 ^ 2 ∣ n := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, S5, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have hf7_dvd : 2 ^ 128 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    have e : padicValNat 2 n = 128 * (2 * (padicValNat 2 n / 256) + 1) := by omega
    have hodd := odd_mult (c := 128) (m := 2 * (padicValNat 2 n / 256) + 1)
      ⟨padicValNat 2 n / 256, rfl⟩
    rwa [← e] at hodd
  have hf7_fac : (2 : ℕ) ^ 128 + 1 = 59649589127497217 * 5704689200685129054721 := by norm_num
  have hd1 : 59649589127497217 ∣ 2 ^ padicValNat 2 n + 1 :=
    (Dvd.intro 5704689200685129054721 hf7_fac.symm).trans hf7_dvd
  have hd2 : 5704689200685129054721 ∣ 2 ^ padicValNat 2 n + 1 :=
    (Dvd.intro_left 59649589127497217 hf7_fac.symm).trans hf7_dvd
  have hs1 : 59649589127497217 ∈ S := by
    by_contra hN1
    have hp1 := S5 59649589127497217 prime_59649589127497217 (by norm_num) hN1 hd1
    have heq := S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
      59649589127497217 hp1 5 m5 (by norm_num) (by norm_num)
    exact absurd heq (by norm_num)
  have hs2 : 5704689200685129054721 ∈ S := by
    by_contra hN2
    have hp2 := S5 5704689200685129054721 prime_5704689200685129054721 (by norm_num) hN2 hd2
    have heq := S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num))
      5704689200685129054721 hp2 223 m223 (by norm_num) (by norm_num)
    exact absurd heq (by norm_num)
  exact ⟨((hS _).mp hs1).2.2, ((hS _).mp hs2).2.2⟩

theorem dvd_256_of_dvd_128 {a : ℕ} (h128 : 128 ∣ a) (hm : a % 256 ≠ 128) : 256 ∣ a := by
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h607 h48 hthick hc h128 => ?_⟩
  have hcard44 : S.card ≤ 44 := kernel_card_le_44 hadm1 hadm2 hthick hc
  have hlb : ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := kernel_lower_bound hadm1 hadm2
  by_cases hm : padicValNat 2 n % 256 = 128
  · obtain ⟨hp1, hp2⟩ := fermat7_kernel h hS hadm1 hadm2 h5 h223 h48 hm
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h607 h48 hthick hc hcard44 hlb hm hp1 hp2).trans (le_max_left _ _)
  · exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h607 h48 hthick hc hcard44 hlb (dvd_256_of_dvd_128 h128 hm)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3
