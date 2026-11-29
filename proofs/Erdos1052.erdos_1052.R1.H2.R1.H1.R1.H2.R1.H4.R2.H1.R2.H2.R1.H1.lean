import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.H2.R1.H1.
Explicit root and successor certificates for the 61 classes d (a = v2(n), a % 16d = 8d) and for the
2-adic valuations 1 to 9 of the even exponent e of 257.
For a class d: a prime p of 1 + 2^(8d) other than 257 divides 1 + 2^a, so p is a simple prime of n; every
odd prime factor other than 257 of p + 1 is then a simple prime too, and a chain ends in a square factor
of some q + 1, or in one odd prime dividing q + 1 and q' + 1 for two different simple primes.
For the kernel: if e % 2^(k+1) = 2^k then 1 + 257^(2^k) divides 1 + 257^e, and the same chains apply.
The engine (start, follow, stop over facts) is copied from cfopuser's merged exclude_classes in
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R2.lean; clash and the kernel roots use
components 3, 7 and 8 of the same facts. Certificates found by a search over primes q = 2E m + 1.
-/

namespace OMA.P_Erdos1052_sieve257_more

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Successor rule, square rule and clash rule for a set of simple odd primes other than 257. -/
def Closed (P : Finset ℕ) : Prop :=
  (∀ q p : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p + 1 → q ∈ P) ∧
  (∀ q p : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ≠ 257 → q * q ∣ p + 1 → False) ∧
  (∀ c p p' : ℕ, p ∈ P → p' ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ p + 1 → c ∣ p' + 1 →
    p ≠ p' → False)

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_7 : Nat.Prime 7 := by norm_num

theorem pr_11 : Nat.Prime 11 := by norm_num

theorem pr_13 : Nat.Prime 13 := by norm_num

theorem pr_17 : Nat.Prime 17 := by norm_num

theorem pr_19 : Nat.Prime 19 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_37 : Nat.Prime 37 := by norm_num

theorem pr_41 : Nat.Prime 41 := by norm_num

theorem pr_47 : Nat.Prime 47 := by norm_num

theorem pr_53 : Nat.Prime 53 := by norm_num

theorem pr_59 : Nat.Prime 59 := by norm_num

theorem pr_67 : Nat.Prime 67 := by norm_num

theorem pr_83 : Nat.Prime 83 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_97 : Nat.Prime 97 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_769 : Nat.Prime 769 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_859 : Nat.Prime 859 := by norm_num

theorem pr_983 : Nat.Prime 983 := by norm_num

theorem pr_1019 : Nat.Prime 1019 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1373 : Nat.Prime 1373 := by norm_num

theorem pr_1483 : Nat.Prime 1483 := by norm_num

theorem pr_1669 : Nat.Prime 1669 := by norm_num

theorem pr_1697 : Nat.Prime 1697 := by norm_num

theorem pr_2647 : Nat.Prime 2647 := by norm_num

theorem pr_2683 : Nat.Prime 2683 := by norm_num

theorem pr_3389 : Nat.Prime 3389 := by norm_num

theorem pr_3739 : Nat.Prime 3739 := by norm_num

theorem pr_3931 : Nat.Prime 3931 := by norm_num

theorem pr_4129 : Nat.Prime 4129 := by norm_num

theorem pr_4289 : Nat.Prime 4289 := by norm_num

theorem pr_4397 : Nat.Prime 4397 := by norm_num

theorem pr_4603 : Nat.Prime 4603 := by norm_num

theorem pr_5153 : Nat.Prime 5153 := by norm_num

theorem pr_6113 : Nat.Prime 6113 := by norm_num

theorem pr_6581 : Nat.Prime 6581 := by norm_num

theorem pr_6763 : Nat.Prime 6763 := by norm_num

theorem pr_6827 : Nat.Prime 6827 := by norm_num

theorem pr_6841 : Nat.Prime 6841 := by norm_num

theorem pr_7457 : Nat.Prime 7457 := by norm_num

theorem pr_7681 : Nat.Prime 7681 := by norm_num

theorem pr_7883 : Nat.Prime 7883 := by norm_num

theorem pr_8929 : Nat.Prime 8929 := by norm_num

theorem pr_11173 : Nat.Prime 11173 := by norm_num

theorem pr_11489 : Nat.Prime 11489 := by norm_num

theorem pr_11863 : Nat.Prime 11863 := by norm_num

theorem pr_13681 : Nat.Prime 13681 := by norm_num

theorem pr_14177 : Nat.Prime 14177 := by norm_num

theorem pr_15329 : Nat.Prime 15329 := by norm_num

theorem pr_16097 : Nat.Prime 16097 := by norm_num

theorem pr_22433 : Nat.Prime 22433 := by norm_num

theorem pr_23873 : Nat.Prime 23873 := by norm_num

theorem pr_25601 : Nat.Prime 25601 := by norm_num

theorem pr_26423 : Nat.Prime 26423 := by norm_num

theorem pr_27361 : Nat.Prime 27361 := by norm_num

theorem pr_27617 : Nat.Prime 27617 := by norm_num

theorem pr_30113 : Nat.Prime 30113 := by norm_num

theorem pr_30497 : Nat.Prime 30497 := by norm_num

theorem pr_32609 : Nat.Prime 32609 := by norm_num

theorem pr_32771 : Nat.Prime 32771 := by norm_num

theorem pr_33851 : Nat.Prime 33851 := by norm_num

theorem pr_33889 : Nat.Prime 33889 := by norm_num

theorem pr_34913 : Nat.Prime 34913 := by norm_num

theorem pr_37057 : Nat.Prime 37057 := by norm_num

theorem pr_38113 : Nat.Prime 38113 := by norm_num

theorem pr_38177 : Nat.Prime 38177 := by norm_num

theorem pr_39233 : Nat.Prime 39233 := by norm_num

theorem pr_40577 : Nat.Prime 40577 := by norm_num

theorem pr_40961 : Nat.Prime 40961 := by norm_num

theorem pr_41729 : Nat.Prime 41729 := by norm_num

theorem pr_43627 : Nat.Prime 43627 := by norm_num

theorem pr_43969 : Nat.Prime 43969 := by norm_num

theorem pr_47297 : Nat.Prime 47297 := by norm_num

theorem pr_58049 : Nat.Prime 58049 := by norm_num

theorem pr_64609 : Nat.Prime 64609 := by norm_num

theorem pr_65537 : Nat.Prime 65537 := by norm_num

theorem pr_65809 : Nat.Prime 65809 := by norm_num

theorem pr_72673 : Nat.Prime 72673 := by norm_num

theorem pr_75323 : Nat.Prime 75323 := by norm_num

theorem pr_78781 : Nat.Prime 78781 := by norm_num

theorem pr_79393 : Nat.Prime 79393 := by norm_num

theorem pr_94529 : Nat.Prime 94529 := by norm_num

theorem pr_118529 : Nat.Prime 118529 := by norm_num

theorem pr_122561 : Nat.Prime 122561 := by norm_num

theorem pr_129313 : Nat.Prime 129313 := by norm_num

theorem pr_131489 : Nat.Prime 131489 := by norm_num

theorem pr_131617 : Nat.Prime 131617 := by norm_num

theorem pr_149377 : Nat.Prime 149377 := by norm_num

theorem pr_164449 : Nat.Prime 164449 := by norm_num

theorem pr_166081 : Nat.Prime 166081 := by norm_num

theorem pr_203617 : Nat.Prime 203617 := by norm_num

theorem pr_211441 : Nat.Prime 211441 := by norm_num

theorem pr_261761 : Nat.Prime 261761 := by norm_num

theorem pr_275393 : Nat.Prime 275393 := by norm_num

theorem pr_279121 : Nat.Prime 279121 := by norm_num

theorem pr_290497 : Nat.Prime 290497 := by norm_num

theorem pr_348833 : Nat.Prime 348833 := by norm_num

theorem pr_383521 : Nat.Prime 383521 := by norm_num

theorem pr_422881 : Nat.Prime 422881 := by norm_num

theorem pr_451937 : Nat.Prime 451937 := by norm_num

theorem pr_558241 : Nat.Prime 558241 := by norm_num

theorem pr_590593 : Nat.Prime 590593 := by norm_num

theorem pr_686177 : Nat.Prime 686177 := by norm_num

theorem pr_720961 : Nat.Prime 720961 := by norm_num

theorem pr_744721 : Nat.Prime 744721 := by norm_num

theorem pr_782209 : Nat.Prime 782209 := by norm_num

theorem pr_784961 : Nat.Prime 784961 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_1211489 : Nat.Prime 1211489 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_1215457 : Nat.Prime 1215457 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_1287329 : Nat.Prime 1287329 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_1452833 : Nat.Prime 1452833 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_1489441 : Nat.Prime 1489441 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_2430913 : Nat.Prime 2430913 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_3308801 : Nat.Prime 3308801 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_10589741 : Nat.Prime 10589741 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_2139127681 : Nat.Prime 2139127681 := by norm_num

set_option maxRecDepth 200000 in
theorem pr_4278255361 : Nat.Prime 4278255361 := by norm_num

theorem v2_cases (e : ℕ) (he : e % 2 = 0) :
    e % (2 * 2) = 2 ∨
    e % (2 * 4) = 4 ∨
    e % (2 * 8) = 8 ∨
    e % (2 * 16) = 16 ∨
    e % (2 * 32) = 32 ∨
    e % (2 * 64) = 64 ∨
    e % (2 * 128) = 128 ∨
    e % (2 * 256) = 256 ∨
    e % (2 * 512) = 512 ∨ 1024 ∣ e := by
  have s1 : e % 4 = 2 ∨ e % 4 = 0 := by omega
  rcases s1 with h | he
  · left; omega
  have s2 : e % 8 = 4 ∨ e % 8 = 0 := by omega
  rcases s2 with h | he
  · right; left; omega
  have s3 : e % 16 = 8 ∨ e % 16 = 0 := by omega
  rcases s3 with h | he
  · right; right; left; omega
  have s4 : e % 32 = 16 ∨ e % 32 = 0 := by omega
  rcases s4 with h | he
  · right; right; right; left; omega
  have s5 : e % 64 = 32 ∨ e % 64 = 0 := by omega
  rcases s5 with h | he
  · right; right; right; right; left; omega
  have s6 : e % 128 = 64 ∨ e % 128 = 0 := by omega
  rcases s6 with h | he
  · right; right; right; right; right; left; omega
  have s7 : e % 256 = 128 ∨ e % 256 = 0 := by omega
  rcases s7 with h | he
  · right; right; right; right; right; right; left; omega
  have s8 : e % 512 = 256 ∨ e % 512 = 0 := by omega
  rcases s8 with h | he
  · right; right; right; right; right; right; right; left; omega
  have s9 : e % 1024 = 512 ∨ e % 1024 = 0 := by omega
  rcases s9 with h | he
  · right; right; right; right; right; right; right; right; left; omega
  right; right; right; right; right; right; right; right; right; exact Nat.dvd_of_mod_eq_zero he

theorem kcls_1 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 2 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 2 → c ∣ p + 1 → False) :
    False := by
  have h5 := start 5 pr_5 (by decide) (by decide) (by decide +kernel)
  have h1321 := start 1321 pr_1321 (by decide) (by decide) (by decide +kernel)
  have h661 := hC.1 661 1321 h1321 pr_661 (by decide) (by decide) (by decide)
  have h331 := hC.1 331 661 h661 pr_331 (by decide) (by decide) (by decide)
  have h83 := hC.1 83 331 h331 pr_83 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 83 h5 h83 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kcls_2 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 4 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 4 → c ∣ p + 1 → False) :
    False := by
  have h17 := start 17 pr_17 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem kcls_3 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 8 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 8 → c ∣ p + 1 → False) :
    False := by
  have h193 := start 193 pr_193 (by decide) (by decide) (by decide +kernel)
  have h97 := hC.1 97 193 h193 pr_97 (by decide) (by decide) (by decide)
  exact hC.2.1 7 97 h97 pr_7 (by decide) (by decide) (by decide)

theorem kcls_4 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 16 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 16 → c ∣ p + 1 → False) :
    False := by
  have h97 := start 97 pr_97 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 7 97 h97 pr_7 (by decide) (by decide) (by decide)

theorem kcls_5 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 32 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 32 → c ∣ p + 1 → False) :
    False := by
  have h65537 := start 65537 pr_65537 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 65537 h65537 pr_3 (by decide) (by decide) (by decide)

theorem kcls_6 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 64 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 64 → c ∣ p + 1 → False) :
    False := by
  have h769 := start 769 pr_769 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 769 h769 pr_5 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 769 h769 pr_11 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 11 h5 h11 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kcls_7 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 128 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 128 → c ∣ p + 1 → False) :
    False := by
  have h7681 := start 7681 pr_7681 (by decide) (by decide) (by decide +kernel)
  have h23 := hC.1 23 7681 h7681 pr_23 (by decide) (by decide) (by decide)
  have h167 := hC.1 167 7681 h7681 pr_167 (by decide) (by decide) (by decide)
  exact hC.2.2 3 23 167 h23 h167 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem kcls_8 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 256 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 256 → c ∣ p + 1 → False) :
    False := by
  have h25601 := start 25601 pr_25601 (by decide) (by decide) (by decide +kernel)
  have h17 := hC.1 17 25601 h25601 pr_17 (by decide) (by decide) (by decide)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem kcls_9 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 257 ^ 512 → p ∈ P)
    (kbad : ∀ c p : ℕ, p ∈ P → c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 1 + 257 ^ 512 → c ∣ p + 1 → False) :
    False := by
  have h40961 := start 40961 pr_40961 (by decide) (by decide) (by decide +kernel)
  have h6827 := hC.1 6827 40961 h40961 pr_6827 (by decide) (by decide) (by decide)
  exact hC.2.2 3 40961 6827 h40961 h6827 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_5 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 5) → p ∈ P) : False := by
  have h4278255361 := start 4278255361 pr_4278255361 (by decide) (by decide) (by decide +kernel)
  have h2139127681 := hC.1 2139127681 4278255361 h4278255361 pr_2139127681 (by decide) (by decide) (by decide)
  have h10589741 := hC.1 10589741 2139127681 h2139127681 pr_10589741 (by decide) (by decide) (by decide)
  exact hC.2.1 3 10589741 h10589741 pr_3 (by decide) (by decide) (by decide)

theorem cls_7 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 7) → p ∈ P) : False := by
  have h5153 := start 5153 pr_5153 (by decide) (by decide) (by decide +kernel)
  have h859 := hC.1 859 5153 h5153 pr_859 (by decide) (by decide) (by decide)
  have h5 := hC.1 5 859 h859 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5153 5 h5153 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_17 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 17) → p ∈ P) : False := by
  have h383521 := start 383521 pr_383521 (by decide) (by decide) (by decide +kernel)
  have h113 := hC.1 113 383521 h383521 pr_113 (by decide) (by decide) (by decide)
  have h1697 := hC.1 1697 383521 h383521 pr_1697 (by decide) (by decide) (by decide)
  exact hC.2.2 3 113 1697 h113 h1697 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_19 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 19) → p ∈ P) : False := by
  have h27361 := start 27361 pr_27361 (by decide) (by decide) (by decide +kernel)
  have h13681 := hC.1 13681 27361 h27361 pr_13681 (by decide) (by decide) (by decide)
  have h6841 := hC.1 6841 13681 h13681 pr_6841 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 6841 h6841 pr_11 (by decide) (by decide) (by decide)
  have h311 := hC.1 311 6841 h6841 pr_311 (by decide) (by decide) (by decide)
  exact hC.2.2 3 11 311 h11 h311 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_31 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 31) → p ∈ P) : False := by
  have h8929 := start 8929 pr_8929 (by decide) (by decide) (by decide +kernel)
  have h19 := hC.1 19 8929 h8929 pr_19 (by decide) (by decide) (by decide)
  exact hC.2.2 5 8929 19 h8929 h19 pr_5 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_43 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 43) → p ∈ P) : False := by
  have h4129 := start 4129 pr_4129 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 4129 h4129 pr_5 (by decide) (by decide) (by decide)
  have h59 := hC.1 59 4129 h4129 pr_59 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 59 h5 h59 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_47 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 47) → p ∈ P) : False := by
  have h3308801 := start 3308801 pr_3308801 (by decide) (by decide) (by decide +kernel)
  have h78781 := hC.1 78781 3308801 h3308801 pr_78781 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 78781 h78781 pr_11 (by decide) (by decide) (by decide)
  exact hC.2.2 3 3308801 11 h3308801 h11 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_67 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 67) → p ∈ P) : False := by
  have h4289 := start 4289 pr_4289 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 4289 h4289 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 4289 5 h4289 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_89 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 89) → p ∈ P) : False := by
  have h290497 := start 290497 pr_290497 (by decide) (by decide) (by decide +kernel)
  have h11173 := hC.1 11173 290497 h290497 pr_11173 (by decide) (by decide) (by decide)
  have h37 := hC.1 37 11173 h11173 pr_37 (by decide) (by decide) (by decide)
  have h151 := hC.1 151 11173 h11173 pr_151 (by decide) (by decide) (by decide)
  exact hC.2.2 19 37 151 h37 h151 pr_19 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_97 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 97) → p ∈ P) : False := by
  have h782209 := start 782209 pr_782209 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 782209 h782209 pr_5 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 782209 h782209 pr_11 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 11 h5 h11 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_101 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 101) → p ∈ P) : False := by
  have h203617 := start 203617 pr_203617 (by decide) (by decide) (by decide +kernel)
  have h1669 := hC.1 1669 203617 h203617 pr_1669 (by decide) (by decide) (by decide)
  have h5 := hC.1 5 1669 h1669 pr_5 (by decide) (by decide) (by decide)
  have h167 := hC.1 167 1669 h1669 pr_167 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 167 h5 h167 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_107 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 107) → p ∈ P) : False := by
  have h1489441 := start 1489441 pr_1489441 (by decide) (by decide) (by decide +kernel)
  have h744721 := hC.1 744721 1489441 h1489441 pr_744721 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 744721 h744721 pr_11 (by decide) (by decide) (by decide)
  have h33851 := hC.1 33851 744721 h744721 pr_33851 (by decide) (by decide) (by decide)
  exact hC.2.2 3 11 33851 h11 h33851 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_131 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 131) → p ∈ P) : False := by
  have h1211489 := start 1211489 pr_1211489 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 1211489 h1211489 pr_3 (by decide) (by decide) (by decide)

theorem cls_163 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 163) → p ∈ P) : False := by
  have h41729 := start 41729 pr_41729 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 41729 h41729 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 41729 5 h41729 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_173 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 173) → p ∈ P) : False := by
  have h166081 := start 166081 pr_166081 (by decide) (by decide) (by decide +kernel)
  have h11863 := hC.1 11863 166081 h166081 pr_11863 (by decide) (by decide) (by decide)
  have h1483 := hC.1 1483 11863 h11863 pr_1483 (by decide) (by decide) (by decide)
  exact hC.2.2 7 166081 1483 h166081 h1483 pr_7 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_191 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 191) → p ∈ P) : False := by
  have h6113 := start 6113 pr_6113 (by decide) (by decide) (by decide +kernel)
  have h1019 := hC.1 1019 6113 h6113 pr_1019 (by decide) (by decide) (by decide)
  exact hC.2.2 3 6113 1019 h6113 h1019 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_193 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 193) → p ∈ P) : False := by
  have h37057 := start 37057 pr_37057 (by decide) (by decide) (by decide +kernel)
  have h2647 := hC.1 2647 37057 h37057 pr_2647 (by decide) (by decide) (by decide)
  have h331 := hC.1 331 2647 h2647 pr_331 (by decide) (by decide) (by decide)
  have h83 := hC.1 83 331 h331 pr_83 (by decide) (by decide) (by decide)
  exact hC.2.2 7 37057 83 h37057 h83 pr_7 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_211 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 211) → p ∈ P) : False := by
  have h94529 := start 94529 pr_94529 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 94529 h94529 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 94529 5 h94529 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_223 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 223) → p ∈ P) : False := by
  have h784961 := start 784961 pr_784961 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 784961 h784961 pr_3 (by decide) (by decide) (by decide)

theorem cls_229 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 229) → p ∈ P) : False := by
  have h43969 := start 43969 pr_43969 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 43969 h43969 pr_5 (by decide) (by decide) (by decide)
  have h4397 := hC.1 4397 43969 h43969 pr_4397 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 4397 h5 h4397 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_233 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 233) → p ∈ P) : False := by
  have h7457 := start 7457 pr_7457 (by decide) (by decide) (by decide +kernel)
  have h11 := hC.1 11 7457 h7457 pr_11 (by decide) (by decide) (by decide)
  exact hC.2.2 3 7457 11 h7457 h11 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_317 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 317) → p ∈ P) : False := by
  have h40577 := start 40577 pr_40577 (by decide) (by decide) (by decide +kernel)
  have h6763 := hC.1 6763 40577 h40577 pr_6763 (by decide) (by decide) (by decide)
  have h89 := hC.1 89 6763 h6763 pr_89 (by decide) (by decide) (by decide)
  exact hC.2.1 3 89 h89 pr_3 (by decide) (by decide) (by decide)

theorem cls_331 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 331) → p ∈ P) : False := by
  have h275393 := start 275393 pr_275393 (by decide) (by decide) (by decide +kernel)
  have h83 := hC.1 83 275393 h275393 pr_83 (by decide) (by decide) (by decide)
  exact hC.2.2 3 275393 83 h275393 h83 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_353 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 353) → p ∈ P) : False := by
  have h33889 := start 33889 pr_33889 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 33889 h33889 pr_5 (by decide) (by decide) (by decide)
  have h3389 := hC.1 3389 33889 h33889 pr_3389 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 3389 h5 h3389 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_359 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 359) → p ∈ P) : False := by
  have h11489 := start 11489 pr_11489 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 11489 h11489 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 11489 5 h11489 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_373 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 373) → p ∈ P) : False := by
  have h23873 := start 23873 pr_23873 (by decide) (by decide) (by decide +kernel)
  have h23 := hC.1 23 23873 h23873 pr_23 (by decide) (by decide) (by decide)
  exact hC.2.2 3 23873 23 h23873 h23 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_383 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 383) → p ∈ P) : False := by
  have h122561 := start 122561 pr_122561 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 122561 h122561 pr_3 (by decide) (by decide) (by decide)

theorem cls_389 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 389) → p ∈ P) : False := by
  have h149377 := start 149377 pr_149377 (by decide) (by decide) (by decide +kernel)
  have h19 := hC.1 19 149377 h149377 pr_19 (by decide) (by decide) (by decide)
  have h5 := hC.1 5 19 h19 pr_5 (by decide) (by decide) (by decide)
  have h3931 := hC.1 3931 149377 h149377 pr_3931 (by decide) (by decide) (by decide)
  have h983 := hC.1 983 3931 h3931 pr_983 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 983 h5 h983 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_397 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 397) → p ∈ P) : False := by
  have h38113 := start 38113 pr_38113 (by decide) (by decide) (by decide +kernel)
  have h17 := hC.1 17 38113 h38113 pr_17 (by decide) (by decide) (by decide)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem cls_409 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 409) → p ∈ P) : False := by
  have h261761 := start 261761 pr_261761 (by decide) (by decide) (by decide +kernel)
  have h43627 := hC.1 43627 261761 h261761 pr_43627 (by decide) (by decide) (by decide)
  have h839 := hC.1 839 43627 h43627 pr_839 (by decide) (by decide) (by decide)
  exact hC.2.2 3 261761 839 h261761 h839 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_443 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 443) → p ∈ P) : False := by
  have h14177 := start 14177 pr_14177 (by decide) (by decide) (by decide +kernel)
  have h17 := hC.1 17 14177 h14177 pr_17 (by decide) (by decide) (by decide)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem cls_449 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 449) → p ∈ P) : False := by
  have h129313 := start 129313 pr_129313 (by decide) (by decide) (by decide +kernel)
  have h41 := hC.1 41 129313 h129313 pr_41 (by decide) (by decide) (by decide)
  have h83 := hC.1 83 129313 h129313 pr_83 (by decide) (by decide) (by decide)
  exact hC.2.2 3 41 83 h41 h83 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_457 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 457) → p ∈ P) : False := by
  have h131617 := start 131617 pr_131617 (by decide) (by decide) (by decide +kernel)
  have h65809 := hC.1 65809 131617 h131617 pr_65809 (by decide) (by decide) (by decide)
  have h5 := hC.1 5 65809 h65809 pr_5 (by decide) (by decide) (by decide)
  have h6581 := hC.1 6581 65809 h65809 pr_6581 (by decide) (by decide) (by decide)
  exact hC.2.2 3 5 6581 h5 h6581 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_463 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 463) → p ∈ P) : False := by
  have h118529 := start 118529 pr_118529 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 118529 h118529 pr_3 (by decide) (by decide) (by decide)

theorem cls_479 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 479) → p ∈ P) : False := by
  have h15329 := start 15329 pr_15329 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 15329 h15329 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 15329 5 h15329 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_487 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 487) → p ∈ P) : False := by
  have h451937 := start 451937 pr_451937 (by decide) (by decide) (by decide +kernel)
  have h75323 := hC.1 75323 451937 h451937 pr_75323 (by decide) (by decide) (by decide)
  exact hC.2.2 3 451937 75323 h451937 h75323 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_503 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 503) → p ∈ P) : False := by
  have h16097 := start 16097 pr_16097 (by decide) (by decide) (by decide +kernel)
  have h2683 := hC.1 2683 16097 h16097 pr_2683 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 2683 h2683 pr_11 (by decide) (by decide) (by decide)
  exact hC.2.2 3 16097 11 h16097 h11 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_523 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 523) → p ∈ P) : False := by
  have h686177 := start 686177 pr_686177 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 686177 h686177 pr_3 (by decide) (by decide) (by decide)

theorem cls_547 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 547) → p ∈ P) : False := by
  have h1452833 := start 1452833 pr_1452833 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 1452833 h1452833 pr_3 (by decide) (by decide) (by decide)

theorem cls_571 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 571) → p ∈ P) : False := by
  have h164449 := start 164449 pr_164449 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 5 164449 h164449 pr_5 (by decide) (by decide) (by decide)

theorem cls_587 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 587) → p ∈ P) : False := by
  have h131489 := start 131489 pr_131489 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 131489 h131489 pr_3 (by decide) (by decide) (by decide)

theorem cls_613 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 613) → p ∈ P) : False := by
  have h39233 := start 39233 pr_39233 (by decide) (by decide) (by decide +kernel)
  have h503 := hC.1 503 39233 h39233 pr_503 (by decide) (by decide) (by decide)
  exact hC.2.1 3 503 h503 pr_3 (by decide) (by decide) (by decide)

theorem cls_673 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 673) → p ∈ P) : False := by
  have h64609 := start 64609 pr_64609 (by decide) (by decide) (by decide +kernel)
  have h13 := hC.1 13 64609 h64609 pr_13 (by decide) (by decide) (by decide)
  exact hC.2.2 7 64609 13 h64609 h13 pr_7 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_701 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 701) → p ∈ P) : False := by
  have h22433 := start 22433 pr_22433 (by decide) (by decide) (by decide +kernel)
  have h3739 := hC.1 3739 22433 h22433 pr_3739 (by decide) (by decide) (by decide)
  have h5 := hC.1 5 3739 h3739 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 22433 5 h22433 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_739 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 739) → p ∈ P) : False := by
  have h47297 := start 47297 pr_47297 (by decide) (by decide) (by decide +kernel)
  have h7883 := hC.1 7883 47297 h47297 pr_7883 (by decide) (by decide) (by decide)
  exact hC.2.1 3 7883 h7883 pr_3 (by decide) (by decide) (by decide)

theorem cls_751 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 751) → p ∈ P) : False := by
  have h720961 := start 720961 pr_720961 (by decide) (by decide) (by decide +kernel)
  have h11 := hC.1 11 720961 h720961 pr_11 (by decide) (by decide) (by decide)
  have h32771 := hC.1 32771 720961 h720961 pr_32771 (by decide) (by decide) (by decide)
  exact hC.2.2 3 11 32771 h11 h32771 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_757 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 757) → p ∈ P) : False := by
  have h72673 := start 72673 pr_72673 (by decide) (by decide) (by decide +kernel)
  have h179 := hC.1 179 72673 h72673 pr_179 (by decide) (by decide) (by decide)
  exact hC.2.1 3 179 h179 pr_3 (by decide) (by decide) (by decide)

theorem cls_769 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 769) → p ∈ P) : False := by
  have h590593 := start 590593 pr_590593 (by decide) (by decide) (by decide +kernel)
  have h23 := hC.1 23 590593 h590593 pr_23 (by decide) (by decide) (by decide)
  have h347 := hC.1 347 590593 h590593 pr_347 (by decide) (by decide) (by decide)
  exact hC.2.2 3 23 347 h23 h347 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_821 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 821) → p ∈ P) : False := by
  have h1287329 := start 1287329 pr_1287329 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 1287329 h1287329 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 1287329 5 h1287329 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_827 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 827) → p ∈ P) : False := by
  have h79393 := start 79393 pr_79393 (by decide) (by decide) (by decide +kernel)
  have h53 := hC.1 53 79393 h79393 pr_53 (by decide) (by decide) (by decide)
  exact hC.2.1 3 53 h53 pr_3 (by decide) (by decide) (by decide)

theorem cls_863 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 863) → p ∈ P) : False := by
  have h27617 := start 27617 pr_27617 (by decide) (by decide) (by decide +kernel)
  have h4603 := hC.1 4603 27617 h27617 pr_4603 (by decide) (by decide) (by decide)
  have h1151 := hC.1 1151 4603 h4603 pr_1151 (by decide) (by decide) (by decide)
  exact hC.2.1 3 1151 h1151 pr_3 (by decide) (by decide) (by decide)

theorem cls_881 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 881) → p ∈ P) : False := by
  have h422881 := start 422881 pr_422881 (by decide) (by decide) (by decide +kernel)
  have h211441 := hC.1 211441 422881 h422881 pr_211441 (by decide) (by decide) (by decide)
  have h11 := hC.1 11 211441 h211441 pr_11 (by decide) (by decide) (by decide)
  have h1373 := hC.1 1373 211441 h211441 pr_1373 (by decide) (by decide) (by decide)
  exact hC.2.2 3 11 1373 h11 h1373 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_907 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 907) → p ∈ P) : False := by
  have h58049 := start 58049 pr_58049 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 58049 h58049 pr_3 (by decide) (by decide) (by decide)

theorem cls_941 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 941) → p ∈ P) : False := by
  have h30113 := start 30113 pr_30113 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 30113 h30113 pr_3 (by decide) (by decide) (by decide)

theorem cls_953 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 953) → p ∈ P) : False := by
  have h30497 := start 30497 pr_30497 (by decide) (by decide) (by decide +kernel)
  have h17 := hC.1 17 30497 h30497 pr_17 (by decide) (by decide) (by decide)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem cls_991 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 991) → p ∈ P) : False := by
  have h348833 := start 348833 pr_348833 (by decide) (by decide) (by decide +kernel)
  have h47 := hC.1 47 348833 h348833 pr_47 (by decide) (by decide) (by decide)
  exact hC.2.2 3 348833 47 h348833 h47 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_1019 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 1019) → p ∈ P) : False := by
  have h32609 := start 32609 pr_32609 (by decide) (by decide) (by decide +kernel)
  have h5 := hC.1 5 32609 h32609 pr_5 (by decide) (by decide) (by decide)
  exact hC.2.2 3 32609 5 h32609 h5 pr_3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cls_1091 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 1091) → p ∈ P) : False := by
  have h34913 := start 34913 pr_34913 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 23 34913 h34913 pr_23 (by decide) (by decide) (by decide)

theorem cls_1151 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 1151) → p ∈ P) : False := by
  have h2430913 := start 2430913 pr_2430913 (by decide) (by decide) (by decide +kernel)
  have h1215457 := hC.1 1215457 2430913 h2430913 pr_1215457 (by decide) (by decide) (by decide)
  have h26423 := hC.1 26423 1215457 h1215457 pr_26423 (by decide) (by decide) (by decide)
  exact hC.2.1 3 26423 h26423 pr_3 (by decide) (by decide) (by decide)

theorem cls_1163 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 1163) → p ∈ P) : False := by
  have h558241 := start 558241 pr_558241 (by decide) (by decide) (by decide +kernel)
  have h279121 := hC.1 279121 558241 h558241 pr_279121 (by decide) (by decide) (by decide)
  have h67 := hC.1 67 279121 h279121 pr_67 (by decide) (by decide) (by decide)
  have h17 := hC.1 17 67 h67 pr_17 (by decide) (by decide) (by decide)
  exact hC.2.1 3 17 h17 pr_3 (by decide) (by decide) (by decide)

theorem cls_1193 (P : Finset ℕ) (hC : Closed P)
    (start : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ 1 + 2 ^ (8 * 1193) → p ∈ P) : False := by
  have h38177 := start 38177 pr_38177 (by decide) (by decide) (by decide +kernel)
  exact hC.2.1 3 38177 h38177 pr_3 (by decide) (by decide) (by decide)

set_option maxHeartbeats 4000000 in
theorem sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (he : Even (n.factorization 257)) :
    (1024 ∣ n.factorization 257) ∧
    (∀ d ∈ ({5, 7, 17, 19, 31, 43, 47, 67, 89, 97, 101, 107, 131, 163, 173, 191, 193, 211, 223, 229, 233, 317, 331, 353, 359, 373, 383, 389, 397, 409, 443, 449, 457, 463, 479, 487, 503, 523, 547, 571, 587, 613, 673, 701, 739, 751, 757, 769, 821, 827, 863, 881, 907, 941, 953, 991, 1019, 1091, 1151, 1163, 1193} : Finset ℕ), padicValNat 2 n % (16 * d) ≠ 8 * d) := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, uniq, _, _, noSquare, kroot, kforb⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have hC : Closed P := by
    refine ⟨?_, ?_, ?_⟩
    · intro q p hp hq hq2 hqz hd
      exact successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
    · intro q p hp hq hq2 hqz hd
      exact noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
    · intro c p p' hp hp' hc hc2 hcz hd hd' hne
      exact hne (uniq c hc hc2 (by simpa only [Finset.mem_singleton] using hcz) p hp p' hp' hd hd')
  refine ⟨?_, ?_⟩
  · have kstart (t p : ℕ) (bad : n.factorization 257 % (2 * t) = t)
        (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 257 ^ t) : p ∈ P :=
      kroot p hp hp2 (by simpa only [Finset.mem_singleton] using hpz)
        (hd.trans (one_add_pow_dvd_of_odd_mul (z := 257) bad))
    have kbad (t c p : ℕ) (bad : n.factorization 257 % (2 * t) = t) (hp : p ∈ P)
        (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 257) (hd : c ∣ 1 + 257 ^ t) (hd' : c ∣ p + 1) :
        False :=
      kforb c hc hc2 (by simpa only [Finset.mem_singleton] using hcz)
        (hd.trans (one_add_pow_dvd_of_odd_mul (z := 257) bad)) p hp hd'
    rcases v2_cases _ (Nat.even_iff.mp he) with bad | bad | bad | bad | bad | bad | bad | bad | bad | hdone
    · exact (kcls_1 P hC (fun p hp hp2 hpz hd => kstart 2 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 2 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_2 P hC (fun p hp hp2 hpz hd => kstart 4 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 4 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_3 P hC (fun p hp hp2 hpz hd => kstart 8 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 8 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_4 P hC (fun p hp hp2 hpz hd => kstart 16 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 16 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_5 P hC (fun p hp hp2 hpz hd => kstart 32 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 32 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_6 P hC (fun p hp hp2 hpz hd => kstart 64 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 64 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_7 P hC (fun p hp hp2 hpz hd => kstart 128 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 128 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_8 P hC (fun p hp hp2 hpz hd => kstart 256 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 256 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact (kcls_9 P hC (fun p hp hp2 hpz hd => kstart 512 p bad hp hp2 hpz hd)
        (fun c p hp hc hc2 hcz hd hd2 => kbad 512 c p bad hp hc hc2 hcz hd hd2)).elim
    · exact hdone
  · have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
        (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P := by
      have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
        simpa only [← Nat.mul_assoc] using bad
      have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
      apply root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz)
      rw [add_comm (2 ^ padicValNat 2 n) 1]
      exact hd.trans hpow
    intro d hd bad
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cls_5 P hC (fun p hp hp2 hpz hd => start 5 p bad hp hp2 hpz hd)
    · exact cls_7 P hC (fun p hp hp2 hpz hd => start 7 p bad hp hp2 hpz hd)
    · exact cls_17 P hC (fun p hp hp2 hpz hd => start 17 p bad hp hp2 hpz hd)
    · exact cls_19 P hC (fun p hp hp2 hpz hd => start 19 p bad hp hp2 hpz hd)
    · exact cls_31 P hC (fun p hp hp2 hpz hd => start 31 p bad hp hp2 hpz hd)
    · exact cls_43 P hC (fun p hp hp2 hpz hd => start 43 p bad hp hp2 hpz hd)
    · exact cls_47 P hC (fun p hp hp2 hpz hd => start 47 p bad hp hp2 hpz hd)
    · exact cls_67 P hC (fun p hp hp2 hpz hd => start 67 p bad hp hp2 hpz hd)
    · exact cls_89 P hC (fun p hp hp2 hpz hd => start 89 p bad hp hp2 hpz hd)
    · exact cls_97 P hC (fun p hp hp2 hpz hd => start 97 p bad hp hp2 hpz hd)
    · exact cls_101 P hC (fun p hp hp2 hpz hd => start 101 p bad hp hp2 hpz hd)
    · exact cls_107 P hC (fun p hp hp2 hpz hd => start 107 p bad hp hp2 hpz hd)
    · exact cls_131 P hC (fun p hp hp2 hpz hd => start 131 p bad hp hp2 hpz hd)
    · exact cls_163 P hC (fun p hp hp2 hpz hd => start 163 p bad hp hp2 hpz hd)
    · exact cls_173 P hC (fun p hp hp2 hpz hd => start 173 p bad hp hp2 hpz hd)
    · exact cls_191 P hC (fun p hp hp2 hpz hd => start 191 p bad hp hp2 hpz hd)
    · exact cls_193 P hC (fun p hp hp2 hpz hd => start 193 p bad hp hp2 hpz hd)
    · exact cls_211 P hC (fun p hp hp2 hpz hd => start 211 p bad hp hp2 hpz hd)
    · exact cls_223 P hC (fun p hp hp2 hpz hd => start 223 p bad hp hp2 hpz hd)
    · exact cls_229 P hC (fun p hp hp2 hpz hd => start 229 p bad hp hp2 hpz hd)
    · exact cls_233 P hC (fun p hp hp2 hpz hd => start 233 p bad hp hp2 hpz hd)
    · exact cls_317 P hC (fun p hp hp2 hpz hd => start 317 p bad hp hp2 hpz hd)
    · exact cls_331 P hC (fun p hp hp2 hpz hd => start 331 p bad hp hp2 hpz hd)
    · exact cls_353 P hC (fun p hp hp2 hpz hd => start 353 p bad hp hp2 hpz hd)
    · exact cls_359 P hC (fun p hp hp2 hpz hd => start 359 p bad hp hp2 hpz hd)
    · exact cls_373 P hC (fun p hp hp2 hpz hd => start 373 p bad hp hp2 hpz hd)
    · exact cls_383 P hC (fun p hp hp2 hpz hd => start 383 p bad hp hp2 hpz hd)
    · exact cls_389 P hC (fun p hp hp2 hpz hd => start 389 p bad hp hp2 hpz hd)
    · exact cls_397 P hC (fun p hp hp2 hpz hd => start 397 p bad hp hp2 hpz hd)
    · exact cls_409 P hC (fun p hp hp2 hpz hd => start 409 p bad hp hp2 hpz hd)
    · exact cls_443 P hC (fun p hp hp2 hpz hd => start 443 p bad hp hp2 hpz hd)
    · exact cls_449 P hC (fun p hp hp2 hpz hd => start 449 p bad hp hp2 hpz hd)
    · exact cls_457 P hC (fun p hp hp2 hpz hd => start 457 p bad hp hp2 hpz hd)
    · exact cls_463 P hC (fun p hp hp2 hpz hd => start 463 p bad hp hp2 hpz hd)
    · exact cls_479 P hC (fun p hp hp2 hpz hd => start 479 p bad hp hp2 hpz hd)
    · exact cls_487 P hC (fun p hp hp2 hpz hd => start 487 p bad hp hp2 hpz hd)
    · exact cls_503 P hC (fun p hp hp2 hpz hd => start 503 p bad hp hp2 hpz hd)
    · exact cls_523 P hC (fun p hp hp2 hpz hd => start 523 p bad hp hp2 hpz hd)
    · exact cls_547 P hC (fun p hp hp2 hpz hd => start 547 p bad hp hp2 hpz hd)
    · exact cls_571 P hC (fun p hp hp2 hpz hd => start 571 p bad hp hp2 hpz hd)
    · exact cls_587 P hC (fun p hp hp2 hpz hd => start 587 p bad hp hp2 hpz hd)
    · exact cls_613 P hC (fun p hp hp2 hpz hd => start 613 p bad hp hp2 hpz hd)
    · exact cls_673 P hC (fun p hp hp2 hpz hd => start 673 p bad hp hp2 hpz hd)
    · exact cls_701 P hC (fun p hp hp2 hpz hd => start 701 p bad hp hp2 hpz hd)
    · exact cls_739 P hC (fun p hp hp2 hpz hd => start 739 p bad hp hp2 hpz hd)
    · exact cls_751 P hC (fun p hp hp2 hpz hd => start 751 p bad hp hp2 hpz hd)
    · exact cls_757 P hC (fun p hp hp2 hpz hd => start 757 p bad hp hp2 hpz hd)
    · exact cls_769 P hC (fun p hp hp2 hpz hd => start 769 p bad hp hp2 hpz hd)
    · exact cls_821 P hC (fun p hp hp2 hpz hd => start 821 p bad hp hp2 hpz hd)
    · exact cls_827 P hC (fun p hp hp2 hpz hd => start 827 p bad hp hp2 hpz hd)
    · exact cls_863 P hC (fun p hp hp2 hpz hd => start 863 p bad hp hp2 hpz hd)
    · exact cls_881 P hC (fun p hp hp2 hpz hd => start 881 p bad hp hp2 hpz hd)
    · exact cls_907 P hC (fun p hp hp2 hpz hd => start 907 p bad hp hp2 hpz hd)
    · exact cls_941 P hC (fun p hp hp2 hpz hd => start 941 p bad hp hp2 hpz hd)
    · exact cls_953 P hC (fun p hp hp2 hpz hd => start 953 p bad hp hp2 hpz hd)
    · exact cls_991 P hC (fun p hp hp2 hpz hd => start 991 p bad hp hp2 hpz hd)
    · exact cls_1019 P hC (fun p hp hp2 hpz hd => start 1019 p bad hp hp2 hpz hd)
    · exact cls_1091 P hC (fun p hp hp2 hpz hd => start 1091 p bad hp hp2 hpz hd)
    · exact cls_1151 P hC (fun p hp hp2 hpz hd => start 1151 p bad hp hp2 hpz hd)
    · exact cls_1163 P hC (fun p hp hp2 hpz hd => start 1163 p bad hp hp2 hpz hd)
    · exact cls_1193 P hC (fun p hp hp2 hpz hd => start 1193 p bad hp hp2 hpz hd)

end OMA.P_Erdos1052_sieve257_more

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2_H2_R1.H1 := by
  intro n hn hs _ he
  exact OMA.P_Erdos1052_sieve257_more.sieve hn hs he
