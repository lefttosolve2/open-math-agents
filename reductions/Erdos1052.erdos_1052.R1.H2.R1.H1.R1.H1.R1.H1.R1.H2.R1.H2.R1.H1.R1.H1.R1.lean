import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n = 2 mod 4, a >= 262, the parent's base and survivor conditions hold, and a mod 12 = 6)
-- by whether a = padicValNat 2 n is an odd multiple of 706 (the smallest class d = 2 mod 4 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- As in the parent, the hypotheses state the excluded classes d = 2k (k odd) by their SURVIVORS, now for k <= 9748.
-- Classes with 3 | k are not listed: with a = 6 mod 12 and 9 not dividing a/2 (base condition, d = 18), 2k with k = 3j is open exactly when 2j is.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x91_sieve: when a mod 12 = 6 (so a mod 12j = 6j exactly when a mod 4j = 2j, for j prime to 6), the chain of 2^(6j) + 1
--   closes for 445 new odd j prime to 3, 283 <= j <= 9743, so a is no odd multiple of 2j.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in more than 7 factors of 3 on the left (12), a prime with two sources (117), a prime dividing both 2^d+1 and some p+1 (239), a square dividing some p+1 (74), a prime dividing both 3^7+1 and some p+1 (3).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   x91_v*: a kernel computation that every odd k <= 9748 prime to 3 outside the new survivor list is excluded by the
--   parent's survivor form or has a divisor j with 2j excluded.
--
-- H1 (OPEN): a mod 1412 = 706.   H2 (OPEN): a mod 1412 <> 706.
-- Both keep all parent conditions and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main

-- H1: a is bounded when a mod 1412 = 706.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 12 = 6 →
    padicValNat 2 n % 1412 = 706 →
    (∀ k, k ≤ 9748 → k % 2 = 1 → k % 3 ≠ 0 → k ∉ ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 1412 <> 706.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 4 = 2 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 12 = 6 →
    padicValNat 2 n % 1412 ≠ 706 →
    (∀ k, k ≤ 9748 → k % 2 = 1 → k % 3 ≠ 0 → k ∉ ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

-- With a = 6 mod 12, an odd multiple of d (d = 2 mod 4, 3 not dividing d) is an odd multiple of 3d.
theorem x91_six {m d : ℕ} (h12 : m % 12 = 6) (h : m % (2 * d) = d) (h3 : d % 3 ≠ 0) :
    m % (2 * (3 * d)) = 3 * d := by
  have h1 := Nat.div_add_mod m (2 * d)
  rw [h] at h1
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp at h; omega
    · exact h0
  have hm1 : m = d * (2 * (m / (2 * d)) + 1) := by
    calc m = 2 * d * (m / (2 * d)) + d := h1.symm
      _ = d * (2 * (m / (2 * d)) + 1) := by ring
  have h3m : 3 ∣ d * (2 * (m / (2 * d)) + 1) := by rw [← hm1]; omega
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3m with h' | h'
  · omega
  · obtain ⟨s, hs⟩ : ∃ s, 2 * (m / (2 * d)) + 1 = 3 * (2 * s + 1) := ⟨(2 * (m / (2 * d)) + 1) / 6, by omega⟩
    have hm : m = 3 * d + 2 * (3 * d) * s := by rw [hm1, hs]; ring
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
theorem x91_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 1698) = 1698 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 1698) h6  -- d = 1698: 5 | 2^1698+1, 3830689+1
    rw [show (2:ℕ) ^ 1698 = (2 ^ 200) ^ 8 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3830689 : 3830689 ∈ P := S2 3830689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3830689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 3830689 g3830689 (by norm_num)
  · have h6 : m % (2 * 2238) = 2238 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 2238) h6  -- d = 2238: 19^2 | 22381+1
    rw [show (2:ℕ) ^ 2238 = (2 ^ 200) ^ 11 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g22381 : 22381 ∈ P := S2 22381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22381 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 22381 g22381 (by norm_num)
  · have h6 : m % (2 * 2778) = 2778 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 2778) h6  -- d = 2778: 7 | 13+1, 5557+1
    rw [show (2:ℕ) ^ 2778 = (2 ^ 200) ^ 13 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5557 : 5557 ∈ P := S2 5557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5557 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 5557 g5557 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 3282) = 3282 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3282) h6  -- d = 3282: 5 | 2^3282+1, 144409+1
    rw [show (2:ℕ) ^ 3282 = (2 ^ 200) ^ 16 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g288817 : 288817 ∈ P := S2 288817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 288817 (by norm_num))
    have g144409 : 144409 ∈ P := S1 144409 (by norm_num) (by norm_num) (hnz (by norm_num)) 288817 g288817 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 144409 g144409 (by norm_num)
  · have h6 : m % (2 * 3558) = 3558 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3558) h6  -- d = 3558: 5 | 2^3558+1, 56929+1
    rw [show (2:ℕ) ^ 3558 = (2 ^ 200) ^ 17 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56929 : 56929 ∈ P := S2 56929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 56929 g56929 (by norm_num)
  · have h6 : m % (2 * 3642) = 3642 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3642) h6  -- d = 3642: 13 | 2^3642+1, 857+1
    rw [show (2:ℕ) ^ 3642 = (2 ^ 200) ^ 18 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29137 : 29137 ∈ P := S2 29137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29137 (by norm_num))
    have g857 : 857 ∈ P := S1 857 (by norm_num) (by norm_num) (hnz (by norm_num)) 29137 g29137 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 857 g857 (by norm_num)
  · have h6 : m % (2 * 3858) = 3858 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3858) h6  -- d = 3858: 13 | 2^3858+1, 169753+1
    rw [show (2:ℕ) ^ 3858 = (2 ^ 200) ^ 19 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g169753 : 169753 ∈ P := S2 169753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 169753 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 169753 g169753 (by norm_num)
  · have h6 : m % (2 * 3918) = 3918 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3918) h6  -- d = 3918: 5 | 2^3918+1, 1069+1
    rw [show (2:ℕ) ^ 3918 = (2 ^ 200) ^ 19 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1684741 : 1684741 ∈ P := S2 1684741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1684741 (by norm_num))
    have g842371 : 842371 ∈ P := S1 842371 (by norm_num) (by norm_num) (hnz (by norm_num)) 1684741 g1684741 (by norm_num)
    have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 842371 g842371 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1069 g1069 (by norm_num)
  · have h6 : m % (2 * 3966) = 3966 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 3966) h6  -- d = 3966: 31 | 126913+1, 3967+1
    rw [show (2:ℕ) ^ 3966 = (2 ^ 200) ^ 19 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g126913 : 126913 ∈ P := S2 126913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126913 (by norm_num))
    have g7933 : 7933 ∈ P := S2 7933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7933 (by norm_num))
    have g3967 : 3967 ∈ P := S1 3967 (by norm_num) (by norm_num) (hnz (by norm_num)) 7933 g7933 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 126913 g126913 3967 g3967 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 4062) = 4062 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4062) h6  -- d = 4062: 7 | 13+1, 5417+1
    rw [show (2:ℕ) ^ 4062 = (2 ^ 200) ^ 20 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5417 : 5417 ∈ P := S2 5417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5417 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 5417 g5417 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 4098) = 4098 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4098) h6  -- d = 4098: 5 | 2^4098+1, 967129+1
    rw [show (2:ℕ) ^ 4098 = (2 ^ 200) ^ 20 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g967129 : 967129 ∈ P := S2 967129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 967129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 967129 g967129 (by norm_num)
  · have h6 : m % (2 * 4206) = 4206 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4206) h6  -- d = 4206: 7 | 13+1, 3305917+1
    rw [show (2:ℕ) ^ 4206 = (2 ^ 200) ^ 21 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3305917 : 3305917 ∈ P := S2 3305917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3305917 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3305917 g3305917 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 4614) = 4614 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4614) h6  -- d = 4614: 5 | 2^4614+1, 32307229+1
    rw [show (2:ℕ) ^ 4614 = (2 ^ 200) ^ 23 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32307229 : 32307229 ∈ P := S2 32307229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32307229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 32307229 g32307229 (by norm_num)
  · have h6 : m % (2 * 4782) = 4782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4782) h6  -- d = 4782: 7 | 13+1, 223+1
    rw [show (2:ℕ) ^ 4782 = (2 ^ 200) ^ 23 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g86077 : 86077 ∈ P := S2 86077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86077 (by norm_num))
    have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 86077 g86077 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 223 g223 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 4926) = 4926 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4926) h6  -- d = 4926: 5 | 2^4926+1, 39409+1
    rw [show (2:ℕ) ^ 4926 = (2 ^ 200) ^ 24 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39409 : 39409 ∈ P := S2 39409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39409 g39409 (by norm_num)
  · have h6 : m % (2 * 4974) = 4974 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 4974) h6  -- d = 4974: 5^2 | 9949+1
    rw [show (2:ℕ) ^ 4974 = (2 ^ 200) ^ 24 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9949 : 9949 ∈ P := S2 9949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 9949 g9949 (by norm_num)
  · have h6 : m % (2 * 5322) = 5322 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 5322) h6  -- d = 5322: 3^8 | (2^5322+1) prod (p+1), p in {5, 101, 4637, 137, 17, 773}
    rw [show (2:ℕ) ^ 5322 = (2 ^ 200) ^ 26 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g936673 : 936673 ∈ P := S2 936673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 936673 (by norm_num))
    have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 936673 g936673 (by norm_num)
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 936673 g936673 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g101 (by simp) (by norm_num : 3 ^ 1 ∣ 101 + 1)
    have b3 := bud_cons b2 g4637 (by simp) (by norm_num : 3 ^ 1 ∣ 4637 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b6 := bud_cons b5 g773 (by simp) (by norm_num : 3 ^ 2 ∣ 773 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have h6 : m % (2 * 5442) = 5442 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 5442) h6  -- d = 5442: 13 | 2^5442+1, 370057+1
    rw [show (2:ℕ) ^ 5442 = (2 ^ 200) ^ 27 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g370057 : 370057 ∈ P := S2 370057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 370057 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 370057 g370057 (by norm_num)
  · have h6 : m % (2 * 5718) = 5718 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 5718) h6  -- d = 5718: 7 | 13+1, 11437+1
    rw [show (2:ℕ) ^ 5718 = (2 ^ 200) ^ 28 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g11437 : 11437 ∈ P := S2 11437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11437 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 11437 g11437 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 5862) = 5862 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 5862) h6  -- d = 5862: 31^2 | 117241+1
    rw [show (2:ℕ) ^ 5862 = (2 ^ 200) ^ 29 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g117241 : 117241 ∈ P := S2 117241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117241 (by norm_num))
    exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 117241 g117241 (by norm_num)
  · have h6 : m % (2 * 5898) = 5898 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 5898) h6  -- d = 5898: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 5898 = (2 ^ 200) ^ 29 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g23593 : 23593 ∈ P := S2 23593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23593 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 23593 g23593 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 6126) = 6126 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 6126) h6  -- d = 6126: 5 | 2^6126+1, 171529+1
    rw [show (2:ℕ) ^ 6126 = (2 ^ 200) ^ 30 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171529 : 171529 ∈ P := S2 171529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171529 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 171529 g171529 (by norm_num)
  · have h6 : m % (2 * 6234) = 6234 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 6234) h6  -- d = 6234: 7 | 13+1, 4157+1
    rw [show (2:ℕ) ^ 6234 = (2 ^ 200) ^ 31 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4157 : 4157 ∈ P := S2 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4157 g4157 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 6774) = 6774 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 6774) h6  -- d = 6774: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 6774 = (2 ^ 200) ^ 33 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4517 : 4517 ∈ P := S2 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 7158) = 7158 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 7158) h6  -- d = 7158: 11 | 214741+1, 43+1
    rw [show (2:ℕ) ^ 7158 = (2 ^ 200) ^ 35 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214741 : 214741 ∈ P := S2 214741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214741 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 43 g43 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 7278) = 7278 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 7278) h6  -- d = 7278: 5 | 2^7278+1, 29+1
    rw [show (2:ℕ) ^ 7278 = (2 ^ 200) ^ 36 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14557 : 14557 ∈ P := S2 14557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14557 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 14557 g14557 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 7674) = 7674 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 7674) h6  -- d = 7674: 5^2 | 15349+1
    rw [show (2:ℕ) ^ 7674 = (2 ^ 200) ^ 38 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15349 : 15349 ∈ P := S2 15349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 15349 g15349 (by norm_num)
  · have h6 : m % (2 * 7746) = 7746 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 7746) h6  -- d = 7746: 107 | 433777+1, 641+1
    rw [show (2:ℕ) ^ 7746 = (2 ^ 200) ^ 38 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g867553 : 867553 ∈ P := S2 867553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 867553 (by norm_num))
    have g433777 : 433777 ∈ P := S1 433777 (by norm_num) (by norm_num) (hnz (by norm_num)) 867553 g867553 (by norm_num)
    have g4229317 : 4229317 ∈ P := S2 4229317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4229317 (by norm_num))
    have g641 : 641 ∈ P := S1 641 (by norm_num) (by norm_num) (hnz (by norm_num)) 4229317 g4229317 (by norm_num)
    exact absurd (S3 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 433777 g433777 641 g641 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 7926) = 7926 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 7926) h6  -- d = 7926: 5 | 2^7926+1, 63409+1
    rw [show (2:ℕ) ^ 7926 = (2 ^ 200) ^ 39 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g63409 : 63409 ∈ P := S2 63409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 63409 g63409 (by norm_num)
  · have h6 : m % (2 * 8238) = 8238 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 8238) h6  -- d = 8238: 7 | 13+1, 16477+1
    rw [show (2:ℕ) ^ 8238 = (2 ^ 200) ^ 41 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g16477 : 16477 ∈ P := S2 16477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 16477 g16477 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 8598) = 8598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 8598) h6  -- d = 8598: 5 | 2^8598+1, 379+1
    rw [show (2:ℕ) ^ 8598 = (2 ^ 200) ^ 42 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1478857 : 1478857 ∈ P := S2 1478857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1478857 (by norm_num))
    have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 1478857 g1478857 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 379 g379 (by norm_num)
  · have h6 : m % (2 * 8682) = 8682 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 8682) h6  -- d = 8682: 5 | 2^8682+1, 34729+1
    rw [show (2:ℕ) ^ 8682 = (2 ^ 200) ^ 43 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34729 : 34729 ∈ P := S2 34729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 34729 g34729 (by norm_num)
  · have h6 : m % (2 * 8754) = 8754 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 8754) h6  -- d = 8754: 5 | 2^8754+1, 17509+1
    rw [show (2:ℕ) ^ 8754 = (2 ^ 200) ^ 43 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17509 : 17509 ∈ P := S2 17509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17509 g17509 (by norm_num)
  · have h6 : m % (2 * 8994) = 8994 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 8994) h6  -- d = 8994: 5 | 2^8994+1, 17989+1
    rw [show (2:ℕ) ^ 8994 = (2 ^ 200) ^ 44 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17989 : 17989 ∈ P := S2 17989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 17989 g17989 (by norm_num)
  · have h6 : m % (2 * 9138) = 9138 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9138) h6  -- d = 9138: 5 | 2^9138+1, 100519+1
    rw [show (2:ℕ) ^ 9138 = (2 ^ 200) ^ 45 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201037 : 201037 ∈ P := S2 201037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201037 (by norm_num))
    have g100519 : 100519 ∈ P := S1 100519 (by norm_num) (by norm_num) (hnz (by norm_num)) 201037 g201037 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 100519 g100519 (by norm_num)
  · have h6 : m % (2 * 9186) = 9186 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9186) h6  -- d = 9186: 7 | 13+1, 55117+1
    rw [show (2:ℕ) ^ 9186 = (2 ^ 200) ^ 45 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g55117 : 55117 ∈ P := S2 55117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55117 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 55117 g55117 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 9294) = 9294 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9294) h6  -- d = 9294: 7 | 13+1, 74353+1
    rw [show (2:ℕ) ^ 9294 = (2 ^ 200) ^ 46 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g74353 : 74353 ∈ P := S2 74353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74353 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 74353 g74353 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 9318) = 9318 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9318) h6  -- d = 9318: 5 | 2^9318+1, 9319+1
    rw [show (2:ℕ) ^ 9318 = (2 ^ 200) ^ 46 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18637 : 18637 ∈ P := S2 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18637 (by norm_num))
    have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9319 g9319 (by norm_num)
  · have h6 : m % (2 * 9354) = 9354 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9354) h6  -- d = 9354: 5 | 2^9354+1, 299329+1
    rw [show (2:ℕ) ^ 9354 = (2 ^ 200) ^ 46 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g299329 : 299329 ∈ P := S2 299329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 299329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 299329 g299329 (by norm_num)
  · have h6 : m % (2 * 9678) = 9678 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9678) h6  -- d = 9678: 3^8 | (2^9678+1) prod (p+1), p in {5, 17, 63761, 137, 23, 2657, 443}
    rw [show (2:ℕ) ^ 9678 = (2 ^ 200) ^ 48 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g2167873 : 2167873 ∈ P := S2 2167873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2167873 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167873 g2167873 (by norm_num)
    have g63761 : 63761 ∈ P := S1 63761 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167873 g2167873 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g10627 : 10627 ∈ P := S1 10627 (by norm_num) (by norm_num) (hnz (by norm_num)) 63761 g63761 (by norm_num)
    have g2657 : 2657 ∈ P := S1 2657 (by norm_num) (by norm_num) (hnz (by norm_num)) 10627 g10627 (by norm_num)
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 2657 g2657 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b3 := bud_cons b2 g63761 (by simp) (by norm_num : 3 ^ 1 ∣ 63761 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g2657 (by simp) (by norm_num : 3 ^ 1 ∣ 2657 + 1)
    have b7 := bud_cons b6 g443 (by simp) (by norm_num : 3 ^ 1 ∣ 443 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have h6 : m % (2 * 9942) = 9942 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 9942) h6  -- d = 9942: 5 | 2^9942+1, 39769+1
    rw [show (2:ℕ) ^ 9942 = (2 ^ 200) ^ 49 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g79537 : 79537 ∈ P := S2 79537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 79537 (by norm_num))
    have g39769 : 39769 ∈ P := S1 39769 (by norm_num) (by norm_num) (hnz (by norm_num)) 79537 g79537 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39769 g39769 (by norm_num)
  · have h6 : m % (2 * 10014) = 10014 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 10014) h6  -- d = 10014: 5 | 2^10014+1, 20029+1
    rw [show (2:ℕ) ^ 10014 = (2 ^ 200) ^ 50 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20029 : 20029 ∈ P := S2 20029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 20029 g20029 (by norm_num)
  · have h6 : m % (2 * 10326) = 10326 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 10326) h6  -- d = 10326: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 10326 = (2 ^ 200) ^ 51 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g96377 : 96377 ∈ P := S2 96377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96377 (by norm_num))
    have g16063 : 16063 ∈ P := S1 16063 (by norm_num) (by norm_num) (hnz (by norm_num)) 96377 g96377 (by norm_num)
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 16063 g16063 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 10554) = 10554 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 10554) h6  -- d = 10554: 13 | 2^10554+1, 1794181+1
    rw [show (2:ℕ) ^ 10554 = (2 ^ 200) ^ 52 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1794181 : 1794181 ∈ P := S2 1794181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1794181 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1794181 g1794181 (by norm_num)
  · have h6 : m % (2 * 10806) = 10806 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 10806) h6  -- d = 10806: 5 | 2^10806+1, 518689+1
    rw [show (2:ℕ) ^ 10806 = (2 ^ 200) ^ 54 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g518689 : 518689 ∈ P := S2 518689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 518689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 518689 g518689 (by norm_num)
  · have h6 : m % (2 * 11262) = 11262 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 11262) h6  -- d = 11262: 5 | 2^11262+1, 157669+1
    rw [show (2:ℕ) ^ 11262 = (2 ^ 200) ^ 56 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157669 : 157669 ∈ P := S2 157669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 157669 g157669 (by norm_num)
  · have h6 : m % (2 * 11478) = 11478 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 11478) h6  -- d = 11478: 13 | 2^11478+1, 619813+1
    rw [show (2:ℕ) ^ 11478 = (2 ^ 200) ^ 57 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g619813 : 619813 ∈ P := S2 619813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 619813 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 619813 g619813 (by norm_num)
  · have h6 : m % (2 * 11874) = 11874 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 11874) h6  -- d = 11874: 7 | 13+1, 6221977+1
    rw [show (2:ℕ) ^ 11874 = (2 ^ 200) ^ 59 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g6221977 : 6221977 ∈ P := S2 6221977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6221977 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6221977 g6221977 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 11982) = 11982 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 11982) h6  -- d = 11982: 7 | 13+1, 95857+1
    rw [show (2:ℕ) ^ 11982 = (2 ^ 200) ^ 59 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g95857 : 95857 ∈ P := S2 95857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95857 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 95857 g95857 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 11994) = 11994 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 11994) h6  -- d = 11994: 7 | 13+1, 47977+1
    rw [show (2:ℕ) ^ 11994 = (2 ^ 200) ^ 59 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g47977 : 47977 ∈ P := S2 47977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47977 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 47977 g47977 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 12018) = 12018 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 12018) h6  -- d = 12018: 13 | 2^12018+1, 48073+1
    rw [show (2:ℕ) ^ 12018 = (2 ^ 200) ^ 60 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g48073 : 48073 ∈ P := S2 48073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48073 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 48073 g48073 (by norm_num)
  · have h6 : m % (2 * 12378) = 12378 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 12378) h6  -- d = 12378: 13 | 2^12378+1, 7877+1
    rw [show (2:ℕ) ^ 12378 = (2 ^ 200) ^ 61 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g173293 : 173293 ∈ P := S2 173293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173293 (by norm_num))
    have g7877 : 7877 ∈ P := S1 7877 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 7877 g7877 (by norm_num)
  · have h6 : m % (2 * 12678) = 12678 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 12678) h6  -- d = 12678: 5 | 2^12678+1, 409+1
    rw [show (2:ℕ) ^ 12678 = (2 ^ 200) ^ 63 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25357 : 25357 ∈ P := S2 25357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25357 (by norm_num))
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 25357 g25357 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 409 g409 (by norm_num)
  · have h6 : m % (2 * 12966) = 12966 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 12966) h6  -- d = 12966: 7 | 13+1, 77797+1
    rw [show (2:ℕ) ^ 12966 = (2 ^ 200) ^ 64 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g77797 : 77797 ∈ P := S2 77797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77797 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 77797 g77797 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 13074) = 13074 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 13074) h6  -- d = 13074: 5 | 2^13074+1, 287629+1
    rw [show (2:ℕ) ^ 13074 = (2 ^ 200) ^ 65 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g287629 : 287629 ∈ P := S2 287629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 287629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 287629 g287629 (by norm_num)
  · have h6 : m % (2 * 13722) = 13722 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 13722) h6  -- d = 13722: 5 | 2^13722+1, 603769+1
    rw [show (2:ℕ) ^ 13722 = (2 ^ 200) ^ 68 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g603769 : 603769 ∈ P := S2 603769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 603769 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 603769 g603769 (by norm_num)
  · have h6 : m % (2 * 13782) = 13782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 13782) h6  -- d = 13782: 5^2 | 349+1
    rw [show (2:ℕ) ^ 13782 = (2 ^ 200) ^ 68 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2756401 : 2756401 ∈ P := S2 2756401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2756401 (by norm_num))
    have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 2756401 g2756401 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 349 g349 (by norm_num)
  · have h6 : m % (2 * 14142) = 14142 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 14142) h6  -- d = 14142: 5 | 2^14142+1, 56569+1
    rw [show (2:ℕ) ^ 14142 = (2 ^ 200) ^ 70 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56569 : 56569 ∈ P := S2 56569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56569 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 56569 g56569 (by norm_num)
  · have h6 : m % (2 * 14286) = 14286 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 14286) h6  -- d = 14286: 7 | 13+1, 28573+1
    rw [show (2:ℕ) ^ 14286 = (2 ^ 200) ^ 71 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g28573 : 28573 ∈ P := S2 28573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28573 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 28573 g28573 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 14466) = 14466 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 14466) h6  -- d = 14466: 19 | 37+1, 11500471+1
    rw [show (2:ℕ) ^ 14466 = (2 ^ 200) ^ 72 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28933 : 28933 ∈ P := S2 28933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28933 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 28933 g28933 (by norm_num)
    have g23000941 : 23000941 ∈ P := S2 23000941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23000941 (by norm_num))
    have g11500471 : 11500471 ∈ P := S1 11500471 (by norm_num) (by norm_num) (hnz (by norm_num)) 23000941 g23000941 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 11500471 g11500471 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 14862) = 14862 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 14862) h6  -- d = 14862: 11^2 | 2912953+1
    rw [show (2:ℕ) ^ 14862 = (2 ^ 200) ^ 74 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2912953 : 2912953 ∈ P := S2 2912953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2912953 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2912953 g2912953 (by norm_num)
  · have h6 : m % (2 * 15126) = 15126 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15126) h6  -- d = 15126: 7 | 13+1, 30253+1
    rw [show (2:ℕ) ^ 15126 = (2 ^ 200) ^ 75 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30253 : 30253 ∈ P := S2 30253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30253 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 30253 g30253 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 15258) = 15258 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15258) h6  -- d = 15258: 5 | 2^15258+1, 1312189+1
    rw [show (2:ℕ) ^ 15258 = (2 ^ 200) ^ 76 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1312189 : 1312189 ∈ P := S2 1312189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1312189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1312189 g1312189 (by norm_num)
  · have h6 : m % (2 * 15342) = 15342 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15342) h6  -- d = 15342: 5 | 2^15342+1, 214789+1
    rw [show (2:ℕ) ^ 15342 = (2 ^ 200) ^ 76 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g214789 : 214789 ∈ P := S2 214789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 214789 g214789 (by norm_num)
  · have h6 : m % (2 * 15546) = 15546 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15546) h6  -- d = 15546: 13 | 2^15546+1, 2036527+1
    rw [show (2:ℕ) ^ 15546 = (2 ^ 200) ^ 77 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4073053 : 4073053 ∈ P := S2 4073053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4073053 (by norm_num))
    have g2036527 : 2036527 ∈ P := S1 2036527 (by norm_num) (by norm_num) (hnz (by norm_num)) 4073053 g4073053 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2036527 g2036527 (by norm_num)
  · have h6 : m % (2 * 15726) = 15726 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15726) h6  -- d = 15726: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 15726 = (2 ^ 200) ^ 78 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g18745393 : 18745393 ∈ P := S2 18745393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18745393 (by norm_num))
    have g139891 : 139891 ∈ P := S1 139891 (by norm_num) (by norm_num) (hnz (by norm_num)) 18745393 g18745393 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 139891 g139891 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 15942) = 15942 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15942) h6  -- d = 15942: 5 | 2^15942+1, 79+1
    rw [show (2:ℕ) ^ 15942 = (2 ^ 200) ^ 79 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g159421 : 159421 ∈ P := S2 159421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159421 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 159421 g159421 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have h6 : m % (2 * 15954) = 15954 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 15954) h6  -- d = 15954: 5^2 | 191449+1
    rw [show (2:ℕ) ^ 15954 = (2 ^ 200) ^ 79 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g191449 : 191449 ∈ P := S2 191449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 191449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 191449 g191449 (by norm_num)
  · have h6 : m % (2 * 16158) = 16158 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 16158) h6  -- d = 16158: 3^8 | (2^16158+1) prod (p+1), p in {5, 17, 1901, 137, 317, 23, 53}
    rw [show (2:ℕ) ^ 16158 = (2 ^ 200) ^ 80 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g64633 : 64633 ∈ P := S2 64633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64633 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 64633 g64633 (by norm_num)
    have g1901 : 1901 ∈ P := S1 1901 (by norm_num) (by norm_num) (hnz (by norm_num)) 64633 g64633 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g317 : 317 ∈ P := S1 317 (by norm_num) (by norm_num) (hnz (by norm_num)) 1901 g1901 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 317 g317 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b3 := bud_cons b2 g1901 (by simp) (by norm_num : 3 ^ 1 ∣ 1901 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g317 (by simp) (by norm_num : 3 ^ 1 ∣ 317 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have h6 : m % (2 * 16314) = 16314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 16314) h6  -- d = 16314: 7 | 13+1, 8385397+1
    rw [show (2:ℕ) ^ 16314 = (2 ^ 200) ^ 81 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g8385397 : 8385397 ∈ P := S2 8385397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8385397 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 8385397 g8385397 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 16494) = 16494 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 16494) h6  -- d = 16494: 5 | 2^16494+1, 527809+1
    rw [show (2:ℕ) ^ 16494 = (2 ^ 200) ^ 82 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g527809 : 527809 ∈ P := S2 527809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 527809 g527809 (by norm_num)
  · have h6 : m % (2 * 16734) = 16734 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 16734) h6  -- d = 16734: 5 | 2^16734+1, 33469+1
    rw [show (2:ℕ) ^ 16734 = (2 ^ 200) ^ 83 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33469 : 33469 ∈ P := S2 33469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 33469 g33469 (by norm_num)
  · have h6 : m % (2 * 16782) = 16782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 16782) h6  -- d = 16782: 5 | 2^16782+1, 26750509+1
    rw [show (2:ℕ) ^ 16782 = (2 ^ 200) ^ 83 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26750509 : 26750509 ∈ P := S2 26750509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26750509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 26750509 g26750509 (by norm_num)
  · have h6 : m % (2 * 17382) = 17382 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 17382) h6  -- d = 17382: 7 | 13+1, 451933+1
    rw [show (2:ℕ) ^ 17382 = (2 ^ 200) ^ 86 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g451933 : 451933 ∈ P := S2 451933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 451933 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 451933 g451933 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 17826) = 17826 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 17826) h6  -- d = 17826: 5 | 2^17826+1, 53479+1
    rw [show (2:ℕ) ^ 17826 = (2 ^ 200) ^ 89 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g106957 : 106957 ∈ P := S2 106957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106957 (by norm_num))
    have g53479 : 53479 ∈ P := S1 53479 (by norm_num) (by norm_num) (hnz (by norm_num)) 106957 g106957 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 53479 g53479 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 18066) = 18066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 18066) h6  -- d = 18066: 5 | 2^18066+1, 325189+1
    rw [show (2:ℕ) ^ 18066 = (2 ^ 200) ^ 90 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g325189 : 325189 ∈ P := S2 325189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 325189 g325189 (by norm_num)
  · have h6 : m % (2 * 18114) = 18114 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 18114) h6  -- d = 18114: 5 | 2^18114+1, 36229+1
    rw [show (2:ℕ) ^ 18114 = (2 ^ 200) ^ 90 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36229 : 36229 ∈ P := S2 36229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 36229 g36229 (by norm_num)
  · have h6 : m % (2 * 18498) = 18498 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 18498) h6  -- d = 18498: 13 | 2^18498+1, 36997+1
    rw [show (2:ℕ) ^ 18498 = (2 ^ 200) ^ 92 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36997 : 36997 ∈ P := S2 36997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36997 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 36997 g36997 (by norm_num)
  · have h6 : m % (2 * 19086) = 19086 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19086) h6  -- d = 19086: 13 | 2^19086+1, 233+1
    rw [show (2:ℕ) ^ 19086 = (2 ^ 200) ^ 95 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1336021 : 1336021 ∈ P := S2 1336021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1336021 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 1336021 g1336021 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 233 g233 (by norm_num)
  · have h6 : m % (2 * 19506) = 19506 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19506) h6  -- d = 19506: 5 | 2^19506+1, 741229+1
    rw [show (2:ℕ) ^ 19506 = (2 ^ 200) ^ 97 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g741229 : 741229 ∈ P := S2 741229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 741229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 741229 g741229 (by norm_num)
  · have h6 : m % (2 * 19518) = 19518 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19518) h6  -- d = 19518: 7 | 13+1, 47711+1
    rw [show (2:ℕ) ^ 19518 = (2 ^ 200) ^ 97 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g1145057 : 1145057 ∈ P := S2 1145057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1145057 (by norm_num))
    have g190843 : 190843 ∈ P := S1 190843 (by norm_num) (by norm_num) (hnz (by norm_num)) 1145057 g1145057 (by norm_num)
    have g47711 : 47711 ∈ P := S1 47711 (by norm_num) (by norm_num) (hnz (by norm_num)) 190843 g190843 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 47711 g47711 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 19626) = 19626 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19626) h6  -- d = 19626: 117757 | 2^19626+1, 235513+1
    rw [show (2:ℕ) ^ 19626 = (2 ^ 200) ^ 98 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g235513 : 235513 ∈ P := S2 235513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 235513 (by norm_num))
    exact S4 117757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117757 (by norm_num)) 235513 g235513 (by norm_num)
  · have h6 : m % (2 * 19806) = 19806 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19806) h6  -- d = 19806: 13 | 2^19806+1, 435733+1
    rw [show (2:ℕ) ^ 19806 = (2 ^ 200) ^ 99 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g435733 : 435733 ∈ P := S2 435733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 435733 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 435733 g435733 (by norm_num)
  · have h6 : m % (2 * 19938) = 19938 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 19938) h6  -- d = 19938: 7 | 13+1, 31051+1
    rw [show (2:ℕ) ^ 19938 = (2 ^ 200) ^ 99 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3788221 : 3788221 ∈ P := S2 3788221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3788221 (by norm_num))
    have g31051 : 31051 ∈ P := S1 31051 (by norm_num) (by norm_num) (hnz (by norm_num)) 3788221 g3788221 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 31051 g31051 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 20238) = 20238 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 20238) h6  -- d = 20238: 5^2 | 199+1
    rw [show (2:ℕ) ^ 20238 = (2 ^ 200) ^ 101 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 101 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80953 : 80953 ∈ P := S2 80953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80953 (by norm_num))
    have g2381 : 2381 ∈ P := S1 2381 (by norm_num) (by norm_num) (hnz (by norm_num)) 80953 g80953 (by norm_num)
    have g397 : 397 ∈ P := S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 2381 g2381 (by norm_num)
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have h6 : m % (2 * 20598) = 20598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 20598) h6  -- d = 20598: 5 | 2^20598+1, 8980729+1
    rw [show (2:ℕ) ^ 20598 = (2 ^ 200) ^ 102 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8980729 : 8980729 ∈ P := S2 8980729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8980729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8980729 g8980729 (by norm_num)
  · have h6 : m % (2 * 21066) = 21066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 21066) h6  -- d = 21066: 5^2 | 63199+1
    rw [show (2:ℕ) ^ 21066 = (2 ^ 200) ^ 105 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 105 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g126397 : 126397 ∈ P := S2 126397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126397 (by norm_num))
    have g63199 : 63199 ∈ P := S1 63199 (by norm_num) (by norm_num) (hnz (by norm_num)) 126397 g126397 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 63199 g63199 (by norm_num)
  · have h6 : m % (2 * 21198) = 21198 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 21198) h6  -- d = 21198: 5 | 2^21198+1, 29+1
    rw [show (2:ℕ) ^ 21198 = (2 ^ 200) ^ 105 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 105 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g42397 : 42397 ∈ P := S2 42397 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42397 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 42397 g42397 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 21342) = 21342 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 21342) h6  -- d = 21342: 5 | 2^21342+1, 19+1
    rw [show (2:ℕ) ^ 21342 = (2 ^ 200) ^ 106 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1451257 : 1451257 ∈ P := S2 1451257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1451257 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1451257 g1451257 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 21426) = 21426 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 21426) h6  -- d = 21426: 7 | 13+1, 42853+1
    rw [show (2:ℕ) ^ 21426 = (2 ^ 200) ^ 107 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 107 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g42853 : 42853 ∈ P := S2 42853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42853 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 42853 g42853 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 22026) = 22026 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 22026) h6  -- d = 22026: 3^8 | (2^22026+1) prod (p+1), p in {5, 137, 5507, 23, 17}
    rw [show (2:ℕ) ^ 22026 = (2 ^ 200) ^ 110 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g44053 : 44053 ∈ P := S2 44053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44053 (by norm_num))
    have g22027 : 22027 ∈ P := S1 22027 (by norm_num) (by norm_num) (hnz (by norm_num)) 44053 g44053 (by norm_num)
    have g5507 : 5507 ∈ P := S1 5507 (by norm_num) (by norm_num) (hnz (by norm_num)) 22027 g22027 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5507 g5507 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b3 := bud_cons b2 g5507 (by simp) (by norm_num : 3 ^ 4 ∣ 5507 + 1)
    have b4 := bud_cons b3 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b5 := bud_cons b4 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have h6 : m % (2 * 22362) = 22362 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 22362) h6  -- d = 22362: 5^2 | 89449+1
    rw [show (2:ℕ) ^ 22362 = (2 ^ 200) ^ 111 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89449 : 89449 ∈ P := S2 89449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89449 g89449 (by norm_num)
  · have h6 : m % (2 * 22398) = 22398 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 22398) h6  -- d = 22398: 13 | 2^22398+1, 44797+1
    rw [show (2:ℕ) ^ 22398 = (2 ^ 200) ^ 111 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g44797 : 44797 ∈ P := S2 44797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44797 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 44797 g44797 (by norm_num)
  · have h6 : m % (2 * 22782) = 22782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 22782) h6  -- d = 22782: 13 | 2^22782+1, 683461+1
    rw [show (2:ℕ) ^ 22782 = (2 ^ 200) ^ 113 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1366921 : 1366921 ∈ P := S2 1366921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1366921 (by norm_num))
    have g683461 : 683461 ∈ P := S1 683461 (by norm_num) (by norm_num) (hnz (by norm_num)) 1366921 g1366921 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 683461 g683461 (by norm_num)
  · have h6 : m % (2 * 22938) = 22938 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 22938) h6  -- d = 22938: 13 | 2^22938+1, 91753+1
    rw [show (2:ℕ) ^ 22938 = (2 ^ 200) ^ 114 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g91753 : 91753 ∈ P := S2 91753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91753 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 91753 g91753 (by norm_num)
  · have h6 : m % (2 * 23502) = 23502 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 23502) h6  -- d = 23502: 5 | 2^23502+1, 94009+1
    rw [show (2:ℕ) ^ 23502 = (2 ^ 200) ^ 117 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94009 : 94009 ∈ P := S2 94009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 94009 g94009 (by norm_num)
  · have h6 : m % (2 * 23514) = 23514 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 23514) h6  -- d = 23514: 5 | 2^23514+1, 359+1
    rw [show (2:ℕ) ^ 23514 = (2 ^ 200) ^ 117 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g94057 : 94057 ∈ P := S2 94057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94057 (by norm_num))
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 94057 g94057 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 359 g359 (by norm_num)
  · have h6 : m % (2 * 23574) = 23574 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 23574) h6  -- d = 23574: 5^2 | 47149+1
    rw [show (2:ℕ) ^ 23574 = (2 ^ 200) ^ 117 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g47149 : 47149 ∈ P := S2 47149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 47149 g47149 (by norm_num)
  · have h6 : m % (2 * 23934) = 23934 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 23934) h6  -- d = 23934: 5 | 2^23934+1, 47869+1
    rw [show (2:ℕ) ^ 23934 = (2 ^ 200) ^ 119 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g47869 : 47869 ∈ P := S2 47869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 47869 g47869 (by norm_num)
  · have h6 : m % (2 * 24114) = 24114 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 24114) h6  -- d = 24114: 11 | 2837+1, 43+1
    rw [show (2:ℕ) ^ 24114 = (2 ^ 200) ^ 120 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g96457 : 96457 ∈ P := S2 96457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96457 (by norm_num))
    have g2837 : 2837 ∈ P := S1 2837 (by norm_num) (by norm_num) (hnz (by norm_num)) 96457 g96457 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2837 g2837 43 g43 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 24558) = 24558 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 24558) h6  -- d = 24558: 5 | 2^24558+1, 392929+1
    rw [show (2:ℕ) ^ 24558 = (2 ^ 200) ^ 122 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g392929 : 392929 ∈ P := S2 392929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 392929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 392929 g392929 (by norm_num)
  · have h6 : m % (2 * 24594) = 24594 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 24594) h6  -- d = 24594: 7 | 13+1, 98377+1
    rw [show (2:ℕ) ^ 24594 = (2 ^ 200) ^ 122 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 122 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g98377 : 98377 ∈ P := S2 98377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98377 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 98377 g98377 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 24942) = 24942 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 24942) h6  -- d = 24942: 13 | 2^24942+1, 311+1
    rw [show (2:ℕ) ^ 24942 = (2 ^ 200) ^ 124 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 124 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g249421 : 249421 ∈ P := S2 249421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 249421 (by norm_num))
    have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 249421 g249421 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 311 g311 (by norm_num)
  · have h6 : m % (2 * 25062) = 25062 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 25062) h6  -- d = 25062: 7 | 13+1, 150373+1
    rw [show (2:ℕ) ^ 25062 = (2 ^ 200) ^ 125 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 125 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g150373 : 150373 ∈ P := S2 150373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150373 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 150373 g150373 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 25266) = 25266 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 25266) h6  -- d = 25266: 5 | 2^25266+1, 202129+1
    rw [show (2:ℕ) ^ 25266 = (2 ^ 200) ^ 126 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 126 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g202129 : 202129 ∈ P := S2 202129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 202129 g202129 (by norm_num)
  · have h6 : m % (2 * 25446) = 25446 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 25446) h6  -- d = 25446: 5 | 2^25446+1, 203569+1
    rw [show (2:ℕ) ^ 25446 = (2 ^ 200) ^ 127 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g407137 : 407137 ∈ P := S2 407137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 407137 (by norm_num))
    have g203569 : 203569 ∈ P := S1 203569 (by norm_num) (by norm_num) (hnz (by norm_num)) 407137 g407137 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 203569 g203569 (by norm_num)
  · have h6 : m % (2 * 25458) = 25458 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 25458) h6  -- d = 25458: 5 | 2^25458+1, 34266469+1
    rw [show (2:ℕ) ^ 25458 = (2 ^ 200) ^ 127 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 127 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34266469 : 34266469 ∈ P := S2 34266469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34266469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 34266469 g34266469 (by norm_num)
  · have h6 : m % (2 * 25698) = 25698 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 25698) h6  -- d = 25698: 7 | 13+1, 853+1
    rw [show (2:ℕ) ^ 25698 = (2 ^ 200) ^ 128 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 128 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5276657 : 5276657 ∈ P := S2 5276657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5276657 (by norm_num))
    have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 5276657 g5276657 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 853 g853 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 26034) = 26034 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 26034) h6  -- d = 26034: 5 | 2^26034+1, 52069+1
    rw [show (2:ℕ) ^ 26034 = (2 ^ 200) ^ 130 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 130 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g52069 : 52069 ∈ P := S2 52069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52069 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 52069 g52069 (by norm_num)
  · have h6 : m % (2 * 26238) = 26238 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 26238) h6  -- d = 26238: 13 | 2^26238+1, 839617+1
    rw [show (2:ℕ) ^ 26238 = (2 ^ 200) ^ 131 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 131 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g839617 : 839617 ∈ P := S2 839617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 839617 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 839617 g839617 (by norm_num)
  · have h6 : m % (2 * 26526) = 26526 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 26526) h6  -- d = 26526: 5 | 2^26526+1, 212209+1
    rw [show (2:ℕ) ^ 26526 = (2 ^ 200) ^ 132 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 132 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g212209 : 212209 ∈ P := S2 212209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 212209 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 212209 g212209 (by norm_num)
  · have h6 : m % (2 * 26706) = 26706 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 26706) h6  -- d = 26706: 7 | 13+1, 4059313+1
    rw [show (2:ℕ) ^ 26706 = (2 ^ 200) ^ 133 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 133 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4059313 : 4059313 ∈ P := S2 4059313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4059313 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4059313 g4059313 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 26778) = 26778 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 26778) h6  -- d = 26778: 13 | 2^26778+1, 374893+1
    rw [show (2:ℕ) ^ 26778 = (2 ^ 200) ^ 133 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 133 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g374893 : 374893 ∈ P := S2 374893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 374893 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 374893 g374893 (by norm_num)
  · have h6 : m % (2 * 27102) = 27102 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27102) h6  -- d = 27102: 5 | 2^27102+1, 79+1
    rw [show (2:ℕ) ^ 27102 = (2 ^ 200) ^ 135 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 135 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g433633 : 433633 ∈ P := S2 433633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 433633 (by norm_num))
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 433633 g433633 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have h6 : m % (2 * 27282) = 27282 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27282) h6  -- d = 27282: 5^2 | 381949+1
    rw [show (2:ℕ) ^ 27282 = (2 ^ 200) ^ 136 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 136 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1527793 : 1527793 ∈ P := S2 1527793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1527793 (by norm_num))
    have g763897 : 763897 ∈ P := S1 763897 (by norm_num) (by norm_num) (hnz (by norm_num)) 1527793 g1527793 (by norm_num)
    have g381949 : 381949 ∈ P := S1 381949 (by norm_num) (by norm_num) (hnz (by norm_num)) 763897 g763897 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 381949 g381949 (by norm_num)
  · have h6 : m % (2 * 27618) = 27618 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27618) h6  -- d = 27618: 7 | 13+1, 883777+1
    rw [show (2:ℕ) ^ 27618 = (2 ^ 200) ^ 138 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g883777 : 883777 ∈ P := S2 883777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 883777 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 883777 g883777 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 27726) = 27726 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27726) h6  -- d = 27726: 7 | 13+1, 831781+1
    rw [show (2:ℕ) ^ 27726 = (2 ^ 200) ^ 138 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 138 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g831781 : 831781 ∈ P := S2 831781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 831781 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 831781 g831781 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 27906) = 27906 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27906) h6  -- d = 27906: 11 | 55813+1, 43+1
    rw [show (2:ℕ) ^ 27906 = (2 ^ 200) ^ 139 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g55813 : 55813 ∈ P := S2 55813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55813 (by norm_num))
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 55813 g55813 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 55813 g55813 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 27978) = 27978 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 27978) h6  -- d = 27978: 5 | 2^27978+1, 19+1
    rw [show (2:ℕ) ^ 27978 = (2 ^ 200) ^ 139 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 139 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g391693 : 391693 ∈ P := S2 391693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 391693 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 391693 g391693 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 28734) = 28734 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 28734) h6  -- d = 28734: 13 | 2^28734+1, 103+1
    rw [show (2:ℕ) ^ 28734 = (2 ^ 200) ^ 143 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 143 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g19157 : 19157 ∈ P := S2 19157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19157 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 19157 g19157 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have h6 : m % (2 * 28758) = 28758 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 28758) h6  -- d = 28758: 7^2 | 23121433+1
    rw [show (2:ℕ) ^ 28758 = (2 ^ 200) ^ 143 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 143 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23121433 : 23121433 ∈ P := S2 23121433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23121433 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 23121433 g23121433 (by norm_num)
  · have h6 : m % (2 * 28878) = 28878 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 28878) h6  -- d = 28878: 7 | 13+1, 115513+1
    rw [show (2:ℕ) ^ 28878 = (2 ^ 200) ^ 144 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 144 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g115513 : 115513 ∈ P := S2 115513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115513 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 115513 g115513 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 29226) = 29226 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 29226) h6  -- d = 29226: 5 | 2^29226+1, 19+1
    rw [show (2:ℕ) ^ 29226 = (2 ^ 200) ^ 146 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 146 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g58453 : 58453 ∈ P := S2 58453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58453 (by norm_num))
    have g2657 : 2657 ∈ P := S1 2657 (by norm_num) (by norm_num) (hnz (by norm_num)) 58453 g58453 (by norm_num)
    have g443 : 443 ∈ P := S1 443 (by norm_num) (by norm_num) (hnz (by norm_num)) 2657 g2657 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 443 g443 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 29418) = 29418 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 29418) h6  -- d = 29418: 5 | 2^29418+1, 176509+1
    rw [show (2:ℕ) ^ 29418 = (2 ^ 200) ^ 147 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 147 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g176509 : 176509 ∈ P := S2 176509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 176509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 176509 g176509 (by norm_num)
  · have h6 : m % (2 * 29742) = 29742 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 29742) h6  -- d = 29742: 5 | 2^29742+1, 6364789+1
    rw [show (2:ℕ) ^ 29742 = (2 ^ 200) ^ 148 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 148 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6364789 : 6364789 ∈ P := S2 6364789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6364789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 6364789 g6364789 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 29802) = 29802 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 29802) h6  -- d = 29802: 5 | 2^29802+1, 359+1
    rw [show (2:ℕ) ^ 29802 = (2 ^ 200) ^ 149 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 149 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1132477 : 1132477 ∈ P := S2 1132477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1132477 (by norm_num))
    have g2153 : 2153 ∈ P := S1 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) 1132477 g1132477 (by norm_num)
    have g359 : 359 ∈ P := S1 359 (by norm_num) (by norm_num) (hnz (by norm_num)) 2153 g2153 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 359 g359 (by norm_num)
  · have h6 : m % (2 * 30138) = 30138 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 30138) h6  -- d = 30138: 5 | 2^30138+1, 331519+1
    rw [show (2:ℕ) ^ 30138 = (2 ^ 200) ^ 150 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 150 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g663037 : 663037 ∈ P := S2 663037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 663037 (by norm_num))
    have g331519 : 331519 ∈ P := S1 331519 (by norm_num) (by norm_num) (hnz (by norm_num)) 663037 g663037 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 331519 g331519 (by norm_num)
  · have h6 : m % (2 * 30462) = 30462 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 30462) h6  -- d = 30462: 5 | 2^30462+1, 25405309+1
    rw [show (2:ℕ) ^ 30462 = (2 ^ 200) ^ 152 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g25405309 : 25405309 ∈ P := S2 25405309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25405309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 25405309 g25405309 (by norm_num)
  · have h6 : m % (2 * 30594) = 30594 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 30594) h6  -- d = 30594: 7 | 13+1, 2447521+1
    rw [show (2:ℕ) ^ 30594 = (2 ^ 200) ^ 152 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 152 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4895041 : 4895041 ∈ P := S2 4895041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4895041 (by norm_num))
    have g2447521 : 2447521 ∈ P := S1 2447521 (by norm_num) (by norm_num) (hnz (by norm_num)) 4895041 g4895041 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2447521 g2447521 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 30606) = 30606 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 30606) h6  -- d = 30606: 7 | 13+1, 183637+1
    rw [show (2:ℕ) ^ 30606 = (2 ^ 200) ^ 153 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 153 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g183637 : 183637 ∈ P := S2 183637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183637 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 183637 g183637 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 31362) = 31362 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 31362) h6  -- d = 31362: 5 | 2^31362+1, 19+1
    rw [show (2:ℕ) ^ 31362 = (2 ^ 200) ^ 156 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 156 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6272401 : 6272401 ∈ P := S2 6272401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6272401 (by norm_num))
    have g3136201 : 3136201 ∈ P := S1 3136201 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272401 g6272401 (by norm_num)
    have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 3136201 g3136201 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 31566) = 31566 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 31566) h6  -- d = 31566: 13 | 2^31566+1, 10867+1
    rw [show (2:ℕ) ^ 31566 = (2 ^ 200) ^ 157 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 157 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1325773 : 1325773 ∈ P := S2 1325773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1325773 (by norm_num))
    have g10867 : 10867 ∈ P := S1 10867 (by norm_num) (by norm_num) (hnz (by norm_num)) 1325773 g1325773 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 10867 g10867 (by norm_num)
  · have h6 : m % (2 * 31674) = 31674 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 31674) h6  -- d = 31674: 5 | 2^31674+1, 1013569+1
    rw [show (2:ℕ) ^ 31674 = (2 ^ 200) ^ 158 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 158 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1013569 : 1013569 ∈ P := S2 1013569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1013569 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1013569 g1013569 (by norm_num)
  · have h6 : m % (2 * 31818) = 31818 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 31818) h6  -- d = 31818: 5 | 2^31818+1, 827269+1
    rw [show (2:ℕ) ^ 31818 = (2 ^ 200) ^ 159 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 159 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g827269 : 827269 ∈ P := S2 827269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 827269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 827269 g827269 (by norm_num)
  · have h6 : m % (2 * 31998) = 31998 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 31998) h6  -- d = 31998: 13 | 2^31998+1, 319981+1
    rw [show (2:ℕ) ^ 31998 = (2 ^ 200) ^ 159 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 159 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g319981 : 319981 ∈ P := S2 319981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 319981 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 319981 g319981 (by norm_num)
  · have h6 : m % (2 * 32286) = 32286 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32286) h6  -- d = 32286: 5^2 | 7949+1
    rw [show (2:ℕ) ^ 32286 = (2 ^ 200) ^ 161 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9427513 : 9427513 ∈ P := S2 9427513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9427513 (by norm_num))
    have g7949 : 7949 ∈ P := S1 7949 (by norm_num) (by norm_num) (hnz (by norm_num)) 9427513 g9427513 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7949 g7949 (by norm_num)
  · have h6 : m % (2 * 32358) = 32358 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32358) h6  -- d = 32358: 5 | 2^32358+1, 2459209+1
    rw [show (2:ℕ) ^ 32358 = (2 ^ 200) ^ 161 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 161 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2459209 : 2459209 ∈ P := S2 2459209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2459209 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2459209 g2459209 (by norm_num)
  · have h6 : m % (2 * 32478) = 32478 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32478) h6  -- d = 32478: 5 | 2^32478+1, 194869+1
    rw [show (2:ℕ) ^ 32478 = (2 ^ 200) ^ 162 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g194869 : 194869 ∈ P := S2 194869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 194869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 194869 g194869 (by norm_num)
  · have h6 : m % (2 * 32514) = 32514 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32514) h6  -- d = 32514: 5 | 2^32514+1, 65029+1
    rw [show (2:ℕ) ^ 32514 = (2 ^ 200) ^ 162 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 162 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g65029 : 65029 ∈ P := S2 65029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 65029 g65029 (by norm_num)
  · have h6 : m % (2 * 32622) = 32622 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32622) h6  -- d = 32622: 5 | 2^32622+1, 130489+1
    rw [show (2:ℕ) ^ 32622 = (2 ^ 200) ^ 163 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 163 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g130489 : 130489 ∈ P := S2 130489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 130489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 130489 g130489 (by norm_num)
  · have h6 : m % (2 * 32874) = 32874 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 32874) h6  -- d = 32874: 5 | 2^32874+1, 394489+1
    rw [show (2:ℕ) ^ 32874 = (2 ^ 200) ^ 164 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 164 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g394489 : 394489 ∈ P := S2 394489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 394489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 394489 g394489 (by norm_num)
  · have h6 : m % (2 * 33738) = 33738 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 33738) h6  -- d = 33738: 7 | 13+1, 6410221+1
    rw [show (2:ℕ) ^ 33738 = (2 ^ 200) ^ 168 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 168 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g6410221 : 6410221 ∈ P := S2 6410221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6410221 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6410221 g6410221 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 33882) = 33882 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 33882) h6  -- d = 33882: 7 | 13+1, 9690253+1
    rw [show (2:ℕ) ^ 33882 = (2 ^ 200) ^ 169 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 169 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g9690253 : 9690253 ∈ P := S2 9690253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9690253 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 9690253 g9690253 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 34134) = 34134 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 34134) h6  -- d = 34134: 7^2 | 5461441+1
    rw [show (2:ℕ) ^ 34134 = (2 ^ 200) ^ 170 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 170 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5461441 : 5461441 ∈ P := S2 5461441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5461441 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5461441 g5461441 (by norm_num)
  · have h6 : m % (2 * 34806) = 34806 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 34806) h6  -- d = 34806: 7 | 13+1, 3132541+1
    rw [show (2:ℕ) ^ 34806 = (2 ^ 200) ^ 174 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3132541 : 3132541 ∈ P := S2 3132541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3132541 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3132541 g3132541 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 34878) = 34878 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 34878) h6  -- d = 34878: 7 | 13+1, 5231701+1
    rw [show (2:ℕ) ^ 34878 = (2 ^ 200) ^ 174 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 174 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5231701 : 5231701 ∈ P := S2 5231701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5231701 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 5231701 g5231701 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 35202) = 35202 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 35202) h6  -- d = 35202: 5 | 2^35202+1, 1196869+1
    rw [show (2:ℕ) ^ 35202 = (2 ^ 200) ^ 176 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 176 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1196869 : 1196869 ∈ P := S2 1196869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1196869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1196869 g1196869 (by norm_num)
  · have h6 : m % (2 * 35418) = 35418 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 35418) h6  -- d = 35418: 5 | 2^35418+1, 79+1
    rw [show (2:ℕ) ^ 35418 = (2 ^ 200) ^ 177 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 177 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g354181 : 354181 ∈ P := S2 354181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 354181 (by norm_num))
    have g177091 : 177091 ∈ P := S1 177091 (by norm_num) (by norm_num) (hnz (by norm_num)) 354181 g354181 (by norm_num)
    have g44273 : 44273 ∈ P := S1 44273 (by norm_num) (by norm_num) (hnz (by norm_num)) 177091 g177091 (by norm_num)
    have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 44273 g44273 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have h6 : m % (2 * 35886) = 35886 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 35886) h6  -- d = 35886: 5^2 | 199+1
    rw [show (2:ℕ) ^ 35886 = (2 ^ 200) ^ 179 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g215317 : 215317 ∈ P := S2 215317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 215317 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 215317 g215317 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have h6 : m % (2 * 35922) = 35922 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 35922) h6  -- d = 35922: 5 | 2^35922+1, 862129+1
    rw [show (2:ℕ) ^ 35922 = (2 ^ 200) ^ 179 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 179 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g862129 : 862129 ∈ P := S2 862129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 862129 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 862129 g862129 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 36066) = 36066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 36066) h6  -- d = 36066: 11^2 | 1081981+1
    rw [show (2:ℕ) ^ 36066 = (2 ^ 200) ^ 180 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 180 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1081981 : 1081981 ∈ P := S2 1081981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1081981 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1081981 g1081981 (by norm_num)
  · have h6 : m % (2 * 36222) = 36222 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 36222) h6  -- d = 36222: 5 | 2^36222+1, 144889+1
    rw [show (2:ℕ) ^ 36222 = (2 ^ 200) ^ 181 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 181 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g144889 : 144889 ∈ P := S2 144889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 144889 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 144889 g144889 (by norm_num)
  · have h6 : m % (2 * 37302) = 37302 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 37302) h6  -- d = 37302: 7 | 13+1, 5819113+1
    rw [show (2:ℕ) ^ 37302 = (2 ^ 200) ^ 186 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5819113 : 5819113 ∈ P := S2 5819113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5819113 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 5819113 g5819113 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 37326) = 37326 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 37326) h6  -- d = 37326: 5 | 2^37326+1, 229+1
    rw [show (2:ℕ) ^ 37326 = (2 ^ 200) ^ 186 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 186 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74653 : 74653 ∈ P := S2 74653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74653 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 74653 g74653 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 229 g229 (by norm_num)
  · have h6 : m % (2 * 37578) = 37578 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 37578) h6  -- d = 37578: 7 | 13+1, 7590757+1
    rw [show (2:ℕ) ^ 37578 = (2 ^ 200) ^ 187 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 187 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7590757 : 7590757 ∈ P := S2 7590757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7590757 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7590757 g7590757 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 37806) = 37806 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 37806) h6  -- d = 37806: 5 | 2^37806+1, 680509+1
    rw [show (2:ℕ) ^ 37806 = (2 ^ 200) ^ 189 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g680509 : 680509 ∈ P := S2 680509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 680509 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 680509 g680509 (by norm_num)
  · have h6 : m % (2 * 37938) = 37938 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 37938) h6  -- d = 37938: 5 | 2^37938+1, 139+1
    rw [show (2:ℕ) ^ 37938 = (2 ^ 200) ^ 189 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 189 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2352157 : 2352157 ∈ P := S2 2352157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2352157 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 2352157 g2352157 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139 g139 (by norm_num)
  · have h6 : m % (2 * 39318) = 39318 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 39318) h6  -- d = 39318: 5 | 2^39318+1, 29+1
    rw [show (2:ℕ) ^ 39318 = (2 ^ 200) ^ 196 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 196 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g393181 : 393181 ∈ P := S2 393181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 393181 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 393181 g393181 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 39414) = 39414 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 39414) h6  -- d = 39414: 5 | 2^39414+1, 59+1
    rw [show (2:ℕ) ^ 39414 = (2 ^ 200) ^ 197 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2286013 : 2286013 ∈ P := S2 2286013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2286013 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 2286013 g2286013 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have h6 : m % (2 * 39486) = 39486 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 39486) h6  -- d = 39486: 37 | 1658413+1, 73+1
    rw [show (2:ℕ) ^ 39486 = (2 ^ 200) ^ 197 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 197 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1658413 : 1658413 ∈ P := S2 1658413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1658413 (by norm_num))
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 1658413 g1658413 (by norm_num)
    exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1658413 g1658413 73 g73 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 39714) = 39714 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 39714) h6  -- d = 39714: 5 | 2^39714+1, 873709+1
    rw [show (2:ℕ) ^ 39714 = (2 ^ 200) ^ 198 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 198 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g873709 : 873709 ∈ P := S2 873709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 873709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 873709 g873709 (by norm_num)
  · have h6 : m % (2 * 39954) = 39954 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 39954) h6  -- d = 39954: 5 | 2^39954+1, 16860589+1
    rw [show (2:ℕ) ^ 39954 = (2 ^ 200) ^ 199 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 199 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16860589 : 16860589 ∈ P := S2 16860589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16860589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 16860589 g16860589 (by norm_num)
  · have h6 : m % (2 * 40134) = 40134 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 40134) h6  -- d = 40134: 13 | 2^40134+1, 321073+1
    rw [show (2:ℕ) ^ 40134 = (2 ^ 200) ^ 200 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 200 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g321073 : 321073 ∈ P := S2 321073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321073 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 321073 g321073 (by norm_num)
  · have h6 : m % (2 * 40314) = 40314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 40314) h6  -- d = 40314: 5 | 2^40314+1, 80629+1
    rw [show (2:ℕ) ^ 40314 = (2 ^ 200) ^ 201 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 201 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80629 : 80629 ∈ P := S2 80629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 80629 g80629 (by norm_num)
  · have h6 : m % (2 * 40674) = 40674 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 40674) h6  -- d = 40674: 5^2 | 81349+1
    rw [show (2:ℕ) ^ 40674 = (2 ^ 200) ^ 203 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g81349 : 81349 ∈ P := S2 81349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 81349 g81349 (by norm_num)
  · have h6 : m % (2 * 40686) = 40686 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 40686) h6  -- d = 40686: 5 | 2^40686+1, 29+1
    rw [show (2:ℕ) ^ 40686 = (2 ^ 200) ^ 203 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g81373 : 81373 ∈ P := S2 81373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 81373 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 81373 g81373 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 40746) = 40746 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 40746) h6  -- d = 40746: 7 | 13+1, 2933713+1
    rw [show (2:ℕ) ^ 40746 = (2 ^ 200) ^ 203 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 203 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2933713 : 2933713 ∈ P := S2 2933713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2933713 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2933713 g2933713 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 41682) = 41682 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41682) h6  -- d = 41682: 3^8 | (2^41682+1) prod (p+1), p in {5, 3473501, 137, 17, 17027, 23}
    rw [show (2:ℕ) ^ 41682 = (2 ^ 200) ^ 208 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g3473501 : 3473501 ∈ P := S2 3473501 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3473501 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g578917 : 578917 ∈ P := S1 578917 (by norm_num) (by norm_num) (hnz (by norm_num)) 3473501 g3473501 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 578917 g578917 (by norm_num)
    have g17027 : 17027 ∈ P := S1 17027 (by norm_num) (by norm_num) (hnz (by norm_num)) 578917 g578917 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g3473501 (by simp) (by norm_num : 3 ^ 1 ∣ 3473501 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b5 := bud_cons b4 g17027 (by simp) (by norm_num : 3 ^ 2 ∣ 17027 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have h6 : m % (2 * 41694) = 41694 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41694) h6  -- d = 41694: 5 | 2^41694+1, 83389+1
    rw [show (2:ℕ) ^ 41694 = (2 ^ 200) ^ 208 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g83389 : 83389 ∈ P := S2 83389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83389 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 83389 g83389 (by norm_num)
  · have h6 : m % (2 * 41754) = 41754 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41754) h6  -- d = 41754: 37^2 | 167017+1
    rw [show (2:ℕ) ^ 41754 = (2 ^ 200) ^ 208 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 208 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167017 : 167017 ∈ P := S2 167017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167017 (by norm_num))
    exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 167017 g167017 (by norm_num)
  · have h6 : m % (2 * 41802) = 41802 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41802) h6  -- d = 41802: 5 | 2^41802+1, 29+1
    rw [show (2:ℕ) ^ 41802 = (2 ^ 200) ^ 209 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3344161 : 3344161 ∈ P := S2 3344161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3344161 (by norm_num))
    have g1672081 : 1672081 ∈ P := S1 1672081 (by norm_num) (by norm_num) (hnz (by norm_num)) 3344161 g3344161 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1672081 g1672081 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 41826) = 41826 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41826) h6  -- d = 41826: 5 | 2^41826+1, 19+1
    rw [show (2:ℕ) ^ 41826 = (2 ^ 200) ^ 209 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g83653 : 83653 ∈ P := S2 83653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83653 (by norm_num))
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 83653 g83653 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 41862) = 41862 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41862) h6  -- d = 41862: 7 | 13+1, 55817+1
    rw [show (2:ℕ) ^ 41862 = (2 ^ 200) ^ 209 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g55817 : 55817 ∈ P := S2 55817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55817 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 55817 g55817 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 41898) = 41898 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41898) h6  -- d = 41898: 5^2 | 391049+1
    rw [show (2:ℕ) ^ 41898 = (2 ^ 200) ^ 209 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g391049 : 391049 ∈ P := S2 391049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 391049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 391049 g391049 (by norm_num)
  · have h6 : m % (2 * 41946) = 41946 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41946) h6  -- d = 41946: 7 | 13+1, 33137341+1
    rw [show (2:ℕ) ^ 41946 = (2 ^ 200) ^ 209 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g33137341 : 33137341 ∈ P := S2 33137341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33137341 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 33137341 g33137341 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 41982) = 41982 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 41982) h6  -- d = 41982: 547 | 3^7+1, 335857+1
    rw [show (2:ℕ) ^ 41982 = (2 ^ 200) ^ 209 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 209 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g335857 : 335857 ∈ P := S2 335857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 335857 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 335857 g335857 (by norm_num)
  · have h6 : m % (2 * 42006) = 42006 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42006) h6  -- d = 42006: 5 | 2^42006+1, 56009+1
    rw [show (2:ℕ) ^ 42006 = (2 ^ 200) ^ 210 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56009 : 56009 ∈ P := S2 56009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56009 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 56009 g56009 (by norm_num)
  · have h6 : m % (2 * 42114) = 42114 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42114) h6  -- d = 42114: 5 | 2^42114+1, 84229+1
    rw [show (2:ℕ) ^ 42114 = (2 ^ 200) ^ 210 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g84229 : 84229 ∈ P := S2 84229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 84229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 84229 g84229 (by norm_num)
  · have h6 : m % (2 * 42162) = 42162 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42162) h6  -- d = 42162: 5 | 2^42162+1, 28109+1
    rw [show (2:ℕ) ^ 42162 = (2 ^ 200) ^ 210 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 210 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28109 : 28109 ∈ P := S2 28109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28109 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28109 g28109 (by norm_num)
  · have h6 : m % (2 * 42234) = 42234 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42234) h6  -- d = 42234: 7 | 13+1, 168937+1
    rw [show (2:ℕ) ^ 42234 = (2 ^ 200) ^ 211 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g168937 : 168937 ∈ P := S2 168937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 168937 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 168937 g168937 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 42258) = 42258 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42258) h6  -- d = 42258: 5 | 2^42258+1, 394409+1
    rw [show (2:ℕ) ^ 42258 = (2 ^ 200) ^ 211 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g394409 : 394409 ∈ P := S2 394409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 394409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 394409 g394409 (by norm_num)
  · have h6 : m % (2 * 42342) = 42342 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42342) h6  -- d = 42342: 5 | 2^42342+1, 28229+1
    rw [show (2:ℕ) ^ 42342 = (2 ^ 200) ^ 211 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 211 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28229 : 28229 ∈ P := S2 28229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28229 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 28229 g28229 (by norm_num)
  · have h6 : m % (2 * 42414) = 42414 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42414) h6  -- d = 42414: 3^8 | (2^42414+1) prod (p+1), p in {5, 28277, 1571, 137, 131, 23, 11}
    rw [show (2:ℕ) ^ 42414 = (2 ^ 200) ^ 212 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g28277 : 28277 ∈ P := S2 28277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28277 (by norm_num))
    have g1571 : 1571 ∈ P := S1 1571 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277 g28277 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1571 g1571 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g28277 (by simp) (by norm_num : 3 ^ 2 ∣ 28277 + 1)
    have b3 := bud_cons b2 g1571 (by simp) (by norm_num : 3 ^ 1 ∣ 1571 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g131 (by simp) (by norm_num : 3 ^ 1 ∣ 131 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have h6 : m % (2 * 42474) = 42474 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42474) h6  -- d = 42474: 5 | 2^42474+1, 509689+1
    rw [show (2:ℕ) ^ 42474 = (2 ^ 200) ^ 212 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 212 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g509689 : 509689 ∈ P := S2 509689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 509689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 509689 g509689 (by norm_num)
  · have h6 : m % (2 * 42618) = 42618 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42618) h6  -- d = 42618: 85237 | 2^42618+1, 170473+1
    rw [show (2:ℕ) ^ 42618 = (2 ^ 200) ^ 213 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g170473 : 170473 ∈ P := S2 170473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 170473 (by norm_num))
    exact S4 85237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 85237 (by norm_num)) 170473 g170473 (by norm_num)
  · have h6 : m % (2 * 42654) = 42654 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42654) h6  -- d = 42654: 5 | 2^42654+1, 9479+1
    rw [show (2:ℕ) ^ 42654 = (2 ^ 200) ^ 213 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g56873 : 56873 ∈ P := S2 56873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56873 (by norm_num))
    have g9479 : 9479 ∈ P := S1 9479 (by norm_num) (by norm_num) (hnz (by norm_num)) 56873 g56873 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9479 g9479 (by norm_num)
  · have h6 : m % (2 * 42726) = 42726 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42726) h6  -- d = 42726: 7^2 | 42727+1
    rw [show (2:ℕ) ^ 42726 = (2 ^ 200) ^ 213 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g85453 : 85453 ∈ P := S2 85453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 85453 (by norm_num))
    have g42727 : 42727 ∈ P := S1 42727 (by norm_num) (by norm_num) (hnz (by norm_num)) 85453 g85453 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 42727 g42727 (by norm_num)
  · have h6 : m % (2 * 42762) = 42762 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42762) h6  -- d = 42762: 5^2 | 171049+1
    rw [show (2:ℕ) ^ 42762 = (2 ^ 200) ^ 213 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g171049 : 171049 ∈ P := S2 171049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 171049 g171049 (by norm_num)
  · have h6 : m % (2 * 42774) = 42774 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42774) h6  -- d = 42774: 7^2 | 28517+1
    rw [show (2:ℕ) ^ 42774 = (2 ^ 200) ^ 213 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 213 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28517 : 28517 ∈ P := S2 28517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28517 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28517 g28517 (by norm_num)
  · have h6 : m % (2 * 42906) = 42906 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42906) h6  -- d = 42906: 5 | 2^42906+1, 179+1
    rw [show (2:ℕ) ^ 42906 = (2 ^ 200) ^ 214 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5148721 : 5148721 ∈ P := S2 5148721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5148721 (by norm_num))
    have g151433 : 151433 ∈ P := S1 151433 (by norm_num) (by norm_num) (hnz (by norm_num)) 5148721 g5148721 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 151433 g151433 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 179 g179 (by norm_num)
  · have h6 : m % (2 * 42954) = 42954 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 42954) h6  -- d = 42954: 5 | 2^42954+1, 85909+1
    rw [show (2:ℕ) ^ 42954 = (2 ^ 200) ^ 214 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 214 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g85909 : 85909 ∈ P := S2 85909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 85909 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 85909 g85909 (by norm_num)
  · have h6 : m % (2 * 43062) = 43062 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43062) h6  -- d = 43062: 5 | 2^43062+1, 1033489+1
    rw [show (2:ℕ) ^ 43062 = (2 ^ 200) ^ 215 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1033489 : 1033489 ∈ P := S2 1033489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1033489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1033489 g1033489 (by norm_num)
  · have h6 : m % (2 * 43122) = 43122 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43122) h6  -- d = 43122: 5 | 2^43122+1, 172489+1
    rw [show (2:ℕ) ^ 43122 = (2 ^ 200) ^ 215 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g172489 : 172489 ∈ P := S2 172489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 172489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 172489 g172489 (by norm_num)
  · have h6 : m % (2 * 43158) = 43158 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43158) h6  -- d = 43158: 7 | 13+1, 172633+1
    rw [show (2:ℕ) ^ 43158 = (2 ^ 200) ^ 215 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 215 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g172633 : 172633 ∈ P := S2 172633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 172633 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 172633 g172633 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 43242) = 43242 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43242) h6  -- d = 43242: 13 | 2^43242+1, 8293+1
    rw [show (2:ℕ) ^ 43242 = (2 ^ 200) ^ 216 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1210777 : 1210777 ∈ P := S2 1210777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1210777 (by norm_num))
    have g8293 : 8293 ∈ P := S1 8293 (by norm_num) (by norm_num) (hnz (by norm_num)) 1210777 g1210777 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 8293 g8293 (by norm_num)
  · have h6 : m % (2 * 43266) = 43266 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43266) h6  -- d = 43266: 7^2 | 86533+1
    rw [show (2:ℕ) ^ 43266 = (2 ^ 200) ^ 216 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86533 : 86533 ∈ P := S2 86533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86533 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 86533 g86533 (by norm_num)
  · have h6 : m % (2 * 43278) = 43278 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43278) h6  -- d = 43278: 5 | 2^43278+1, 548189+1
    rw [show (2:ℕ) ^ 43278 = (2 ^ 200) ^ 216 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g548189 : 548189 ∈ P := S2 548189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 548189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 548189 g548189 (by norm_num)
  · have h6 : m % (2 * 43314) = 43314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43314) h6  -- d = 43314: 5 | 2^43314+1, 86629+1
    rw [show (2:ℕ) ^ 43314 = (2 ^ 200) ^ 216 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 216 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g86629 : 86629 ∈ P := S2 86629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 86629 g86629 (by norm_num)
  · have h6 : m % (2 * 43422) = 43422 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43422) h6  -- d = 43422: 5^2 | 28949+1
    rw [show (2:ℕ) ^ 43422 = (2 ^ 200) ^ 217 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g28949 : 28949 ∈ P := S2 28949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 28949 g28949 (by norm_num)
  · have h6 : m % (2 * 43458) = 43458 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43458) h6  -- d = 43458: 5 | 2^43458+1, 239+1
    rw [show (2:ℕ) ^ 43458 = (2 ^ 200) ^ 217 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g521497 : 521497 ∈ P := S2 521497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 521497 (by norm_num))
    have g239 : 239 ∈ P := S1 239 (by norm_num) (by norm_num) (hnz (by norm_num)) 521497 g521497 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 239 g239 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 43482) = 43482 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43482) h6  -- d = 43482: 5 | 2^43482+1, 179+1
    rw [show (2:ℕ) ^ 43482 = (2 ^ 200) ^ 217 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g57977 : 57977 ∈ P := S2 57977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57977 (by norm_num))
    have g3221 : 3221 ∈ P := S1 3221 (by norm_num) (by norm_num) (hnz (by norm_num)) 57977 g57977 (by norm_num)
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 3221 g3221 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 179 g179 (by norm_num)
  · have h6 : m % (2 * 43518) = 43518 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43518) h6  -- d = 43518: 7 | 13+1, 87037+1
    rw [show (2:ℕ) ^ 43518 = (2 ^ 200) ^ 217 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 217 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g87037 : 87037 ∈ P := S2 87037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87037 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 87037 g87037 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 43698) = 43698 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43698) h6  -- d = 43698: 5 | 2^43698+1, 699169+1
    rw [show (2:ℕ) ^ 43698 = (2 ^ 200) ^ 218 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 218 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g699169 : 699169 ∈ P := S2 699169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 699169 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 699169 g699169 (by norm_num)
  · have h6 : m % (2 * 43782) = 43782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43782) h6  -- d = 43782: 5 | 2^43782+1, 19+1
    rw [show (2:ℕ) ^ 43782 = (2 ^ 200) ^ 218 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 218 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g262693 : 262693 ∈ P := S2 262693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 262693 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 262693 g262693 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 43842) = 43842 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43842) h6  -- d = 43842: 13 | 2^43842+1, 1117+1
    rw [show (2:ℕ) ^ 43842 = (2 ^ 200) ^ 219 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g350737 : 350737 ∈ P := S2 350737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 350737 (by norm_num))
    have g1117 : 1117 ∈ P := S1 1117 (by norm_num) (by norm_num) (hnz (by norm_num)) 350737 g350737 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1117 g1117 (by norm_num)
  · have h6 : m % (2 * 43854) = 43854 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43854) h6  -- d = 43854: 5 | 2^43854+1, 1841869+1
    rw [show (2:ℕ) ^ 43854 = (2 ^ 200) ^ 219 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1841869 : 1841869 ∈ P := S2 1841869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1841869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1841869 g1841869 (by norm_num)
  · have h6 : m % (2 * 43926) = 43926 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43926) h6  -- d = 43926: 13 | 2^43926+1, 87853+1
    rw [show (2:ℕ) ^ 43926 = (2 ^ 200) ^ 219 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g87853 : 87853 ∈ P := S2 87853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87853 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 87853 g87853 (by norm_num)
  · have h6 : m % (2 * 43986) = 43986 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43986) h6  -- d = 43986: 7 | 13+1, 43987+1
    rw [show (2:ℕ) ^ 43986 = (2 ^ 200) ^ 219 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g87973 : 87973 ∈ P := S2 87973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87973 (by norm_num))
    have g43987 : 43987 ∈ P := S1 43987 (by norm_num) (by norm_num) (hnz (by norm_num)) 87973 g87973 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 43987 g43987 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 43998) = 43998 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 43998) h6  -- d = 43998: 5 | 2^43998+1, 26662789+1
    rw [show (2:ℕ) ^ 43998 = (2 ^ 200) ^ 219 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 219 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26662789 : 26662789 ∈ P := S2 26662789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26662789 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 26662789 g26662789 (by norm_num)
  · have h6 : m % (2 * 44094) = 44094 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44094) h6  -- d = 44094: 7 | 13+1, 220471+1
    rw [show (2:ℕ) ^ 44094 = (2 ^ 200) ^ 220 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g440941 : 440941 ∈ P := S2 440941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 440941 (by norm_num))
    have g220471 : 220471 ∈ P := S1 220471 (by norm_num) (by norm_num) (hnz (by norm_num)) 440941 g440941 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 220471 g220471 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 44106) = 44106 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44106) h6  -- d = 44106: 264637 | 2^44106+1, 529273+1
    rw [show (2:ℕ) ^ 44106 = (2 ^ 200) ^ 220 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 220 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g529273 : 529273 ∈ P := S2 529273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529273 (by norm_num))
    exact S4 264637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264637 (by norm_num)) 529273 g529273 (by norm_num)
  · have h6 : m % (2 * 44214) = 44214 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44214) h6  -- d = 44214: 5^2 | 1414849+1
    rw [show (2:ℕ) ^ 44214 = (2 ^ 200) ^ 221 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 221 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1414849 : 1414849 ∈ P := S2 1414849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1414849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1414849 g1414849 (by norm_num)
  · have h6 : m % (2 * 44358) = 44358 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44358) h6  -- d = 44358: 5 | 2^44358+1, 1153309+1
    rw [show (2:ℕ) ^ 44358 = (2 ^ 200) ^ 221 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 221 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1153309 : 1153309 ∈ P := S2 1153309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1153309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1153309 g1153309 (by norm_num)
  · have h6 : m % (2 * 44466) = 44466 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44466) h6  -- d = 44466: 5 | 2^44466+1, 2875469+1
    rw [show (2:ℕ) ^ 44466 = (2 ^ 200) ^ 222 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2875469 : 2875469 ∈ P := S2 2875469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2875469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2875469 g2875469 (by norm_num)
  · have h6 : m % (2 * 44502) = 44502 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44502) h6  -- d = 44502: 5 | 2^44502+1, 29669+1
    rw [show (2:ℕ) ^ 44502 = (2 ^ 200) ^ 222 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29669 : 29669 ∈ P := S2 29669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29669 g29669 (by norm_num)
  · have h6 : m % (2 * 44598) = 44598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44598) h6  -- d = 44598: 13 | 2^44598+1, 467+1
    rw [show (2:ℕ) ^ 44598 = (2 ^ 200) ^ 222 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 222 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g178393 : 178393 ∈ P := S2 178393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178393 (by norm_num))
    have g467 : 467 ∈ P := S1 467 (by norm_num) (by norm_num) (hnz (by norm_num)) 178393 g178393 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 467 g467 (by norm_num)
  · have h6 : m % (2 * 44706) = 44706 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44706) h6  -- d = 44706: 13 | 2^44706+1, 89413+1
    rw [show (2:ℕ) ^ 44706 = (2 ^ 200) ^ 223 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89413 : 89413 ∈ P := S2 89413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89413 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 89413 g89413 (by norm_num)
  · have h6 : m % (2 * 44742) = 44742 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44742) h6  -- d = 44742: 5 | 2^44742+1, 626389+1
    rw [show (2:ℕ) ^ 44742 = (2 ^ 200) ^ 223 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g626389 : 626389 ∈ P := S2 626389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 626389 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 626389 g626389 (by norm_num)
  · have h6 : m % (2 * 44754) = 44754 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44754) h6  -- d = 44754: 7 | 13+1, 1118851+1
    rw [show (2:ℕ) ^ 44754 = (2 ^ 200) ^ 223 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 223 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2237701 : 2237701 ∈ P := S2 2237701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2237701 (by norm_num))
    have g1118851 : 1118851 ∈ P := S1 1118851 (by norm_num) (by norm_num) (hnz (by norm_num)) 2237701 g2237701 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1118851 g1118851 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 44862) = 44862 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44862) h6  -- d = 44862: 5^2 | 3170249+1
    rw [show (2:ℕ) ^ 44862 = (2 ^ 200) ^ 224 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3170249 : 3170249 ∈ P := S2 3170249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3170249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3170249 g3170249 (by norm_num)
  · have h6 : m % (2 * 44886) = 44886 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44886) h6  -- d = 44886: 5^2 | 807949+1
    rw [show (2:ℕ) ^ 44886 = (2 ^ 200) ^ 224 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g807949 : 807949 ∈ P := S2 807949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 807949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 807949 g807949 (by norm_num)
  · have h6 : m % (2 * 44922) = 44922 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44922) h6  -- d = 44922: 7^2 | 808597+1
    rw [show (2:ℕ) ^ 44922 = (2 ^ 200) ^ 224 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g808597 : 808597 ∈ P := S2 808597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 808597 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 808597 g808597 (by norm_num)
  · have h6 : m % (2 * 44934) = 44934 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44934) h6  -- d = 44934: 5 | 2^44934+1, 8627329+1
    rw [show (2:ℕ) ^ 44934 = (2 ^ 200) ^ 224 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8627329 : 8627329 ∈ P := S2 8627329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8627329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 8627329 g8627329 (by norm_num)
  · have h6 : m % (2 * 44994) = 44994 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 44994) h6  -- d = 44994: 5 | 2^44994+1, 89989+1
    rw [show (2:ℕ) ^ 44994 = (2 ^ 200) ^ 224 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 224 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g89989 : 89989 ∈ P := S2 89989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89989 g89989 (by norm_num)
  · have h6 : m % (2 * 45042) = 45042 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45042) h6  -- d = 45042: 5 | 2^45042+1, 30029+1
    rw [show (2:ℕ) ^ 45042 = (2 ^ 200) ^ 225 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 225 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30029 : 30029 ∈ P := S2 30029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30029 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 30029 g30029 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 45102) = 45102 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45102) h6  -- d = 45102: 5 | 2^45102+1, 29+1
    rw [show (2:ℕ) ^ 45102 = (2 ^ 200) ^ 225 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 225 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g360817 : 360817 ∈ P := S2 360817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 360817 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 360817 g360817 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 45138) = 45138 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45138) h6  -- d = 45138: 7 | 13+1, 1217+1
    rw [show (2:ℕ) ^ 45138 = (2 ^ 200) ^ 225 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 225 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g993037 : 993037 ∈ P := S2 993037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 993037 (by norm_num))
    have g29207 : 29207 ∈ P := S1 29207 (by norm_num) (by norm_num) (hnz (by norm_num)) 993037 g993037 (by norm_num)
    have g1217 : 1217 ∈ P := S1 1217 (by norm_num) (by norm_num) (hnz (by norm_num)) 29207 g29207 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1217 g1217 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45222) = 45222 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45222) h6  -- d = 45222: 7 | 13+1, 271333+1
    rw [show (2:ℕ) ^ 45222 = (2 ^ 200) ^ 226 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g271333 : 271333 ∈ P := S2 271333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 271333 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 271333 g271333 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45246) = 45246 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45246) h6  -- d = 45246: 3^8 | (2^45246+1) prod (p+1), p in {5, 23769233, 440171, 137, 12227}
    rw [show (2:ℕ) ^ 45246 = (2 ^ 200) ^ 226 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g23769233 : 23769233 ∈ P := S2 23769233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23769233 (by norm_num))
    have g440171 : 440171 ∈ P := S1 440171 (by norm_num) (by norm_num) (hnz (by norm_num)) 23769233 g23769233 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g12227 : 12227 ∈ P := S1 12227 (by norm_num) (by norm_num) (hnz (by norm_num)) 440171 g440171 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g23769233 (by simp) (by norm_num : 3 ^ 3 ∣ 23769233 + 1)
    have b3 := bud_cons b2 g440171 (by simp) (by norm_num : 3 ^ 2 ∣ 440171 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g12227 (by simp) (by norm_num : 3 ^ 1 ∣ 12227 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have h6 : m % (2 * 45282) = 45282 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45282) h6  -- d = 45282: 7^2 | 724513+1
    rw [show (2:ℕ) ^ 45282 = (2 ^ 200) ^ 226 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g724513 : 724513 ∈ P := S2 724513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724513 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 724513 g724513 (by norm_num)
  · have h6 : m % (2 * 45294) = 45294 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45294) h6  -- d = 45294: 7 | 13+1, 30197+1
    rw [show (2:ℕ) ^ 45294 = (2 ^ 200) ^ 226 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30197 : 30197 ∈ P := S2 30197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30197 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 30197 g30197 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45354) = 45354 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45354) h6  -- d = 45354: 5 | 2^45354+1, 90709+1
    rw [show (2:ℕ) ^ 45354 = (2 ^ 200) ^ 226 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g90709 : 90709 ∈ P := S2 90709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 90709 g90709 (by norm_num)
  · have h6 : m % (2 * 45366) = 45366 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45366) h6  -- d = 45366: 5^2 | 1270249+1
    rw [show (2:ℕ) ^ 45366 = (2 ^ 200) ^ 226 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 226 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1270249 : 1270249 ∈ P := S2 1270249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1270249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1270249 g1270249 (by norm_num)
  · have h6 : m % (2 * 45438) = 45438 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45438) h6  -- d = 45438: 3^8 | (2^45438+1) prod (p+1), p in {5, 30293, 11, 17}
    rw [show (2:ℕ) ^ 45438 = (2 ^ 200) ^ 227 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g30293 : 30293 ∈ P := S2 30293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30293 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 30293 g30293 (by norm_num)
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 30293 g30293 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g30293 (by simp) (by norm_num : 3 ^ 4 ∣ 30293 + 1)
    have b3 := bud_cons b2 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b4 := bud_cons b3 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have h6 : m % (2 * 45462) = 45462 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45462) h6  -- d = 45462: 3^8 | (2^45462+1) prod (p+1), p in {5, 60617, 424313, 10103, 11, 23, 3011}
    rw [show (2:ℕ) ^ 45462 = (2 ^ 200) ^ 227 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g60617 : 60617 ∈ P := S2 60617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60617 (by norm_num))
    have g424313 : 424313 ∈ P := S2 424313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 424313 (by norm_num))
    have g10103 : 10103 ∈ P := S1 10103 (by norm_num) (by norm_num) (hnz (by norm_num)) 60617 g60617 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 424313 g424313 (by norm_num)
    have g26731657 : 26731657 ∈ P := S2 26731657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26731657 (by norm_num))
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 26731657 g26731657 (by norm_num)
    have g3011 : 3011 ∈ P := S1 3011 (by norm_num) (by norm_num) (hnz (by norm_num)) 26731657 g26731657 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g60617 (by simp) (by norm_num : 3 ^ 1 ∣ 60617 + 1)
    have b3 := bud_cons b2 g424313 (by simp) (by norm_num : 3 ^ 2 ∣ 424313 + 1)
    have b4 := bud_cons b3 g10103 (by simp) (by norm_num : 3 ^ 1 ∣ 10103 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g3011 (by simp) (by norm_num : 3 ^ 1 ∣ 3011 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have h6 : m % (2 * 45498) = 45498 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45498) h6  -- d = 45498: 5 | 2^45498+1, 272989+1
    rw [show (2:ℕ) ^ 45498 = (2 ^ 200) ^ 227 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g272989 : 272989 ∈ P := S2 272989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 272989 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 272989 g272989 (by norm_num)
  · have h6 : m % (2 * 45534) = 45534 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45534) h6  -- d = 45534: 7 | 13+1, 516053+1
    rw [show (2:ℕ) ^ 45534 = (2 ^ 200) ^ 227 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g516053 : 516053 ∈ P := S2 516053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516053 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 516053 g516053 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45546) = 45546 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45546) h6  -- d = 45546: 7 | 13+1, 3643681+1
    rw [show (2:ℕ) ^ 45546 = (2 ^ 200) ^ 227 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 227 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g3643681 : 3643681 ∈ P := S2 3643681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3643681 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3643681 g3643681 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45618) = 45618 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45618) h6  -- d = 45618: 7^2 | 91237+1
    rw [show (2:ℕ) ^ 45618 = (2 ^ 200) ^ 228 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g91237 : 91237 ∈ P := S2 91237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91237 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 91237 g91237 (by norm_num)
  · have h6 : m % (2 * 45642) = 45642 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45642) h6  -- d = 45642: 5 | 2^45642+1, 79+1
    rw [show (2:ℕ) ^ 45642 = (2 ^ 200) ^ 228 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g365137 : 365137 ∈ P := S2 365137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365137 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 365137 g365137 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have h6 : m % (2 * 45726) = 45726 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45726) h6  -- d = 45726: 7 | 13+1, 274357+1
    rw [show (2:ℕ) ^ 45726 = (2 ^ 200) ^ 228 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 228 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g274357 : 274357 ∈ P := S2 274357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 274357 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 274357 g274357 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 45834) = 45834 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45834) h6  -- d = 45834: 5 | 2^45834+1, 29+1
    rw [show (2:ℕ) ^ 45834 = (2 ^ 200) ^ 229 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30557 : 30557 ∈ P := S2 30557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30557 (by norm_num))
    have g463 : 463 ∈ P := S1 463 (by norm_num) (by norm_num) (hnz (by norm_num)) 30557 g30557 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 463 g463 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 45858) = 45858 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45858) h6  -- d = 45858: 13^2 | 611441+1
    rw [show (2:ℕ) ^ 45858 = (2 ^ 200) ^ 229 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g611441 : 611441 ∈ P := S2 611441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 611441 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 611441 g611441 (by norm_num)
  · have h6 : m % (2 * 45894) = 45894 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 45894) h6  -- d = 45894: 5 | 2^45894+1, 19+1
    rw [show (2:ℕ) ^ 45894 = (2 ^ 200) ^ 229 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 229 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g183577 : 183577 ∈ P := S2 183577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183577 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 183577 g183577 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 46014) = 46014 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46014) h6  -- d = 46014: 7 | 13+1, 184057+1
    rw [show (2:ℕ) ^ 46014 = (2 ^ 200) ^ 230 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g184057 : 184057 ∈ P := S2 184057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184057 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 184057 g184057 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 46038) = 46038 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46038) h6  -- d = 46038: 7 | 13+1, 92077+1
    rw [show (2:ℕ) ^ 46038 = (2 ^ 200) ^ 230 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g92077 : 92077 ∈ P := S2 92077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92077 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 92077 g92077 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 46086) = 46086 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46086) h6  -- d = 46086: 7 | 13+1, 17359061+1
    rw [show (2:ℕ) ^ 46086 = (2 ^ 200) ^ 230 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g17359061 : 17359061 ∈ P := S2 17359061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17359061 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 17359061 g17359061 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 46122) = 46122 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46122) h6  -- d = 46122: 5 | 2^46122+1, 184489+1
    rw [show (2:ℕ) ^ 46122 = (2 ^ 200) ^ 230 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g184489 : 184489 ∈ P := S2 184489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 184489 g184489 (by norm_num)
  · have h6 : m % (2 * 46146) = 46146 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46146) h6  -- d = 46146: 5 | 2^46146+1, 20673409+1
    rw [show (2:ℕ) ^ 46146 = (2 ^ 200) ^ 230 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g20673409 : 20673409 ∈ P := S2 20673409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20673409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 20673409 g20673409 (by norm_num)
  · have h6 : m % (2 * 46194) = 46194 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46194) h6  -- d = 46194: 5 | 2^46194+1, 269+1
    rw [show (2:ℕ) ^ 46194 = (2 ^ 200) ^ 230 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 230 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3695521 : 3695521 ∈ P := S2 3695521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3695521 (by norm_num))
    have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 3695521 g3695521 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 269 g269 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 46218) = 46218 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46218) h6  -- d = 46218: 5 | 2^46218+1, 277309+1
    rw [show (2:ℕ) ^ 46218 = (2 ^ 200) ^ 231 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 231 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g277309 : 277309 ∈ P := S2 277309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 277309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 277309 g277309 (by norm_num)
  · have h6 : m % (2 * 46302) = 46302 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46302) h6  -- d = 46302: 5 | 2^46302+1, 30869+1
    rw [show (2:ℕ) ^ 46302 = (2 ^ 200) ^ 231 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 231 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30869 : 30869 ∈ P := S2 30869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 30869 g30869 (by norm_num)
  · have h6 : m % (2 * 46338) = 46338 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46338) h6  -- d = 46338: 5 | 2^46338+1, 19+1
    rw [show (2:ℕ) ^ 46338 = (2 ^ 200) ^ 231 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 231 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g30893 : 30893 ∈ P := S2 30893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30893 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 30893 g30893 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 46362) = 46362 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46362) h6  -- d = 46362: 5 | 2^46362+1, 5439809+1
    rw [show (2:ℕ) ^ 46362 = (2 ^ 200) ^ 231 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 231 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5439809 : 5439809 ∈ P := S2 5439809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5439809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5439809 g5439809 (by norm_num)
  · have h6 : m % (2 * 46446) = 46446 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46446) h6  -- d = 46446: 7 | 13+1, 30468577+1
    rw [show (2:ℕ) ^ 46446 = (2 ^ 200) ^ 232 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 232 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g30468577 : 30468577 ∈ P := S2 30468577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30468577 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 30468577 g30468577 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 46518) = 46518 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46518) h6  -- d = 46518: 3^8 | (2^46518+1) prod (p+1), p in {5, 31013, 137, 431, 23}
    rw [show (2:ℕ) ^ 46518 = (2 ^ 200) ^ 232 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 232 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g31013 : 31013 ∈ P := S2 31013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31013 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g1723 : 1723 ∈ P := S1 1723 (by norm_num) (by norm_num) (hnz (by norm_num)) 31013 g31013 (by norm_num)
    have g431 : 431 ∈ P := S1 431 (by norm_num) (by norm_num) (hnz (by norm_num)) 1723 g1723 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g31013 (by simp) (by norm_num : 3 ^ 2 ∣ 31013 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g431 (by simp) (by norm_num : 3 ^ 3 ∣ 431 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have h6 : m % (2 * 46734) = 46734 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46734) h6  -- d = 46734: 5 | 2^46734+1, 971029+1
    rw [show (2:ℕ) ^ 46734 = (2 ^ 200) ^ 233 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 233 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5826173 : 5826173 ∈ P := S2 5826173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5826173 (by norm_num))
    have g971029 : 971029 ∈ P := S1 971029 (by norm_num) (by norm_num) (hnz (by norm_num)) 5826173 g5826173 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 971029 g971029 (by norm_num)
  · have h6 : m % (2 * 46758) = 46758 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46758) h6  -- d = 46758: 7 | 13+1, 155861+1
    rw [show (2:ℕ) ^ 46758 = (2 ^ 200) ^ 233 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 233 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g155861 : 155861 ∈ P := S2 155861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155861 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 155861 g155861 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 46902) = 46902 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46902) h6  -- d = 46902: 5 | 2^46902+1, 2909+1
    rw [show (2:ℕ) ^ 46902 = (2 ^ 200) ^ 234 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6097261 : 6097261 ∈ P := S2 6097261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6097261 (by norm_num))
    have g3048631 : 3048631 ∈ P := S1 3048631 (by norm_num) (by norm_num) (hnz (by norm_num)) 6097261 g6097261 (by norm_num)
    have g2909 : 2909 ∈ P := S1 2909 (by norm_num) (by norm_num) (hnz (by norm_num)) 3048631 g3048631 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2909 g2909 (by norm_num)
  · have h6 : m % (2 * 46938) = 46938 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46938) h6  -- d = 46938: 5^2 | 35015749+1
    rw [show (2:ℕ) ^ 46938 = (2 ^ 200) ^ 234 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35015749 : 35015749 ∈ P := S2 35015749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35015749 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 35015749 g35015749 (by norm_num)
  · have h6 : m % (2 * 46974) = 46974 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 46974) h6  -- d = 46974: 13 | 2^46974+1, 62633+1
    rw [show (2:ℕ) ^ 46974 = (2 ^ 200) ^ 234 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 234 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g62633 : 62633 ∈ P := S2 62633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62633 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 62633 g62633 (by norm_num)
  · have h6 : m % (2 * 47046) = 47046 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47046) h6  -- d = 47046: 5 | 2^47046+1, 919+1
    rw [show (2:ℕ) ^ 47046 = (2 ^ 200) ^ 235 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 235 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g470461 : 470461 ∈ P := S2 470461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 470461 (by norm_num))
    have g235231 : 235231 ∈ P := S1 235231 (by norm_num) (by norm_num) (hnz (by norm_num)) 470461 g470461 (by norm_num)
    have g7351 : 7351 ∈ P := S1 7351 (by norm_num) (by norm_num) (hnz (by norm_num)) 235231 g235231 (by norm_num)
    have g919 : 919 ∈ P := S1 919 (by norm_num) (by norm_num) (hnz (by norm_num)) 7351 g7351 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 919 g919 (by norm_num)
  · have h6 : m % (2 * 47118) = 47118 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47118) h6  -- d = 47118: 13^2 | 5407+1
    rw [show (2:ℕ) ^ 47118 = (2 ^ 200) ^ 235 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 235 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g659653 : 659653 ∈ P := S2 659653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 659653 (by norm_num))
    have g5407 : 5407 ∈ P := S1 5407 (by norm_num) (by norm_num) (hnz (by norm_num)) 659653 g659653 (by norm_num)
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5407 g5407 (by norm_num)
  · have h6 : m % (2 * 47202) = 47202 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47202) h6  -- d = 47202: 5 | 2^47202+1, 31469+1
    rw [show (2:ℕ) ^ 47202 = (2 ^ 200) ^ 236 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31469 : 31469 ∈ P := S2 31469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 31469 g31469 (by norm_num)
  · have h6 : m % (2 * 47238) = 47238 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47238) h6  -- d = 47238: 5^2 | 2172949+1
    rw [show (2:ℕ) ^ 47238 = (2 ^ 200) ^ 236 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2172949 : 2172949 ∈ P := S2 2172949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2172949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2172949 g2172949 (by norm_num)
  · have h6 : m % (2 * 47274) = 47274 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47274) h6  -- d = 47274: 13 | 2^47274+1, 7563841+1
    rw [show (2:ℕ) ^ 47274 = (2 ^ 200) ^ 236 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7563841 : 7563841 ∈ P := S2 7563841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7563841 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 7563841 g7563841 (by norm_num)
  · have h6 : m % (2 * 47298) = 47298 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47298) h6  -- d = 47298: 7 | 13+1, 94597+1
    rw [show (2:ℕ) ^ 47298 = (2 ^ 200) ^ 236 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 236 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g94597 : 94597 ∈ P := S2 94597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94597 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 94597 g94597 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 47406) = 47406 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47406) h6  -- d = 47406: 7 | 13+1, 7584961+1
    rw [show (2:ℕ) ^ 47406 = (2 ^ 200) ^ 237 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g7584961 : 7584961 ∈ P := S2 7584961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7584961 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 7584961 g7584961 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 47442) = 47442 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47442) h6  -- d = 47442: 7 | 13+1, 2182333+1
    rw [show (2:ℕ) ^ 47442 = (2 ^ 200) ^ 237 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2182333 : 2182333 ∈ P := S2 2182333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2182333 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2182333 g2182333 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 47514) = 47514 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47514) h6  -- d = 47514: 5 | 2^47514+1, 1045309+1
    rw [show (2:ℕ) ^ 47514 = (2 ^ 200) ^ 237 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1045309 : 1045309 ∈ P := S2 1045309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1045309 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1045309 g1045309 (by norm_num)
  · have h6 : m % (2 * 47562) = 47562 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47562) h6  -- d = 47562: 7 | 13+1, 9797773+1
    rw [show (2:ℕ) ^ 47562 = (2 ^ 200) ^ 237 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g9797773 : 9797773 ∈ P := S2 9797773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9797773 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 9797773 g9797773 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 47598) = 47598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47598) h6  -- d = 47598: 5 | 2^47598+1, 89+1
    rw [show (2:ℕ) ^ 47598 = (2 ^ 200) ^ 237 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 237 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1364477 : 1364477 ∈ P := S2 1364477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1364477 (by norm_num))
    have g3203 : 3203 ∈ P := S1 3203 (by norm_num) (by norm_num) (hnz (by norm_num)) 1364477 g1364477 (by norm_num)
    have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 3203 g3203 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 89 g89 (by norm_num)
  · have h6 : m % (2 * 47622) = 47622 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47622) h6  -- d = 47622: 13 | 2^47622+1, 380977+1
    rw [show (2:ℕ) ^ 47622 = (2 ^ 200) ^ 238 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g380977 : 380977 ∈ P := S2 380977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 380977 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 380977 g380977 (by norm_num)
  · have h6 : m % (2 * 47706) = 47706 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47706) h6  -- d = 47706: 7 | 13+1, 127217+1
    rw [show (2:ℕ) ^ 47706 = (2 ^ 200) ^ 238 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g127217 : 127217 ∈ P := S2 127217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 127217 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 127217 g127217 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 47778) = 47778 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47778) h6  -- d = 47778: 13 | 2^47778+1, 1624453+1
    rw [show (2:ℕ) ^ 47778 = (2 ^ 200) ^ 238 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 238 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1624453 : 1624453 ∈ P := S2 1624453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1624453 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1624453 g1624453 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 47958) = 47958 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 47958) h6  -- d = 47958: 73^2 | 31973+1
    rw [show (2:ℕ) ^ 47958 = (2 ^ 200) ^ 239 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 239 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g31973 : 31973 ∈ P := S2 31973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31973 (by norm_num))
    exact S6 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 31973 g31973 (by norm_num)
  · have h6 : m % (2 * 48054) = 48054 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48054) h6  -- d = 48054: 7 | 13+1, 544613+1
    rw [show (2:ℕ) ^ 48054 = (2 ^ 200) ^ 240 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g544613 : 544613 ∈ P := S2 544613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 544613 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 544613 g544613 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48066) = 48066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48066) h6  -- d = 48066: 7 | 13+1, 2050817+1
    rw [show (2:ℕ) ^ 48066 = (2 ^ 200) ^ 240 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2050817 : 2050817 ∈ P := S2 2050817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2050817 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2050817 g2050817 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48102) = 48102 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48102) h6  -- d = 48102: 5 | 2^48102+1, 32069+1
    rw [show (2:ℕ) ^ 48102 = (2 ^ 200) ^ 240 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 240 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32069 : 32069 ∈ P := S2 32069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32069 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 32069 g32069 (by norm_num)
  · have h6 : m % (2 * 48234) = 48234 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48234) h6  -- d = 48234: 5 | 2^48234+1, 96469+1
    rw [show (2:ℕ) ^ 48234 = (2 ^ 200) ^ 241 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 241 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g96469 : 96469 ∈ P := S2 96469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96469 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 96469 g96469 (by norm_num)
  · have h6 : m % (2 * 48318) = 48318 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48318) h6  -- d = 48318: 7 | 13+1, 32213+1
    rw [show (2:ℕ) ^ 48318 = (2 ^ 200) ^ 241 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 241 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g32213 : 32213 ∈ P := S2 32213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32213 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 32213 g32213 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48354) = 48354 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48354) h6  -- d = 48354: 5^2 | 199+1
    rw [show (2:ℕ) ^ 48354 = (2 ^ 200) ^ 241 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 241 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32237 : 32237 ∈ P := S2 32237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32237 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 32237 g32237 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have h6 : m % (2 * 48414) = 48414 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48414) h6  -- d = 48414: 7 | 13+1, 64553+1
    rw [show (2:ℕ) ^ 48414 = (2 ^ 200) ^ 242 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g64553 : 64553 ∈ P := S2 64553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64553 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 64553 g64553 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48486) = 48486 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48486) h6  -- d = 48486: 13 | 2^48486+1, 103+1
    rw [show (2:ℕ) ^ 48486 = (2 ^ 200) ^ 242 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g40695917 : 40695917 ∈ P := S2 40695917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40695917 (by norm_num))
    have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 40695917 g40695917 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 103 g103 (by norm_num)
  · have h6 : m % (2 * 48558) = 48558 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48558) h6  -- d = 48558: 7^2 | 97117+1
    rw [show (2:ℕ) ^ 48558 = (2 ^ 200) ^ 242 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 242 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g97117 : 97117 ∈ P := S2 97117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97117 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97117 g97117 (by norm_num)
  · have h6 : m % (2 * 48606) = 48606 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48606) h6  -- d = 48606: 13 | 2^48606+1, 97213+1
    rw [show (2:ℕ) ^ 48606 = (2 ^ 200) ^ 243 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g97213 : 97213 ∈ P := S2 97213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97213 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 97213 g97213 (by norm_num)
  · have h6 : m % (2 * 48666) = 48666 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48666) h6  -- d = 48666: 7 | 13+1, 291997+1
    rw [show (2:ℕ) ^ 48666 = (2 ^ 200) ^ 243 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g291997 : 291997 ∈ P := S2 291997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 291997 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 291997 g291997 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48702) = 48702 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48702) h6  -- d = 48702: 5 | 2^48702+1, 194809+1
    rw [show (2:ℕ) ^ 48702 = (2 ^ 200) ^ 243 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g194809 : 194809 ∈ P := S2 194809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 194809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 194809 g194809 (by norm_num)
  · have h6 : m % (2 * 48738) = 48738 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48738) h6  -- d = 48738: 7 | 13+1, 487381+1
    rw [show (2:ℕ) ^ 48738 = (2 ^ 200) ^ 243 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 243 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g487381 : 487381 ∈ P := S2 487381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 487381 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 487381 g487381 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 48882) = 48882 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48882) h6  -- d = 48882: 5^2 | 684349+1
    rw [show (2:ℕ) ^ 48882 = (2 ^ 200) ^ 244 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g684349 : 684349 ∈ P := S2 684349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 684349 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 684349 g684349 (by norm_num)
  · have h6 : m % (2 * 48966) = 48966 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 48966) h6  -- d = 48966: 7^2 | 1273117+1
    rw [show (2:ℕ) ^ 48966 = (2 ^ 200) ^ 244 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 244 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1273117 : 1273117 ∈ P := S2 1273117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1273117 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1273117 g1273117 (by norm_num)
  · have h6 : m % (2 * 49002) = 49002 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49002) h6  -- d = 49002: 7 | 13+1, 294013+1
    rw [show (2:ℕ) ^ 49002 = (2 ^ 200) ^ 245 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 245 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g294013 : 294013 ∈ P := S2 294013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 294013 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 294013 g294013 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49074) = 49074 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49074) h6  -- d = 49074: 7 | 13+1, 32717+1
    rw [show (2:ℕ) ^ 49074 = (2 ^ 200) ^ 245 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 245 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g32717 : 32717 ∈ P := S2 32717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32717 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 32717 g32717 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49146) = 49146 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49146) h6  -- d = 49146: 7 | 13+1, 786337+1
    rw [show (2:ℕ) ^ 49146 = (2 ^ 200) ^ 245 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 245 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g786337 : 786337 ∈ P := S2 786337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 786337 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 786337 g786337 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49254) = 49254 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49254) h6  -- d = 49254: 7^2 | 525377+1
    rw [show (2:ℕ) ^ 49254 = (2 ^ 200) ^ 246 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g525377 : 525377 ∈ P := S2 525377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 525377 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 525377 g525377 (by norm_num)
  · have h6 : m % (2 * 49314) = 49314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49314) h6  -- d = 49314: 19 | 197257+1, 32054101+1
    rw [show (2:ℕ) ^ 49314 = (2 ^ 200) ^ 246 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197257 : 197257 ∈ P := S2 197257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197257 (by norm_num))
    have g32054101 : 32054101 ∈ P := S2 32054101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32054101 (by norm_num))
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 197257 g197257 32054101 g32054101 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49386) = 49386 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49386) h6  -- d = 49386: 13 | 2^49386+1, 98773+1
    rw [show (2:ℕ) ^ 49386 = (2 ^ 200) ^ 246 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g98773 : 98773 ∈ P := S2 98773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98773 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 98773 g98773 (by norm_num)
  · have h6 : m % (2 * 49398) = 49398 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49398) h6  -- d = 49398: 13 | 2^49398+1, 691573+1
    rw [show (2:ℕ) ^ 49398 = (2 ^ 200) ^ 246 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 246 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g691573 : 691573 ∈ P := S2 691573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691573 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 691573 g691573 (by norm_num)
  · have h6 : m % (2 * 49422) = 49422 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49422) h6  -- d = 49422: 5 | 2^49422+1, 197689+1
    rw [show (2:ℕ) ^ 49422 = (2 ^ 200) ^ 247 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g197689 : 197689 ∈ P := S2 197689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 197689 g197689 (by norm_num)
  · have h6 : m % (2 * 49458) = 49458 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49458) h6  -- d = 49458: 5 | 2^49458+1, 14804429+1
    rw [show (2:ℕ) ^ 49458 = (2 ^ 200) ^ 247 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14804429 : 14804429 ∈ P := S2 14804429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14804429 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 14804429 g14804429 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 49578) = 49578 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49578) h6  -- d = 49578: 7 | 13+1, 33053+1
    rw [show (2:ℕ) ^ 49578 = (2 ^ 200) ^ 247 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 247 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g33053 : 33053 ∈ P := S2 33053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33053 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 33053 g33053 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49614) = 49614 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49614) h6  -- d = 49614: 5 | 2^49614+1, 7045189+1
    rw [show (2:ℕ) ^ 49614 = (2 ^ 200) ^ 248 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7045189 : 7045189 ∈ P := S2 7045189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7045189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 7045189 g7045189 (by norm_num)
  · have h6 : m % (2 * 49638) = 49638 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49638) h6  -- d = 49638: 5 | 2^49638+1, 49639+1
    rw [show (2:ℕ) ^ 49638 = (2 ^ 200) ^ 248 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g99277 : 99277 ∈ P := S2 99277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99277 (by norm_num))
    have g49639 : 49639 ∈ P := S1 49639 (by norm_num) (by norm_num) (hnz (by norm_num)) 99277 g99277 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 49639 g49639 (by norm_num)
  · have h6 : m % (2 * 49722) = 49722 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49722) h6  -- d = 49722: 5^2 | 33149+1
    rw [show (2:ℕ) ^ 49722 = (2 ^ 200) ^ 248 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33149 : 33149 ∈ P := S2 33149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33149 g33149 (by norm_num)
  · have h6 : m % (2 * 49758) = 49758 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49758) h6  -- d = 49758: 5 | 2^49758+1, 132689+1
    rw [show (2:ℕ) ^ 49758 = (2 ^ 200) ^ 248 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g132689 : 132689 ∈ P := S2 132689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132689 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 132689 g132689 (by norm_num)
  · have h6 : m % (2 * 49782) = 49782 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49782) h6  -- d = 49782: 7 | 13+1, 165941+1
    rw [show (2:ℕ) ^ 49782 = (2 ^ 200) ^ 248 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 248 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g165941 : 165941 ∈ P := S2 165941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 165941 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 165941 g165941 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 49866) = 49866 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49866) h6  -- d = 49866: 17^2 | 2127617+1
    rw [show (2:ℕ) ^ 49866 = (2 ^ 200) ^ 249 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2127617 : 2127617 ∈ P := S2 2127617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2127617 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2127617 g2127617 (by norm_num)
  · have h6 : m % (2 * 49902) = 49902 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49902) h6  -- d = 49902: 5 | 2^49902+1, 59+1
    rw [show (2:ℕ) ^ 49902 = (2 ^ 200) ^ 249 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g499021 : 499021 ∈ P := S2 499021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 499021 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 499021 g499021 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have h6 : m % (2 * 49974) = 49974 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 49974) h6  -- d = 49974: 5 | 2^49974+1, 36580969+1
    rw [show (2:ℕ) ^ 49974 = (2 ^ 200) ^ 249 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 249 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36580969 : 36580969 ∈ P := S2 36580969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36580969 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 36580969 g36580969 (by norm_num)
  · have h6 : m % (2 * 50118) = 50118 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50118) h6  -- d = 50118: 5 | 2^50118+1, 5569+1
    rw [show (2:ℕ) ^ 50118 = (2 ^ 200) ^ 250 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33413 : 33413 ∈ P := S2 33413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33413 (by norm_num))
    have g5569 : 5569 ∈ P := S1 5569 (by norm_num) (by norm_num) (hnz (by norm_num)) 33413 g33413 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5569 g5569 (by norm_num)
  · have h6 : m % (2 * 50178) = 50178 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50178) h6  -- d = 50178: 19^2 | 100357+1
    rw [show (2:ℕ) ^ 50178 = (2 ^ 200) ^ 250 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 250 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g100357 : 100357 ∈ P := S2 100357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100357 (by norm_num))
    exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 100357 g100357 (by norm_num)
  · have h6 : m % (2 * 50214) = 50214 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50214) h6  -- d = 50214: 547 | 3^7+1, 167381+1
    rw [show (2:ℕ) ^ 50214 = (2 ^ 200) ^ 251 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167381 : 167381 ∈ P := S2 167381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167381 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 167381 g167381 (by norm_num)
  · have h6 : m % (2 * 50262) = 50262 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50262) h6  -- d = 50262: 5^2 | 201049+1
    rw [show (2:ℕ) ^ 50262 = (2 ^ 200) ^ 251 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g201049 : 201049 ∈ P := S2 201049 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201049 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 201049 g201049 (by norm_num)
  · have h6 : m % (2 * 50322) = 50322 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50322) h6  -- d = 50322: 7^2 | 14895313+1
    rw [show (2:ℕ) ^ 50322 = (2 ^ 200) ^ 251 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g14895313 : 14895313 ∈ P := S2 14895313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14895313 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 14895313 g14895313 (by norm_num)
  · have h6 : m % (2 * 50334) = 50334 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50334) h6  -- d = 50334: 5 | 2^50334+1, 100669+1
    rw [show (2:ℕ) ^ 50334 = (2 ^ 200) ^ 251 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 251 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g100669 : 100669 ∈ P := S2 100669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100669 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 100669 g100669 (by norm_num)
  · have h6 : m % (2 * 50514) = 50514 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50514) h6  -- d = 50514: 5 | 2^50514+1, 29+1
    rw [show (2:ℕ) ^ 50514 = (2 ^ 200) ^ 252 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37380361 : 37380361 ∈ P := S2 37380361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37380361 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 37380361 g37380361 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 50574) = 50574 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50574) h6  -- d = 50574: 5^2 | 101149+1
    rw [show (2:ℕ) ^ 50574 = (2 ^ 200) ^ 252 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g101149 : 101149 ∈ P := S2 101149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101149 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 101149 g101149 (by norm_num)
  · have h6 : m % (2 * 50586) = 50586 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50586) h6  -- d = 50586: 5 | 2^50586+1, 1922269+1
    rw [show (2:ℕ) ^ 50586 = (2 ^ 200) ^ 252 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 252 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3844537 : 3844537 ∈ P := S2 3844537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3844537 (by norm_num))
    have g1922269 : 1922269 ∈ P := S1 1922269 (by norm_num) (by norm_num) (hnz (by norm_num)) 3844537 g3844537 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1922269 g1922269 (by norm_num)
  · have h6 : m % (2 * 50658) = 50658 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50658) h6  -- d = 50658: 13 | 2^50658+1, 33773+1
    rw [show (2:ℕ) ^ 50658 = (2 ^ 200) ^ 253 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33773 : 33773 ∈ P := S2 33773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33773 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 33773 g33773 (by norm_num)
  · have h6 : m % (2 * 50682) = 50682 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50682) h6  -- d = 50682: 7 | 13+1, 67577+1
    rw [show (2:ℕ) ^ 50682 = (2 ^ 200) ^ 253 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g67577 : 67577 ∈ P := S2 67577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67577 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 67577 g67577 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 50766) = 50766 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50766) h6  -- d = 50766: 7 | 13+1, 304597+1
    rw [show (2:ℕ) ^ 50766 = (2 ^ 200) ^ 253 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 253 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g304597 : 304597 ∈ P := S2 304597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 304597 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 304597 g304597 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 50802) = 50802 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 50802) h6  -- d = 50802: 5 | 2^50802+1, 541889+1
    rw [show (2:ℕ) ^ 50802 = (2 ^ 200) ^ 254 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 254 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g541889 : 541889 ∈ P := S2 541889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 541889 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 541889 g541889 (by norm_num)
  · have h6 : m % (2 * 51006) = 51006 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51006) h6  -- d = 51006: 11 | 102013+1, 43+1
    rw [show (2:ℕ) ^ 51006 = (2 ^ 200) ^ 255 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102013 : 102013 ∈ P := S2 102013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102013 (by norm_num))
    have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 102013 g102013 (by norm_num)
    have g773 : 773 ∈ P := S1 773 (by norm_num) (by norm_num) (hnz (by norm_num)) 4637 g4637 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 773 g773 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 102013 g102013 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 51078) = 51078 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51078) h6  -- d = 51078: 5^2 | 3499+1
    rw [show (2:ℕ) ^ 51078 = (2 ^ 200) ^ 255 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1021561 : 1021561 ∈ P := S2 1021561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1021561 (by norm_num))
    have g6997 : 6997 ∈ P := S1 6997 (by norm_num) (by norm_num) (hnz (by norm_num)) 1021561 g1021561 (by norm_num)
    have g3499 : 3499 ∈ P := S1 3499 (by norm_num) (by norm_num) (hnz (by norm_num)) 6997 g6997 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3499 g3499 (by norm_num)
  · have h6 : m % (2 * 51126) = 51126 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51126) h6  -- d = 51126: 5 | 2^51126+1, 29+1
    rw [show (2:ℕ) ^ 51126 = (2 ^ 200) ^ 255 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g102253 : 102253 ∈ P := S2 102253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102253 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 102253 g102253 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 51162) = 51162 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51162) h6  -- d = 51162: 7 | 13+1, 1534861+1
    rw [show (2:ℕ) ^ 51162 = (2 ^ 200) ^ 255 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 255 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g1534861 : 1534861 ∈ P := S2 1534861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1534861 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1534861 g1534861 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 51222) = 51222 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51222) h6  -- d = 51222: 5 | 2^51222+1, 59+1
    rw [show (2:ℕ) ^ 51222 = (2 ^ 200) ^ 256 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g8502853 : 8502853 ∈ P := S2 8502853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8502853 (by norm_num))
    have g1061 : 1061 ∈ P := S1 1061 (by norm_num) (by norm_num) (hnz (by norm_num)) 8502853 g8502853 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061 g1061 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have h6 : m % (2 * 51234) = 51234 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51234) h6  -- d = 51234: 13 | 2^51234+1, 5693+1
    rw [show (2:ℕ) ^ 51234 = (2 ^ 200) ^ 256 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34157 : 34157 ∈ P := S2 34157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34157 (by norm_num))
    have g5693 : 5693 ∈ P := S1 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) 34157 g34157 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 5693 g5693 (by norm_num)
  · have h6 : m % (2 * 51258) = 51258 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51258) h6  -- d = 51258: 7^2 | 25087+1
    rw [show (2:ℕ) ^ 51258 = (2 ^ 200) ^ 256 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g16607593 : 16607593 ∈ P := S2 16607593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16607593 (by norm_num))
    have g25087 : 25087 ∈ P := S1 25087 (by norm_num) (by norm_num) (hnz (by norm_num)) 16607593 g16607593 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 25087 g25087 (by norm_num)
  · have h6 : m % (2 * 51378) = 51378 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51378) h6  -- d = 51378: 5 | 2^51378+1, 29+1
    rw [show (2:ℕ) ^ 51378 = (2 ^ 200) ^ 256 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 256 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34253 : 34253 ∈ P := S2 34253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34253 (by norm_num))
    have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 34253 g34253 (by norm_num)
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 51438) = 51438 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51438) h6  -- d = 51438: 5 | 2^51438+1, 1851769+1
    rw [show (2:ℕ) ^ 51438 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 38 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1851769 : 1851769 ∈ P := S2 1851769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1851769 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1851769 g1851769 (by norm_num)
  · have h6 : m % (2 * 51582) = 51582 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51582) h6  -- d = 51582: 7^2 | 3821+1
    rw [show (2:ℕ) ^ 51582 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 182 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g68777 : 68777 ∈ P := S2 68777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68777 (by norm_num))
    have g3821 : 3821 ∈ P := S1 3821 (by norm_num) (by norm_num) (hnz (by norm_num)) 68777 g68777 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3821 g3821 (by norm_num)
  · have h6 : m % (2 * 51594) = 51594 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51594) h6  -- d = 51594: 5 | 2^51594+1, 19+1
    rw [show (2:ℕ) ^ 51594 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 194 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 1 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3095641 : 3095641 ∈ P := S2 3095641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3095641 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3095641 g3095641 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 51654) = 51654 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51654) h6  -- d = 51654: 13 | 2^51654+1, 516541+1
    rw [show (2:ℕ) ^ 51654 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 54 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g516541 : 516541 ∈ P := S2 516541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516541 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 516541 g516541 (by norm_num)
  · have h6 : m % (2 * 51738) = 51738 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51738) h6  -- d = 51738: 5 | 2^51738+1, 409+1
    rw [show (2:ℕ) ^ 51738 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 138 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g206953 : 206953 ∈ P := S2 206953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 206953 (by norm_num))
    have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 206953 g206953 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 409 g409 (by norm_num)
  · have h6 : m % (2 * 51762) = 51762 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51762) h6  -- d = 51762: 5^2 | 149+1
    rw [show (2:ℕ) ^ 51762 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 162 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g172541 : 172541 ∈ P := S2 172541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 172541 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 172541 g172541 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have h6 : m % (2 * 51774) = 51774 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51774) h6  -- d = 51774: 5^2 | 103549+1
    rw [show (2:ℕ) ^ 51774 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 174 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 2 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g103549 : 103549 ∈ P := S2 103549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 103549 g103549 (by norm_num)
  · have h6 : m % (2 * 51846) = 51846 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51846) h6  -- d = 51846: 3^8 | (2^51846+1) prod (p+1), p in {5, 449333, 9263153, 53}
    rw [show (2:ℕ) ^ 51846 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 46 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g449333 : 449333 ∈ P := S2 449333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 449333 (by norm_num))
    have g9263153 : 9263153 ∈ P := S2 9263153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9263153 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 449333 g449333 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g449333 (by simp) (by norm_num : 3 ^ 3 ∣ 449333 + 1)
    have b3 := bud_cons b2 g9263153 (by simp) (by norm_num : 3 ^ 1 ∣ 9263153 + 1)
    have b4 := bud_cons b3 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have h6 : m % (2 * 51882) = 51882 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51882) h6  -- d = 51882: 5 | 2^51882+1, 34589+1
    rw [show (2:ℕ) ^ 51882 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 82 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34589 : 34589 ∈ P := S2 34589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 34589 g34589 (by norm_num)
  · have h6 : m % (2 * 51978) = 51978 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 51978) h6  -- d = 51978: 5 | 2^51978+1, 311869+1
    rw [show (2:ℕ) ^ 51978 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 178 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 3 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g311869 : 311869 ∈ P := S2 311869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 311869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 311869 g311869 (by norm_num)
  · have h6 : m % (2 * 52014) = 52014 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52014) h6  -- d = 52014: 5^2 | 797549+1
    rw [show (2:ℕ) ^ 52014 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 14 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g797549 : 797549 ∈ P := S2 797549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 797549 g797549 (by norm_num)
  · have h6 : m % (2 * 52062) = 52062 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52062) h6  -- d = 52062: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 52062 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 62 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g1041241 : 1041241 ∈ P := S2 1041241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1041241 (by norm_num))
    have g520621 : 520621 ∈ P := S1 520621 (by norm_num) (by norm_num) (hnz (by norm_num)) 1041241 g1041241 (by norm_num)
    have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 520621 g520621 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 52086) = 52086 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52086) h6  -- d = 52086: 7^2 | 104173+1
    rw [show (2:ℕ) ^ 52086 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 86 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g104173 : 104173 ∈ P := S2 104173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 104173 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 104173 g104173 (by norm_num)
  · have h6 : m % (2 * 52134) = 52134 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52134) h6  -- d = 52134: 7 | 13+1, 6499373+1
    rw [show (2:ℕ) ^ 52134 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 134 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g6499373 : 6499373 ∈ P := S2 6499373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6499373 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6499373 g6499373 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 52158) = 52158 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52158) h6  -- d = 52158: 5 | 2^52158+1, 109+1
    rw [show (2:ℕ) ^ 52158 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 158 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g278177 : 278177 ∈ P := S2 278177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278177 (by norm_num))
    have g653 : 653 ∈ P := S1 653 (by norm_num) (by norm_num) (hnz (by norm_num)) 278177 g278177 (by norm_num)
    have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 653 g653 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 109 g109 (by norm_num)
  · have h6 : m % (2 * 52194) = 52194 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52194) h6  -- d = 52194: 7 | 13+1, 69593+1
    rw [show (2:ℕ) ^ 52194 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 194 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 4 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g69593 : 69593 ∈ P := S2 69593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69593 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 69593 g69593 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 52278) = 52278 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52278) h6  -- d = 52278: 5 | 2^52278+1, 139409+1
    rw [show (2:ℕ) ^ 52278 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 78 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139409 : 139409 ∈ P := S2 139409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139409 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 139409 g139409 (by norm_num)
  · have h6 : m % (2 * 52314) = 52314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52314) h6  -- d = 52314: 7 | 13+1, 209257+1
    rw [show (2:ℕ) ^ 52314 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 114 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g209257 : 209257 ∈ P := S2 209257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 209257 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 209257 g209257 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 52386) = 52386 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52386) h6  -- d = 52386: 13 | 2^52386+1, 139697+1
    rw [show (2:ℕ) ^ 52386 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 186 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 5 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g139697 : 139697 ∈ P := S2 139697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139697 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 139697 g139697 (by norm_num)
  · have h6 : m % (2 * 52422) = 52422 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52422) h6  -- d = 52422: 5^2 | 34949+1
    rw [show (2:ℕ) ^ 52422 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 22 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g34949 : 34949 ∈ P := S2 34949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 34949 g34949 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 52446) = 52446 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52446) h6  -- d = 52446: 13 | 2^52446+1, 857+1
    rw [show (2:ℕ) ^ 52446 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 46 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g174821 : 174821 ∈ P := S2 174821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174821 (by norm_num))
    have g29137 : 29137 ∈ P := S1 29137 (by norm_num) (by norm_num) (hnz (by norm_num)) 174821 g174821 (by norm_num)
    have g857 : 857 ∈ P := S1 857 (by norm_num) (by norm_num) (hnz (by norm_num)) 29137 g29137 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 857 g857 (by norm_num)
  · have h6 : m % (2 * 52482) = 52482 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52482) h6  -- d = 52482: 5 | 2^52482+1, 209929+1
    rw [show (2:ℕ) ^ 52482 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 82 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g209929 : 209929 ∈ P := S2 209929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 209929 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 209929 g209929 (by norm_num)
  · have h6 : m % (2 * 52518) = 52518 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52518) h6  -- d = 52518: 5 | 2^52518+1, 29+1
    rw [show (2:ℕ) ^ 52518 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 118 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 6 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g105037 : 105037 ∈ P := S2 105037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105037 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 105037 g105037 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 52674) = 52674 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52674) h6  -- d = 52674: 13 | 2^52674+1, 3932993+1
    rw [show (2:ℕ) ^ 52674 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 74 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3932993 : 3932993 ∈ P := S2 3932993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3932993 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 3932993 g3932993 (by norm_num)
  · have h6 : m % (2 * 52698) = 52698 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52698) h6  -- d = 52698: 7^2 | 1791733+1
    rw [show (2:ℕ) ^ 52698 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 98 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 7 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1791733 : 1791733 ∈ P := S2 1791733 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1791733 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1791733 g1791733 (by norm_num)
  · have h6 : m % (2 * 52818) = 52818 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52818) h6  -- d = 52818: 13 | 2^52818+1, 120041+1
    rw [show (2:ℕ) ^ 52818 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 18 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2640901 : 2640901 ∈ P := S2 2640901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2640901 (by norm_num))
    have g120041 : 120041 ∈ P := S1 120041 (by norm_num) (by norm_num) (hnz (by norm_num)) 2640901 g2640901 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 120041 g120041 (by norm_num)
  · have h6 : m % (2 * 52842) = 52842 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52842) h6  -- d = 52842: 5 | 2^52842+1, 211369+1
    rw [show (2:ℕ) ^ 52842 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 42 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g211369 : 211369 ∈ P := S2 211369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211369 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 211369 g211369 (by norm_num)
  · have h6 : m % (2 * 52914) = 52914 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52914) h6  -- d = 52914: 5 | 2^52914+1, 105829+1
    rw [show (2:ℕ) ^ 52914 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 114 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g105829 : 105829 ∈ P := S2 105829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 105829 g105829 (by norm_num)
  · have h6 : m % (2 * 52926) = 52926 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 52926) h6  -- d = 52926: 7 | 13+1, 37895017+1
    rw [show (2:ℕ) ^ 52926 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 126 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 8 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g37895017 : 37895017 ∈ P := S2 37895017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37895017 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 37895017 g37895017 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53022) = 53022 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53022) h6  -- d = 53022: 5 | 2^53022+1, 2332969+1
    rw [show (2:ℕ) ^ 53022 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 22 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4665937 : 4665937 ∈ P := S2 4665937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4665937 (by norm_num))
    have g2332969 : 2332969 ∈ P := S1 2332969 (by norm_num) (by norm_num) (hnz (by norm_num)) 4665937 g4665937 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 2332969 g2332969 (by norm_num)
  · have h6 : m % (2 * 53034) = 53034 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53034) h6  -- d = 53034: 7 | 13+1, 2545633+1
    rw [show (2:ℕ) ^ 53034 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 34 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2545633 : 2545633 ∈ P := S2 2545633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2545633 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2545633 g2545633 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53094) = 53094 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53094) h6  -- d = 53094: 5 | 2^53094+1, 106189+1
    rw [show (2:ℕ) ^ 53094 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 94 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g106189 : 106189 ∈ P := S2 106189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 106189 g106189 (by norm_num)
  · have h6 : m % (2 * 53178) = 53178 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53178) h6  -- d = 53178: 7 | 13+1, 106357+1
    rw [show (2:ℕ) ^ 53178 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 178 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 9 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g106357 : 106357 ∈ P := S2 106357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 106357 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 106357 g106357 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53202) = 53202 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53202) h6  -- d = 53202: 7 | 13+1, 4043353+1
    rw [show (2:ℕ) ^ 53202 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 2 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4043353 : 4043353 ∈ P := S2 4043353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4043353 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4043353 g4043353 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53322) = 53322 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53322) h6  -- d = 53322: 13 | 2^53322+1, 142193+1
    rw [show (2:ℕ) ^ 53322 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 122 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g142193 : 142193 ∈ P := S2 142193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142193 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 142193 g142193 (by norm_num)
  · have h6 : m % (2 * 53358) = 53358 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53358) h6  -- d = 53358: 7^2 | 35573+1
    rw [show (2:ℕ) ^ 53358 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 158 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 10 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g35573 : 35573 ∈ P := S2 35573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35573 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 35573 g35573 (by norm_num)
  · have h6 : m % (2 * 53538) = 53538 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53538) h6  -- d = 53538: 5 | 2^53538+1, 19+1
    rw [show (2:ℕ) ^ 53538 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 138 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g107077 : 107077 ∈ P := S2 107077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107077 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 107077 g107077 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 19 g19 (by norm_num)
  · have h6 : m % (2 * 53574) = 53574 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53574) h6  -- d = 53574: 7 | 13+1, 214297+1
    rw [show (2:ℕ) ^ 53574 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 174 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g214297 : 214297 ∈ P := S2 214297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214297 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 214297 g214297 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53598) = 53598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53598) h6  -- d = 53598: 7 | 13+1, 107197+1
    rw [show (2:ℕ) ^ 53598 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 198 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 11 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g107197 : 107197 ∈ P := S2 107197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 107197 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 107197 g107197 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53646) = 53646 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53646) h6  -- d = 53646: 53^2 | 15342757+1
    rw [show (2:ℕ) ^ 53646 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 46 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15342757 : 15342757 ∈ P := S2 15342757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15342757 (by norm_num))
    exact S6 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 15342757 g15342757 (by norm_num)
  · have h6 : m % (2 * 53706) = 53706 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53706) h6  -- d = 53706: 13 | 2^53706+1, 4618717+1
    rw [show (2:ℕ) ^ 53706 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 106 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4618717 : 4618717 ∈ P := S2 4618717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4618717 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 4618717 g4618717 (by norm_num)
  · have h6 : m % (2 * 53778) = 53778 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53778) h6  -- d = 53778: 5 | 2^53778+1, 1459+1
    rw [show (2:ℕ) ^ 53778 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 178 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 12 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g32804581 : 32804581 ∈ P := S2 32804581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32804581 (by norm_num))
    have g2917 : 2917 ∈ P := S1 2917 (by norm_num) (by norm_num) (hnz (by norm_num)) 32804581 g32804581 (by norm_num)
    have g1459 : 1459 ∈ P := S1 1459 (by norm_num) (by norm_num) (hnz (by norm_num)) 2917 g2917 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1459 g1459 (by norm_num)
  · have h6 : m % (2 * 53814) = 53814 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53814) h6  -- d = 53814: 7^2 | 430513+1
    rw [show (2:ℕ) ^ 53814 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 14 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g430513 : 430513 ∈ P := S2 430513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 430513 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 430513 g430513 (by norm_num)
  · have h6 : m % (2 * 53826) = 53826 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53826) h6  -- d = 53826: 7 | 13+1, 251+1
    rw [show (2:ℕ) ^ 53826 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 26 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g20023273 : 20023273 ∈ P := S2 20023273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20023273 (by norm_num))
    have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 20023273 g20023273 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 251 g251 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 53994) = 53994 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 53994) h6  -- d = 53994: 13^2 | 71993+1
    rw [show (2:ℕ) ^ 53994 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 194 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 13 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g71993 : 71993 ∈ P := S2 71993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71993 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 71993 g71993 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 54006) = 54006 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54006) h6  -- d = 54006: 5 | 2^54006+1, 1019+1
    rw [show (2:ℕ) ^ 54006 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 6 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108013 : 108013 ∈ P := S2 108013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108013 (by norm_num))
    have g1019 : 1019 ∈ P := S1 1019 (by norm_num) (by norm_num) (hnz (by norm_num)) 108013 g108013 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 1019 g1019 (by norm_num)
  · have h6 : m % (2 * 54042) = 54042 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54042) h6  -- d = 54042: 5 | 2^54042+1, 167039+1
    rw [show (2:ℕ) ^ 54042 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 42 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3674857 : 3674857 ∈ P := S2 3674857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3674857 (by norm_num))
    have g167039 : 167039 ∈ P := S1 167039 (by norm_num) (by norm_num) (hnz (by norm_num)) 3674857 g3674857 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 167039 g167039 (by norm_num)
  · have h6 : m % (2 * 54066) = 54066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54066) h6  -- d = 54066: 5 | 2^54066+1, 72089+1
    rw [show (2:ℕ) ^ 54066 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 66 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g72089 : 72089 ∈ P := S2 72089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 72089 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 72089 g72089 (by norm_num)
  · have h6 : m % (2 * 54078) = 54078 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54078) h6  -- d = 54078: 5 | 2^54078+1, 5191489+1
    rw [show (2:ℕ) ^ 54078 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 78 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 14 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5191489 : 5191489 ∈ P := S2 5191489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5191489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 5191489 g5191489 (by norm_num)
  · have h6 : m % (2 * 54258) = 54258 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54258) h6  -- d = 54258: 108517 | 2^54258+1, 217033+1
    rw [show (2:ℕ) ^ 54258 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 58 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g217033 : 217033 ∈ P := S2 217033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 217033 (by norm_num))
    exact S4 108517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108517 (by norm_num)) 217033 g217033 (by norm_num)
  · have h6 : m % (2 * 54294) = 54294 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54294) h6  -- d = 54294: 547 | 3^7+1, 24432301+1
    rw [show (2:ℕ) ^ 54294 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 94 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g24432301 : 24432301 ∈ P := S2 24432301 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24432301 (by norm_num))
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 24432301 g24432301 (by norm_num)
  · have h6 : m % (2 * 54354) = 54354 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54354) h6  -- d = 54354: 5 | 2^54354+1, 108709+1
    rw [show (2:ℕ) ^ 54354 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 154 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 15 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g108709 : 108709 ∈ P := S2 108709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108709 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 108709 g108709 (by norm_num)
  · have h6 : m % (2 * 54402) = 54402 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54402) h6  -- d = 54402: 5 | 2^54402+1, 36269+1
    rw [show (2:ℕ) ^ 54402 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 2 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36269 : 36269 ∈ P := S2 36269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 36269 g36269 (by norm_num)
  · have h6 : m % (2 * 54546) = 54546 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54546) h6  -- d = 54546: 11 | 131+1, 22901+1
    rw [show (2:ℕ) ^ 54546 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 146 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 16 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6000061 : 6000061 ∈ P := S2 6000061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6000061 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 6000061 g6000061 (by norm_num)
    have g22901 : 22901 ∈ P := S1 22901 (by norm_num) (by norm_num) (hnz (by norm_num)) 6000061 g6000061 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 131 g131 22901 g22901 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 54654) = 54654 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54654) h6  -- d = 54654: 7^2 | 18035821+1
    rw [show (2:ℕ) ^ 54654 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 54 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18035821 : 18035821 ∈ P := S2 18035821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18035821 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 18035821 g18035821 (by norm_num)
  · have h6 : m % (2 * 54762) = 54762 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54762) h6  -- d = 54762: 13 | 2^54762+1, 571+1
    rw [show (2:ℕ) ^ 54762 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 162 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12741293 : 12741293 ∈ P := S2 12741293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12741293 (by norm_num))
    have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 12741293 g12741293 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 571 g571 (by norm_num)
  · have h6 : m % (2 * 54798) = 54798 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54798) h6  -- d = 54798: 5^2 | 54799+1
    rw [show (2:ℕ) ^ 54798 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 198 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 17 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g109597 : 109597 ∈ P := S2 109597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109597 (by norm_num))
    have g54799 : 54799 ∈ P := S1 54799 (by norm_num) (by norm_num) (hnz (by norm_num)) 109597 g109597 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 54799 g54799 (by norm_num)
  · have h6 : m % (2 * 54822) = 54822 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54822) h6  -- d = 54822: 5 | 2^54822+1, 59+1
    rw [show (2:ℕ) ^ 54822 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 22 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9283193 : 9283193 ∈ P := S2 9283193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9283193 (by norm_num))
    have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 9283193 g9283193 (by norm_num)
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have h6 : m % (2 * 54906) = 54906 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54906) h6  -- d = 54906: 7 | 13+1, 695477+1
    rw [show (2:ℕ) ^ 54906 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 106 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g695477 : 695477 ∈ P := S2 695477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 695477 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 695477 g695477 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 54942) = 54942 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54942) h6  -- d = 54942: 5 | 2^54942+1, 36629+1
    rw [show (2:ℕ) ^ 54942 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 142 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36629 : 36629 ∈ P := S2 36629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36629 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 36629 g36629 (by norm_num)
  · have h6 : m % (2 * 54966) = 54966 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 54966) h6  -- d = 54966: 5 | 2^54966+1, 439729+1
    rw [show (2:ℕ) ^ 54966 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 166 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 18 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g439729 : 439729 ∈ P := S2 439729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 439729 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 439729 g439729 (by norm_num)
  · have h6 : m % (2 * 55038) = 55038 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55038) h6  -- d = 55038: 5 | 2^55038+1, 59+1
    rw [show (2:ℕ) ^ 55038 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 38 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g733841 : 733841 ∈ P := S2 733841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 733841 (by norm_num))
    have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 733841 g733841 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 59 g59 (by norm_num)
  · have h6 : m % (2 * 55086) = 55086 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55086) h6  -- d = 55086: 137 | 547+1, 821+1
    rw [show (2:ℕ) ^ 55086 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 86 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g4406881 : 4406881 ∈ P := S2 4406881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4406881 (by norm_num))
    have g2203441 : 2203441 ∈ P := S1 2203441 (by norm_num) (by norm_num) (hnz (by norm_num)) 4406881 g4406881 (by norm_num)
    have g18061 : 18061 ∈ P := S1 18061 (by norm_num) (by norm_num) (hnz (by norm_num)) 2203441 g2203441 (by norm_num)
    have g821 : 821 ∈ P := S1 821 (by norm_num) (by norm_num) (hnz (by norm_num)) 18061 g18061 (by norm_num)
    exact absurd (S3 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 821 g821 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 55122) = 55122 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55122) h6  -- d = 55122: 5^2 | 36749+1
    rw [show (2:ℕ) ^ 55122 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 122 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 19 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g36749 : 36749 ∈ P := S2 36749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36749 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 36749 g36749 (by norm_num)
  · have h6 : m % (2 * 55218) = 55218 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55218) h6  -- d = 55218: 110437 | 2^55218+1, 220873+1
    rw [show (2:ℕ) ^ 55218 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 18 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g220873 : 220873 ∈ P := S2 220873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220873 (by norm_num))
    exact S4 110437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 110437 (by norm_num)) 220873 g220873 (by norm_num)
  · have h6 : m % (2 * 55254) = 55254 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55254) h6  -- d = 55254: 5 | 2^55254+1, 39893389+1
    rw [show (2:ℕ) ^ 55254 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 54 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 20 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g39893389 : 39893389 ∈ P := S2 39893389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39893389 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 39893389 g39893389 (by norm_num)
  · have h6 : m % (2 * 55434) = 55434 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55434) h6  -- d = 55434: 13 | 2^55434+1, 3547777+1
    rw [show (2:ℕ) ^ 55434 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 21 * 2 ^ 34 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 21 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3547777 : 3547777 ∈ P := S2 3547777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3547777 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 3547777 g3547777 (by norm_num)
  · have h6 : m % (2 * 55446) = 55446 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55446) h6  -- d = 55446: 7 | 13+1, 41+1
    rw [show (2:ℕ) ^ 55446 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 21 * 2 ^ 46 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 21 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g40586473 : 40586473 ∈ P := S2 40586473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40586473 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 40586473 g40586473 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 55662) = 55662 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55662) h6  -- d = 55662: 23 | 2504791+1, 137+1
    rw [show (2:ℕ) ^ 55662 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 62 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5009581 : 5009581 ∈ P := S2 5009581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5009581 (by norm_num))
    have g2504791 : 2504791 ∈ P := S1 2504791 (by norm_num) (by norm_num) (hnz (by norm_num)) 5009581 g5009581 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 2504791 g2504791 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 55686) = 55686 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55686) h6  -- d = 55686: 13 | 2^55686+1, 233+1
    rw [show (2:ℕ) ^ 55686 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 86 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g111373 : 111373 ∈ P := S2 111373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111373 (by norm_num))
    have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 111373 g111373 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 233 g233 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c16 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 55698) = 55698 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55698) h6  -- d = 55698: 13 | 2^55698+1, 1871+1
    rw [show (2:ℕ) ^ 55698 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 98 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g482717 : 482717 ∈ P := S2 482717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 482717 (by norm_num))
    have g1871 : 1871 ∈ P := S1 1871 (by norm_num) (by norm_num) (hnz (by norm_num)) 482717 g482717 (by norm_num)
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1871 g1871 (by norm_num)
  · have h6 : m % (2 * 55758) = 55758 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55758) h6  -- d = 55758: 5^2 | 334549+1
    rw [show (2:ℕ) ^ 55758 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 158 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 22 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g334549 : 334549 ∈ P := S2 334549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 334549 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 334549 g334549 (by norm_num)
  · have h6 : m % (2 * 55866) = 55866 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55866) h6  -- d = 55866: 5 | 2^55866+1, 74489+1
    rw [show (2:ℕ) ^ 55866 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 66 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g74489 : 74489 ∈ P := S2 74489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74489 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 74489 g74489 (by norm_num)
  · have h6 : m % (2 * 55914) = 55914 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55914) h6  -- d = 55914: 5 | 2^55914+1, 111829+1
    rw [show (2:ℕ) ^ 55914 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 114 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g111829 : 111829 ∈ P := S2 111829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 111829 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 111829 g111829 (by norm_num)
  · have h6 : m % (2 * 55938) = 55938 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 55938) h6  -- d = 55938: 7 | 13+1, 4586917+1
    rw [show (2:ℕ) ^ 55938 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 138 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 23 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g4586917 : 4586917 ∈ P := S2 4586917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4586917 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4586917 g4586917 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 56022) = 56022 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56022) h6  -- d = 56022: 7 | 13+1, 36750433+1
    rw [show (2:ℕ) ^ 56022 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 22 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g36750433 : 36750433 ∈ P := S2 36750433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36750433 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 36750433 g36750433 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 56046) = 56046 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56046) h6  -- d = 56046: 5^2 | 17599+1
    rw [show (2:ℕ) ^ 56046 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 46 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2428661 : 2428661 ∈ P := S2 2428661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2428661 (by norm_num))
    have g17599 : 17599 ∈ P := S1 17599 (by norm_num) (by norm_num) (hnz (by norm_num)) 2428661 g2428661 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17599 g17599 (by norm_num)
  · have h6 : m % (2 * 56058) = 56058 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56058) h6  -- d = 56058: 7^2 | 587+1
    rw [show (2:ℕ) ^ 56058 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 58 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g224233 : 224233 ∈ P := S2 224233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 224233 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 224233 g224233 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have h6 : m % (2 * 56094) = 56094 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56094) h6  -- d = 56094: 5^2 | 3290849+1
    rw [show (2:ℕ) ^ 56094 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 94 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 24 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3290849 : 3290849 ∈ P := S2 3290849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3290849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3290849 g3290849 (by norm_num)
  · have h6 : m % (2 * 56262) = 56262 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56262) h6  -- d = 56262: 5 | 2^56262+1, 29+1
    rw [show (2:ℕ) ^ 56262 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 62 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1575337 : 1575337 ∈ P := S2 1575337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1575337 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1575337 g1575337 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 29 g29 (by norm_num)
  · have h6 : m % (2 * 56346) = 56346 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56346) h6  -- d = 56346: 5^2 | 262949+1
    rw [show (2:ℕ) ^ 56346 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 146 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g262949 : 262949 ∈ P := S2 262949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 262949 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 262949 g262949 (by norm_num)
  · have h6 : m % (2 * 56382) = 56382 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56382) h6  -- d = 56382: 5 | 2^56382+1, 37589+1
    rw [show (2:ℕ) ^ 56382 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 182 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 25 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g37589 : 37589 ∈ P := S2 37589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37589 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 37589 g37589 (by norm_num)
  · have h6 : m % (2 * 56478) = 56478 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56478) h6  -- d = 56478: 7 | 13+1, 21687553+1
    rw [show (2:ℕ) ^ 56478 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 78 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g21687553 : 21687553 ∈ P := S2 21687553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21687553 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 21687553 g21687553 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 56526) = 56526 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56526) h6  -- d = 56526: 5 | 2^56526+1, 79+1
    rw [show (2:ℕ) ^ 56526 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 126 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g23740921 : 23740921 ∈ P := S2 23740921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23740921 (by norm_num))
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 23740921 g23740921 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 79 g79 (by norm_num)
  · have h6 : m % (2 * 56586) = 56586 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56586) h6  -- d = 56586: 7 | 13+1, 188621+1
    rw [show (2:ℕ) ^ 56586 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 186 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g188621 : 188621 ∈ P := S2 188621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 188621 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 188621 g188621 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 56598) = 56598 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56598) h6  -- d = 56598: 13 | 2^56598+1, 18790537+1
    rw [show (2:ℕ) ^ 56598 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 198 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 26 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g18790537 : 18790537 ∈ P := S2 18790537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18790537 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 18790537 g18790537 (by norm_num)
  · have h6 : m % (2 * 56634) = 56634 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56634) h6  -- d = 56634: 7 | 13+1, 1021+1
    rw [show (2:ℕ) ^ 56634 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 34 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g12912553 : 12912553 ∈ P := S2 12912553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12912553 (by norm_num))
    have g12251 : 12251 ∈ P := S1 12251 (by norm_num) (by norm_num) (hnz (by norm_num)) 12912553 g12912553 (by norm_num)
    have g1021 : 1021 ∈ P := S1 1021 (by norm_num) (by norm_num) (hnz (by norm_num)) 12251 g12251 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1021 g1021 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 56766) = 56766 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56766) h6  -- d = 56766: 41^2 | 1475917+1
    rw [show (2:ℕ) ^ 56766 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 166 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1475917 : 1475917 ∈ P := S2 1475917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1475917 (by norm_num))
    exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1475917 g1475917 (by norm_num)
  · have h6 : m % (2 * 56778) = 56778 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56778) h6  -- d = 56778: 113557 | 2^56778+1, 227113+1
    rw [show (2:ℕ) ^ 56778 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 178 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 27 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g227113 : 227113 ∈ P := S2 227113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 227113 (by norm_num))
    exact S4 113557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113557 (by norm_num)) 227113 g227113 (by norm_num)
  · have h6 : m % (2 * 56802) = 56802 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56802) h6  -- d = 56802: 5^2 | 12723649+1
    rw [show (2:ℕ) ^ 56802 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 2 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g12723649 : 12723649 ∈ P := S2 12723649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12723649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12723649 g12723649 (by norm_num)
  · have h6 : m % (2 * 56874) = 56874 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56874) h6  -- d = 56874: 5^2 | 113749+1
    rw [show (2:ℕ) ^ 56874 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 74 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g113749 : 113749 ∈ P := S2 113749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 113749 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 113749 g113749 (by norm_num)
  · have h6 : m % (2 * 56946) = 56946 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 56946) h6  -- d = 56946: 5 | 2^56946+1, 3872329+1
    rw [show (2:ℕ) ^ 56946 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 146 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 28 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3872329 : 3872329 ∈ P := S2 3872329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3872329 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 3872329 g3872329 (by norm_num)
  · have h6 : m % (2 * 57066) = 57066 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57066) h6  -- d = 57066: 5 | 2^57066+1, 389+1
    rw [show (2:ℕ) ^ 57066 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 66 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g380441 : 380441 ∈ P := S2 380441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 380441 (by norm_num))
    have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 380441 g380441 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 389 g389 (by norm_num)
  · have h6 : m % (2 * 57126) = 57126 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57126) h6  -- d = 57126: 7 | 13+1, 5712601+1
    rw [show (2:ℕ) ^ 57126 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 126 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g5712601 : 5712601 ∈ P := S2 5712601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5712601 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 5712601 g5712601 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57198) = 57198 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57198) h6  -- d = 57198: 5 | 2^57198+1, 9494869+1
    rw [show (2:ℕ) ^ 57198 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 198 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 29 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g9494869 : 9494869 ∈ P := S2 9494869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9494869 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 9494869 g9494869 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem x91_c17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ), m % 12 = 6 → m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h12 h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h6 : m % (2 * 57234) = 57234 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57234) h6  -- d = 57234: 7 | 13+1, 21176581+1
    rw [show (2:ℕ) ^ 57234 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 34 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g21176581 : 21176581 ∈ P := S2 21176581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21176581 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 21176581 g21176581 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57282) = 57282 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57282) h6  -- d = 57282: 5 | 2^57282+1, 38189+1
    rw [show (2:ℕ) ^ 57282 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 82 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38189 : 38189 ∈ P := S2 38189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38189 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 38189 g38189 (by norm_num)
  · have h6 : m % (2 * 57306) = 57306 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57306) h6  -- d = 57306: 3^8 | (2^57306+1) prod (p+1), p in {5, 4546277, 17, 3371, 11, 22961}
    rw [show (2:ℕ) ^ 57306 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 106 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 30 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num))
    have g4546277 : 4546277 ∈ P := S2 4546277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4546277 (by norm_num))
    have g114613 : 114613 ∈ P := S2 114613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114613 (by norm_num))
    have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 114613 g114613 (by norm_num)
    have g3371 : 3371 ∈ P := S1 3371 (by norm_num) (by norm_num) (hnz (by norm_num)) 114613 g114613 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4546277 g4546277 (by norm_num)
    have g22961 : 22961 ∈ P := S1 22961 (by norm_num) (by norm_num) (hnz (by norm_num)) 4546277 g4546277 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b2 := bud_cons b1 g4546277 (by simp) (by norm_num : 3 ^ 2 ∣ 4546277 + 1)
    have b3 := bud_cons b2 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b4 := bud_cons b3 g3371 (by simp) (by norm_num : 3 ^ 1 ∣ 3371 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b6 := bud_cons b5 g22961 (by simp) (by norm_num : 3 ^ 1 ∣ 22961 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have h6 : m % (2 * 57522) = 57522 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57522) h6  -- d = 57522: 7 | 13+1, 6404117+1
    rw [show (2:ℕ) ^ 57522 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 122 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 31 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g6404117 : 6404117 ∈ P := S2 6404117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6404117 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6404117 g6404117 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57606) = 57606 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57606) h6  -- d = 57606: 7 | 13+1, 17973073+1
    rw [show (2:ℕ) ^ 57606 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 6 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g17973073 : 17973073 ∈ P := S2 17973073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17973073 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 17973073 g17973073 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57678) = 57678 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57678) h6  -- d = 57678: 13 | 2^57678+1, 38453+1
    rw [show (2:ℕ) ^ 57678 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 78 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38453 : 38453 ∈ P := S2 38453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38453 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 38453 g38453 (by norm_num)
  · have h6 : m % (2 * 57714) = 57714 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57714) h6  -- d = 57714: 5 | 2^57714+1, 115429+1
    rw [show (2:ℕ) ^ 57714 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 114 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g115429 : 115429 ∈ P := S2 115429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115429 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 115429 g115429 (by norm_num)
  · have h6 : m % (2 * 57738) = 57738 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57738) h6  -- d = 57738: 5 | 2^57738+1, 923809+1
    rw [show (2:ℕ) ^ 57738 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 138 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g923809 : 923809 ∈ P := S2 923809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 923809 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 923809 g923809 (by norm_num)
  · have h6 : m % (2 * 57774) = 57774 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57774) h6  -- d = 57774: 13 | 2^57774+1, 192581+1
    rw [show (2:ℕ) ^ 57774 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 174 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g192581 : 192581 ∈ P := S2 192581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 192581 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 192581 g192581 (by norm_num)
  · have h6 : m % (2 * 57786) = 57786 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57786) h6  -- d = 57786: 31 | 1733581+1, 27961+1
    rw [show (2:ℕ) ^ 57786 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 186 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 32 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1733581 : 1733581 ∈ P := S2 1733581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1733581 (by norm_num))
    have g27961 : 27961 ∈ P := S1 27961 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733581 g1733581 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 1733581 g1733581 27961 g27961 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57858) = 57858 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57858) h6  -- d = 57858: 7 | 13+1, 2121461+1
    rw [show (2:ℕ) ^ 57858 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 58 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g2121461 : 2121461 ∈ P := S2 2121461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2121461 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2121461 g2121461 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57894) = 57894 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57894) h6  -- d = 57894: 7 | 13+1, 181+1
    rw [show (2:ℕ) ^ 57894 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 94 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g810517 : 810517 ∈ P := S2 810517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 810517 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 810517 g810517 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 57966) = 57966 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 57966) h6  -- d = 57966: 7^2 | 115933+1
    rw [show (2:ℕ) ^ 57966 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 166 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 33 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g115933 : 115933 ∈ P := S2 115933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115933 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 115933 g115933 (by norm_num)
  · have h6 : m % (2 * 58074) = 58074 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58074) h6  -- d = 58074: 5 | 2^58074+1, 739+1
    rw [show (2:ℕ) ^ 58074 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 74 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7549621 : 7549621 ∈ P := S2 7549621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7549621 (by norm_num))
    have g3774811 : 3774811 ∈ P := S1 3774811 (by norm_num) (by norm_num) (hnz (by norm_num)) 7549621 g7549621 (by norm_num)
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 3774811 g3774811 (by norm_num)
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 739 g739 (by norm_num)
  · have h6 : m % (2 * 58134) = 58134 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58134) h6  -- d = 58134: 5 | 2^58134+1, 116269+1
    rw [show (2:ℕ) ^ 58134 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 134 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 34 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g116269 : 116269 ∈ P := S2 116269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 116269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 116269 g116269 (by norm_num)
  · have h6 : m % (2 * 58314) = 58314 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58314) h6  -- d = 58314: 5 | 2^58314+1, 15278269+1
    rw [show (2:ℕ) ^ 58314 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 114 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g15278269 : 15278269 ∈ P := S2 15278269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15278269 (by norm_num))
    exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5 (by norm_num)) 15278269 g15278269 (by norm_num)
  · have h6 : m % (2 * 58326) = 58326 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58326) h6  -- d = 58326: 13 | 2^58326+1, 2449693+1
    rw [show (2:ℕ) ^ 58326 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 126 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2449693 : 2449693 ∈ P := S2 2449693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2449693 (by norm_num))
    exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 2449693 g2449693 (by norm_num)
  · have h6 : m % (2 * 58398) = 58398 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58398) h6  -- d = 58398: 7 | 13+1, 38933+1
    rw [show (2:ℕ) ^ 58398 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 198 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 35 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g38933 : 38933 ∈ P := S2 38933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38933 (by norm_num))
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 38933 g38933 (by norm_num) (by norm_num)) (by norm_num)
  · have h6 : m % (2 * 58434) = 58434 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58434) h6  -- d = 58434: 11^2 | 3155437+1
    rw [show (2:ℕ) ^ 58434 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 34 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3155437 : 3155437 ∈ P := S2 3155437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3155437 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3155437 g3155437 (by norm_num)
  · have h6 : m % (2 * 58458) = 58458 := x91_six h12 h (by norm_num)
    have hd := two_pow_add_one_dvd_of_odd_mul (d := 58458) h6  -- d = 58458: 7 | 13+1, 181+1
    rw [show (2:ℕ) ^ 58458 = ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 58 by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ ((2 ^ 200) ^ 256) ^ 1 * (2 ^ 200) ^ 36 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
    have g38114617 : 38114617 ∈ P := S2 38114617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38114617 (by norm_num))
    have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 38114617 g38114617 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 181 g181 (by norm_num) (by norm_num)) (by norm_num)

theorem x91_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ)), m % 12 = 6 → m % (2 * d) ≠ d := by
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with ((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact x91_c0 hP h3P E d h
  · exact x91_c1 hP h3P E d h
  · exact x91_c2 hP h3P E d h
  · exact x91_c3 hP h3P E d h
  · exact x91_c4 hP h3P E d h
  · exact x91_c5 hP h3P E d h
  · exact x91_c6 hP h3P E d h
  · exact x91_c7 hP h3P E d h
  · exact x91_c8 hP h3P E d h
  · exact x91_c9 hP h3P E d h
  · exact x91_c10 hP h3P E d h
  · exact x91_c11 hP h3P E d h
  · exact x91_c12 hP h3P E d h
  · exact x91_c13 hP h3P E d h
  · exact x91_c14 hP h3P E d h
  · exact x91_c15 hP h3P E d h
  · exact x91_c16 hP h3P E d h
  · exact x91_c17 hP h3P E d h

-- Section 2. Helper lemmas and the kernel computation for the survivor form.
theorem x91_cov {S S0 DL : List ℕ} {X0 lo len : ℕ}
    (h : (List.range' lo len).all (fun k => k % 2 == 0 || k % 3 == 0 || S.elem k ||
      (decide (k ≤ X0) && !(S0.elem k)) || DL.any (fun d => k % (d / 2) == 0)) = true) :
    ∀ k, lo ≤ k → k < lo + len → k % 2 = 1 → k % 3 ≠ 0 → k ∉ S →
      (k ≤ X0 ∧ k ∉ S0) ∨ ∃ d ∈ DL, k % (d / 2) = 0 := by
  intro k h1 h2 hodd h3 hS
  have hk := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.elem_eq_mem,
    decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true] at hk
  rcases hk with (((h0 | h0) | h0) | h0) | h0
  · omega
  · omega
  · exact absurd h0 hS
  · exact Or.inl h0
  · exact Or.inr h0

-- If a is an odd multiple of 2k and j divides k with 2j = d, then a is an odd multiple of d.
theorem x91_tr {a k d : ℕ} (hdm : d % 4 = 2) (hdk : k % (d / 2) = 0) (hodd : k % 2 = 1)
    (hc : a % (4 * k) = 2 * k) : a % (2 * d) = d := by
  obtain ⟨j, hdj, hjo⟩ : ∃ j, d = 2 * j ∧ j % 2 = 1 := ⟨d / 2, by omega, by omega⟩
  subst hdj
  rw [show 2 * j / 2 = j by omega] at hdk
  obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hdk
  have he : e % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hodd)).2
  obtain ⟨s, rfl⟩ : ∃ s, e = 2 * s + 1 := ⟨e / 2, by omega⟩
  have h1 := Nat.div_add_mod a (4 * (j * (2 * s + 1)))
  rw [hc] at h1
  have h2 : a = 2 * j + 2 * (2 * j) * ((2 * s + 1) * (a / (4 * (j * (2 * s + 1)))) + s) := by
    nth_rewrite 1 [← h1]; ring
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v0 : (List.range' 1 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v1 : (List.range' 601 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v2 : (List.range' 1201 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v3 : (List.range' 1801 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v4 : (List.range' 2401 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v5 : (List.range' 3001 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v6 : (List.range' 3601 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v7 : (List.range' 4201 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v8 : (List.range' 4801 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v9 : (List.range' 5401 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v10 : (List.range' 6001 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v11 : (List.range' 6601 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v12 : (List.range' 7201 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v13 : (List.range' 7801 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v14 : (List.range' 8401 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v15 : (List.range' 9001 600).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem x91_v16 : (List.range' 9601 148).all (fun k => k % 2 == 0 || k % 3 == 0 || ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ).elem k ||
    (decide (k ≤ 6937) && !(([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ).elem k)) ||
    (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))).any (fun d => k % (d / 2) == 0)) = true := by decide +kernel

-- Section 3. The step.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 h12 hK0 => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have t1 := x91_sieve hP h3P E
  rw [ha] at t1
  have hOL : ∀ d ∈ ([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ), d % 4 = 2 ∧ d / 2 ≤ 6937 ∧ d / 2 ∉ ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ) := by
    decide +kernel
  have hNL : ∀ d ∈ (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ)), d % 4 = 2 := by decide +kernel
  have hD : ∀ d ∈ (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))), d % 4 = 2 ∧ padicValNat 2 n % (2 * d) ≠ d := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨e1, e2, e3⟩ := hOL d hd
      refine ⟨e1, fun hc => hK0 (d / 2) e2 (by omega) e3 ?_⟩
      rw [show 4 * (d / 2) = 2 * d by omega, show 2 * (d / 2) = d by omega]
      exact hc
    · exact ⟨hNL d hd, t1 d hd h12⟩
  have hK : ∀ k, k ≤ 9748 → k % 2 = 1 → k % 3 ≠ 0 → k ∉ ([1, 353, 367, 443, 557, 641, 743, 757, 857, 1061, 1723, 1741, 1901, 2011, 2053, 2087, 2129, 2267, 2699, 2837, 2843, 3041,
      3217, 3257, 3361, 3389, 3613, 3617, 3673, 3677, 3761, 3863, 3947, 4021, 4153, 4229, 4357, 4561, 4597, 4657, 4733, 4861, 5021, 5081,
      5147, 5323, 5399, 5471, 5519, 5641, 5741, 5827, 5939, 6067, 6163, 6199, 6211, 6269, 6287, 6299, 6311, 6353, 6373, 6421, 6469, 6529,
      6551, 6563, 6691, 6733, 6737, 6907, 6961, 7013, 7229, 7529, 7757, 7759, 7877, 7949, 8087, 8089, 8171, 8221, 8291, 8423, 8581, 8707,
      8761, 8831, 8861, 9029, 9041, 9103, 9199, 9221, 9227, 9257, 9371, 9403, 9419, 9437, 9473, 9497, 9677, 9697] : List ℕ) →
      padicValNat 2 n % (4 * k) ≠ 2 * k := by
    intro k hk hodd h3 hS hc
    have hcv : (k ≤ 6937 ∧ k ∉ ([1, 3, 283, 353, 367, 373, 443, 463, 547, 557, 593, 607, 641, 643, 653, 661, 677, 683, 701, 743, 757, 769,
      797, 821, 829, 857, 887, 907, 953, 977, 983, 1021, 1039, 1059, 1061, 1101, 1129, 1193, 1213, 1279, 1291, 1321, 1329, 1373,
      1433, 1447, 1459, 1499, 1523, 1531, 1549, 1553, 1559, 1613, 1657, 1669, 1671, 1721, 1723, 1741, 1759, 1801, 1877, 1901, 1913, 1923,
      1979, 1997, 1999, 2003, 2011, 2053, 2063, 2087, 2113, 2129, 2161, 2179, 2229, 2267, 2271, 2287, 2297, 2357, 2381, 2411, 2477, 2521,
      2543, 2557, 2571, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2971, 3011, 3019, 3041, 3083, 3181,
      3183, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727,
      3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4153, 4157, 4177, 4211, 4229, 4241, 4243, 4283,
      4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4603, 4621, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903,
      4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5169, 5223, 5227, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419,
      5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5703, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6033, 6037, 6067,
      6159, 6163, 6199, 6211, 6217, 6221, 6261, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6387, 6421, 6469, 6529, 6551, 6553,
      6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6801, 6907] : List ℕ)) ∨ ∃ d ∈ (([10, 14, 22, 26, 34, 38, 46, 58, 62, 74, 82, 86, 94, 106, 118, 122, 134, 142, 146, 158, 166, 178,
      194, 202, 206, 214, 218, 226, 254, 262, 274, 278, 298, 302, 314, 326, 334, 346, 358, 362, 382, 386, 394, 398,
      422, 446, 454, 458, 466, 478, 482, 502, 514, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 674, 694,
      698, 718, 758, 766, 778, 794, 802, 818, 838, 842, 862, 866, 878, 898, 914, 922, 934, 958, 974, 982, 998, 1006,
      1018, 1042, 1046, 1082, 1126, 1138, 1142, 1154, 1174, 1198, 1202, 1226, 1234, 1238, 1262, 1294, 1318, 1346, 1382, 1418, 1438, 1454,
      1466, 1478, 1502, 1522, 1546, 1574, 1618, 1622, 1646, 1654, 1678, 1706, 1718, 1726, 1754, 1762, 1766, 1822, 1838, 1858, 1874, 1882,
      1894, 1934, 1942, 1982, 1994, 2018, 2026, 2038, 2062, 2066, 2098, 2102, 2126, 2138, 2174, 2182, 2186, 2194, 2206, 2218, 2234, 2246,
      2302, 2306, 2326, 2342, 2362, 2374, 2402, 2434, 2446, 2458, 2462, 2474, 2498, 2518, 2554, 2566, 2578, 2594, 2602, 2606, 2614, 2638,
      2654, 2722, 2734, 2762, 2798, 2818, 2846, 2854, 2858, 2878, 2902, 2906, 2942, 2962, 2966, 2974, 2978, 2986, 3022, 3086, 3134, 3142,
      3158, 3166, 3194, 3202, 3214, 3218, 3238, 3242, 3254, 3274, 3326, 3334, 3386, 3394, 3398, 3418, 3466, 3494, 3506, 3554, 3566, 3574,
      3578, 3622, 3646, 3662, 3694, 3722, 3734, 3742, 3746, 3758, 3778, 3814, 3862, 3866, 3898] : List ℕ) ++
      (([566, 746, 926, 1094, 1186, 1214, 1286, 1306, 1322, 1354, 1366, 1402, 1538, 1594, 1642, 1658, 1774, 1814, 1906, 1954, 1966, 2042,
      2078, 2258, 2386] : List ℕ) ++
  ([2426, 2558, 2582, 2642, 2746, 2866, 2894, 2918, 2998, 3046, 3062, 3098, 3106, 3118, 3226, 3314, 3338, 3442, 3518, 3602, 3754, 3826,
      3958, 3994, 3998] : List ℕ) ++
  ([4006, 4126, 4226, 4322, 4358, 4574, 4594, 4714, 4762, 4822, 4954, 5042, 5086, 5114, 5182, 5242, 5314, 5318, 5386, 5438, 5498, 5578,
      5594, 5794, 5942] : List ℕ) ++
  ([6022, 6038, 6166, 6362, 6502, 6506, 6542, 6602, 6646, 6746, 6866, 7022, 7066, 7114, 7142, 7342, 7454, 7466, 7594, 7646, 7834, 7838,
      7858, 7978, 8038] : List ℕ) ++
  ([8186, 8198, 8314, 8354, 8422, 8482, 8486, 8566, 8678, 8746, 8842, 8902, 8926, 9034, 9094, 9206, 9242, 9302, 9326, 9578, 9586, 9626,
      9742, 9806, 9914] : List ℕ) ++
  ([9934, 10046, 10154, 10198, 10202, 10454, 10522, 10558, 10606, 10666, 10762, 10786, 10826, 10838, 10874, 10958, 11246, 11294, 11378, 11602, 11626, 11734,
      11806, 11962, 11974] : List ℕ) ++
  ([12022, 12074, 12434, 12442, 12526, 12602, 12646, 13106, 13138, 13162, 13238, 13318, 13378, 13438, 13558, 13562, 13582, 13894, 13898, 13918, 13934, 13942,
      13954, 13966, 13982] : List ℕ) ++
  ([13994, 14002, 14038, 14054, 14078, 14086, 14114, 14138, 14158, 14206, 14218, 14242, 14254, 14258, 14302, 14318, 14354, 14374, 14386, 14414, 14422, 14426,
      14438, 14474, 14486] : List ℕ) ++
  ([14494, 14506, 14566, 14594, 14614, 14618, 14642, 14662, 14666, 14698, 14702, 14738, 14786, 14822, 14834, 14866, 14902, 14914, 14918, 14954, 14962, 14974,
      14978, 14998, 15014] : List ℕ) ++
  ([15034, 15046, 15074, 15082, 15094, 15098, 15118, 15122, 15146, 15154, 15166, 15178, 15182, 15206, 15214, 15242, 15278, 15286, 15298, 15338, 15346, 15362,
      15374, 15382, 15398] : List ℕ) ++
  ([15406, 15434, 15446, 15454, 15482, 15506, 15578, 15586, 15634, 15646, 15658, 15682, 15706, 15734, 15746, 15758, 15766, 15802, 15814, 15838, 15854, 15866,
      15874, 15902, 15926] : List ℕ) ++
  ([15986, 16018, 16022, 16034, 16078, 16106, 16118, 16138, 16162, 16186, 16202, 16222, 16234, 16246, 16294, 16322, 16334, 16358, 16382, 16418, 16438, 16462,
      16466, 16474, 16486] : List ℕ) ++
  ([16526, 16538, 16546, 16574, 16586, 16594, 16622, 16634, 16658, 16706, 16726, 16738, 16754, 16774, 16778, 16838, 16858, 16862, 16886, 16894, 16922, 16934,
      17002, 17026, 17042] : List ℕ) ++
  ([17054, 17074, 17078, 17086, 17126, 17146, 17194, 17198, 17218, 17246, 17254, 17258, 17282, 17294, 17326, 17338, 17354, 17362, 17378, 17386, 17398, 17426,
      17438, 17462, 17474] : List ℕ) ++
  ([17482, 17494, 17506, 17558, 17566, 17606, 17614, 17638, 17642, 17674, 17678, 17698, 17726, 17734, 17774, 17786, 17846, 17858, 17866, 17882, 17902, 17926,
      17938, 17942, 17998] : List ℕ) ++
  ([18002, 18014, 18022, 18026, 18086, 18098, 18118, 18134, 18182, 18218, 18254, 18266, 18274, 18302, 18314, 18322, 18346, 18362, 18374, 18406, 18418, 18478,
      18482, 18554, 18562] : List ℕ) ++
  ([18566, 18586, 18622, 18638, 18646, 18674, 18682, 18686, 18698, 18754, 18782, 18794, 18826, 18842, 18862, 18866, 18878, 18922, 18926, 18934, 18958, 18982,
      19022, 19042, 19066] : List ℕ) ++
  ([19078, 19094, 19102, 19174, 19202, 19226, 19238, 19246, 19258, 19262, 19286, 19298, 19322, 19358, 19378, 19438, 19442, 19466, 19478, 19486] : List ℕ))), k % (d / 2) = 0 := by
      rcases (by omega : k < 601 ∨ (601 ≤ k ∧ k < 1201) ∨ (1201 ≤ k ∧ k < 1801) ∨ (1801 ≤ k ∧ k < 2401) ∨ (2401 ≤ k ∧ k < 3001) ∨ (3001 ≤ k ∧ k < 3601) ∨ (3601 ≤ k ∧ k < 4201) ∨ (4201 ≤ k ∧ k < 4801) ∨ (4801 ≤ k ∧ k < 5401) ∨ (5401 ≤ k ∧ k < 6001) ∨ (6001 ≤ k ∧ k < 6601) ∨ (6601 ≤ k ∧ k < 7201) ∨ (7201 ≤ k ∧ k < 7801) ∨ (7801 ≤ k ∧ k < 8401) ∨ (8401 ≤ k ∧ k < 9001) ∨ (9001 ≤ k ∧ k < 9601) ∨ 9601 ≤ k) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact x91_cov x91_v0 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v1 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v2 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v3 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v4 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v5 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v6 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v7 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v8 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v9 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v10 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v11 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v12 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v13 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v14 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v15 k (by omega) (by omega) hodd h3 hS
      · exact x91_cov x91_v16 k (by omega) (by omega) hodd h3 hS
    rcases hcv with hcv | ⟨d, hd, hdk⟩
    · exact hK0 k hcv.1 hodd hcv.2 hc
    · exact (hD d hd).2 (x91_tr (hD d hd).1 hdk hodd hc)
  by_cases hc : padicValNat 2 n % 1412 = 706
  · exact (h1 n h hiff he b2 b3 b4 h12 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 h12 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
