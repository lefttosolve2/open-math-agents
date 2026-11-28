import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 (5 is the only repeated odd prime,
-- 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, a >= 128, no prime 7..420 divides a, 15, 25, 27 do
-- not divide a, no prime of the parent's list 421..1013 divides a, and 3 or 5 divides a) by which of 3 and 5
-- divides a (not both, as 15 does not divide a), extending the prime sieve in each case.
-- Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p;
-- 1 + 5^4 = 2 * 313 forces the simple primes 313, 157, 79.  For a = 2 mod 4 and odd d dividing a, a is an odd
-- multiple of 2d, so 2^(2d) + 1 divides 2^a + 1 (mod_of_dvd_two_mod_four, tpd: shared lemmas of the parents).
-- If 3 | a then 2^6 + 1 = 5 * 13 forces 13 and then 7 (13 + 1 = 2 * 7), and q | a gives 2^(6q) + 1 | 2^a + 1.
-- If 5 | a then 2^10 + 1 = 5^2 * 41 forces 41 and then 3 and 7 (41 + 1 = 2 * 3 * 7), and q | a gives
-- 2^(10q) + 1 | 2^a + 1.
--
-- PROVED BELOW, no hypothesis needed:
--   s54x3: if 3 | a, no prime q of the H1 list divides a: the parent's excepted primes 601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009
--     and 166 primes from 1019 to 2333, i.e. every prime in 1014..2333 except 1061, 1433, 1723, 1741, 1901, 2053, 2087, 2129, 2267.
--   s54x5: if 5 | a, no prime q of the H2 list divides a: the parent's excepted primes 601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009
--     and 166 primes from 1019 to 2381, i.e. every prime in 1014..2381 except
--     1193, 1213, 1321, 1447, 1459, 1499, 1553, 1669, 1741, 1801, 1901, 2053, 2113, 2129, 2161, 2179, 2287.
--   Each q has a lemma k54_<q> (chain from the primes of 2^(2q) + 1, valid in both cases) or k54x3_<q> /
--   k54x5_<q> (chain from the primes of 2^(6q) + 1 resp. 2^(10q) + 1 with the forced primes above).  The chains
--   start at the primes below 4.3 * 10^7 of 2^D + 1 (found by trial division, re-checked by divisibility in Lean);
--   odd primes other than 5 of p + 1 for a simple p are simple again; each chain ends in
--   a prime with two sources (108), a prime dividing both 2^D+1 and some p+1 (9), a square dividing some p+1 (102).
--   All primes used are below 4.3 * 10^7 (norm_num checks them).  The comment on each lemma names the contradiction.
--
-- H1 (OPEN): as the parent, 3 divides a, and no prime of the new list divides a.
-- H2 (OPEN): as the parent, 5 divides a, and no prime of the new list divides a.
-- Each keeps all parent conditions. No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- H1: the parent family, 3 divides a, with the new sieve for this case.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n →
    (∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2113, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family, 5 divides a, with the new sieve for this case.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n) →
    5 ∣ padicValNat 2 n →
    (∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1523, 1531, 1543, 1549, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

-- 2^1202 + 1: 3 | 11+1 and 3 | 41+1.
theorem k54_601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1202 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1202 = (2 ^ 200) ^ 6 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7213 : 7213 ∈ P := S2 7213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7213 (by norm_num))
  have g3607 : 3607 ∈ P := S1 3607 (by norm_num) (by norm_num) (hnz (by norm_num)) 7213 g7213 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3918 + 1: 3^2 | 197+1.
theorem k54x3_653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3918 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3918 = (2 ^ 200) ^ 19 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1684741 : 1684741 ∈ P := S2 1684741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1684741 (by norm_num))
  have g842371 : 842371 ∈ P := S1 842371 (by norm_num) (by norm_num) (hnz (by norm_num)) 1684741 g1684741 (by norm_num)
  have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 842371 g842371 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 (by norm_num)

-- 2^4098 + 1: 7 | 13+1 and 7 | 2024413+1.
theorem k54x3_683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4098 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4098 = (2 ^ 200) ^ 20 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g2024413 : 2024413 ∈ P := S2 2024413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2024413 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 2024413 g2024413 (by norm_num) (by norm_num)) (by norm_num)

-- 2^1502 + 1: 7^2 | 4507+1.
theorem k54_751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1502 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1502 = (2 ^ 200) ^ 7 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9013 : 9013 ∈ P := S2 9013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9013 (by norm_num))
  have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 9013 g9013 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)

-- 2^1622 + 1: 3 | 5336381+1 and 3 | 2687+1.
theorem k54_811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1622 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1622 = (2 ^ 200) ^ 8 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5336381 : 5336381 ∈ P := S2 5336381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5336381 (by norm_num))
  have g2687 : 2687 ∈ P := S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 2687 g2687 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4926 + 1: 7 | 13+1 and 7 | 39409+1.
theorem k54x3_821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4926 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4926 = (2 ^ 200) ^ 24 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g39409 : 39409 ∈ P := S2 39409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39409 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 39409 g39409 (by norm_num) (by norm_num)) (by norm_num)

-- 2^1934 + 1: 3 | 328781+1 and 3 | 1481+1.
theorem k54_967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1934 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1934 = (2 ^ 200) ^ 9 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g328781 : 328781 ∈ P := S2 328781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328781 (by norm_num))
  have g1481 : 1481 ∈ P := S1 1481 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 1481 g1481 (by norm_num) (by norm_num)) (by norm_num)

-- 2^5862 + 1: 31^2 | 117241+1.
theorem k54x3_977 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 5862 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 5862 = (2 ^ 200) ^ 29 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g117241 : 117241 ∈ P := S2 117241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 117241 (by norm_num))
  exact S6 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 117241 g117241 (by norm_num)

-- 2^5898 + 1: 3^2 | 251+1.
theorem k54x3_983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 5898 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 5898 = (2 ^ 200) ^ 29 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23593 : 23593 ∈ P := S2 23593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23593 (by norm_num))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 23593 g23593 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- 2^1982 + 1: 3^2 | 71+1.
theorem k54_991 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1982 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1982 = (2 ^ 200) ^ 9 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47569 : 47569 ∈ P := S2 47569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47569 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 47569 g47569 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- 2^2018 + 1: 3 | 173+1 and 3 | 29+1.
theorem k54_1009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2018 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2018 = (2 ^ 200) ^ 10 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12109 : 12109 ∈ P := S2 12109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12109 (by norm_num))
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 12109 g12109 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2038 + 1: 11^2 | 207877+1.
theorem k54_1019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2038 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2038 = (2 ^ 200) ^ 10 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g207877 : 207877 ∈ P := S2 207877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207877 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 207877 g207877 (by norm_num)

-- 2^6126 + 1: 13 | 2^6126+1 and 13 | 5145841+1.
theorem k54x3_1021 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 6126 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 6126 = (2 ^ 200) ^ 30 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5145841 : 5145841 ∈ P := S2 5145841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5145841 (by norm_num))
  exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 5145841 g5145841 (by norm_num)

-- 2^2062 + 1: 3^2 | 32993+1.
theorem k54_1031 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2062 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2062 = (2 ^ 200) ^ 10 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32993 : 32993 ∈ P := S2 32993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32993 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32993 g32993 (by norm_num)

-- 2^2066 + 1: 3 | 4133+1 and 3 | 78509+1.
theorem k54_1033 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2066 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2066 = (2 ^ 200) ^ 10 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4133 : 4133 ∈ P := S2 4133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4133 (by norm_num))
  have g78509 : 78509 ∈ P := S2 78509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 78509 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4133 g4133 78509 g78509 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2078 + 1: 3^2 | 4157+1.
theorem k54_1039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2078 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2078 = (2 ^ 200) ^ 10 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4157 : 4157 ∈ P := S2 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)

-- 2^2098 + 1: 3^2 | 4640777+1.
theorem k54_1049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2098 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2098 = (2 ^ 200) ^ 10 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4640777 : 4640777 ∈ P := S2 4640777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4640777 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4640777 g4640777 (by norm_num)

-- 2^2102 + 1: 3 | 92489+1 and 3 | 3083+1.
theorem k54_1051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2102 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2102 = (2 ^ 200) ^ 10 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g92489 : 92489 ∈ P := S2 92489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92489 (by norm_num))
  have g3083 : 3083 ∈ P := S1 3083 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 3083 g3083 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2126 + 1: 3 | 4253+1 and 3 | 119057+1.
theorem k54_1063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2126 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2126 = (2 ^ 200) ^ 10 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4253 : 4253 ∈ P := S2 4253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4253 (by norm_num))
  have g119057 : 119057 ∈ P := S2 119057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119057 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4253 g4253 119057 g119057 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2138 + 1: 3^2 | 107+1.
theorem k54_1069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2138 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2138 = (2 ^ 200) ^ 10 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25657 : 25657 ∈ P := S2 25657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25657 (by norm_num))
  have g12829 : 12829 ∈ P := S1 12829 (by norm_num) (by norm_num) (hnz (by norm_num)) 25657 g25657 (by norm_num)
  have g1283 : 1283 ∈ P := S1 1283 (by norm_num) (by norm_num) (hnz (by norm_num)) 12829 g12829 (by norm_num)
  have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1283 g1283 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)

-- 2^2174 + 1: 3 | 4349+1 and 3 | 29+1.
theorem k54_1087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2174 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2174 = (2 ^ 200) ^ 10 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4349 : 4349 ∈ P := S2 4349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4349 (by norm_num))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2182 + 1: 3^2 | 1637+1.
theorem k54_1091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2182 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2182 = (2 ^ 200) ^ 10 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13093 : 13093 ∈ P := S2 13093 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13093 (by norm_num))
  have g6547 : 6547 ∈ P := S1 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) 13093 g13093 (by norm_num)
  have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)

-- 2^2186 + 1: 3^2 | 4373+1.
theorem k54_1093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2186 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2186 = (2 ^ 200) ^ 10 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4373 : 4373 ∈ P := S2 4373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4373 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4373 g4373 (by norm_num)

-- 2^2194 + 1: 3 | 114089+1 and 3 | 3803+1.
theorem k54_1097 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2194 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2194 = (2 ^ 200) ^ 10 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g114089 : 114089 ∈ P := S2 114089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114089 (by norm_num))
  have g3803 : 3803 ∈ P := S1 3803 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 3803 g3803 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2206 + 1: 17^2 | 132361+1.
theorem k54_1103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2206 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2206 = (2 ^ 200) ^ 11 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g132361 : 132361 ∈ P := S2 132361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132361 (by norm_num))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 132361 g132361 (by norm_num)

-- 2^2218 + 1: 11^2 | 13309+1.
theorem k54_1109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2218 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2218 = (2 ^ 200) ^ 11 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13309 : 13309 ∈ P := S2 13309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13309 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13309 g13309 (by norm_num)

-- 2^2234 + 1: 3 | 23+1 and 3 | 47+1.
theorem k54_1117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2234 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2234 = (2 ^ 200) ^ 11 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67021 : 67021 ∈ P := S2 67021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67021 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 47 g47 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2246 + 1: 3^2 | 597437+1.
theorem k54_1123 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2246 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2246 = (2 ^ 200) ^ 11 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g597437 : 597437 ∈ P := S2 597437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 597437 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 597437 g597437 (by norm_num)

-- 2^2258 + 1: 3^2 | 4517+1.
theorem k54_1129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2258 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2258 = (2 ^ 200) ^ 11 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4517 : 4517 ∈ P := S2 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)

-- 2^2302 + 1: 3 | 36833+1 and 3 | 11+1.
theorem k54_1151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2302 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2302 = (2 ^ 200) ^ 11 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36833 : 36833 ∈ P := S2 36833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36833 (by norm_num))
  have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 (by norm_num)
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^6918 + 1: 7 | 13+1 and 7 | 8467633+1.
theorem k54x3_1153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 6918 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 6918 = (2 ^ 200) ^ 34 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g8467633 : 8467633 ∈ P := S2 8467633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8467633 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 8467633 g8467633 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2326 + 1: 3 | 37217+1 and 3 | 37453253+1.
theorem k54_1163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2326 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2326 = (2 ^ 200) ^ 11 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37217 : 37217 ∈ P := S2 37217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37217 (by norm_num))
  have g37453253 : 37453253 ∈ P := S2 37453253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37453253 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37217 g37217 37453253 g37453253 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2342 + 1: 19^2 | 13152673+1.
theorem k54_1171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2342 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2342 = (2 ^ 200) ^ 11 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13152673 : 13152673 ∈ P := S2 13152673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13152673 (by norm_num))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 13152673 g13152673 (by norm_num)

-- 2^2362 + 1: 3^2 | 1369961+1.
theorem k54_1181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2362 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2362 = (2 ^ 200) ^ 11 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1369961 : 1369961 ∈ P := S2 1369961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1369961 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1369961 g1369961 (by norm_num)

-- 2^2374 + 1: 3^2 | 151937+1.
theorem k54_1187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2374 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2374 = (2 ^ 200) ^ 11 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151937 : 151937 ∈ P := S2 151937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151937 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 151937 g151937 (by norm_num)

-- 2^7158 + 1: 11 | 214741+1 and 11 | 43+1.
theorem k54x3_1193 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7158 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7158 = (2 ^ 200) ^ 35 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g214741 : 214741 ∈ P := S2 214741 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 214741 (by norm_num))
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 214741 g214741 43 g43 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2402 + 1: 3 | 2786321+1 and 3 | 11+1.
theorem k54_1201 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2402 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2402 = (2 ^ 200) ^ 12 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2786321 : 2786321 ∈ P := S2 2786321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2786321 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^7278 + 1: 3^2 | 251+1.
theorem k54x3_1213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7278 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7278 = (2 ^ 200) ^ 36 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14557 : 14557 ∈ P := S2 14557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14557 (by norm_num))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 14557 g14557 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- 2^2434 + 1: 19^2 | 321289+1.
theorem k54_1217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2434 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2434 = (2 ^ 200) ^ 12 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g321289 : 321289 ∈ P := S2 321289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321289 (by norm_num))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 321289 g321289 (by norm_num)

-- 2^2446 + 1: 3^2 | 68489+1.
theorem k54_1223 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2446 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2446 = (2 ^ 200) ^ 12 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g68489 : 68489 ∈ P := S2 68489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68489 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 68489 g68489 (by norm_num)

-- 2^2458 + 1: 3 | 9833+1 and 3 | 11+1.
theorem k54_1229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2458 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2458 = (2 ^ 200) ^ 12 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9833 : 9833 ∈ P := S2 9833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9833 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2462 + 1: 3^2 | 34469+1.
theorem k54_1231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2462 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2462 = (2 ^ 200) ^ 12 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g34469 : 34469 ∈ P := S2 34469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34469 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34469 g34469 (by norm_num)

-- 2^2474 + 1: 7 | 3265681+1 and 7 | 12277+1.
theorem k54_1237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2474 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2474 = (2 ^ 200) ^ 12 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3265681 : 3265681 ∈ P := S2 3265681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3265681 (by norm_num))
  have g12277 : 12277 ∈ P := S1 12277 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 12277 g12277 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2498 + 1: 3^2 | 529577+1.
theorem k54_1249 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2498 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2498 = (2 ^ 200) ^ 12 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g529577 : 529577 ∈ P := S2 529577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529577 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 529577 g529577 (by norm_num)

-- 2^2518 + 1: 3 | 28277141+1 and 3 | 1559+1.
theorem k54_1259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2518 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2518 = (2 ^ 200) ^ 12 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g28277141 : 28277141 ∈ P := S2 28277141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28277141 (by norm_num))
  have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)

-- 2^7662 + 1: 30649 | 2^7662+1 and 30649 | 61297+1.
theorem k54x3_1277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7662 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7662 = (2 ^ 200) ^ 38 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g61297 : 61297 ∈ P := S2 61297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 61297 (by norm_num))
  exact S4 30649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30649 (by norm_num)) 61297 g61297 (by norm_num)

-- 2^7674 + 1: 7 | 13+1 and 7 | 307+1.
theorem k54x3_1279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7674 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7674 = (2 ^ 200) ^ 38 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g15349 : 15349 ∈ P := S2 15349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15349 (by norm_num))
  have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 15349 g15349 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 307 g307 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2566 + 1: 3 | 23+1 and 3 | 773147+1.
theorem k54_1283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2566 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2566 = (2 ^ 200) ^ 12 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35564761 : 35564761 ∈ P := S2 35564761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35564761 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
  have g773147 : 773147 ∈ P := S1 773147 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 773147 g773147 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2578 + 1: 3^2 | 10313+1.
theorem k54_1289 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2578 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2578 = (2 ^ 200) ^ 12 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10313 : 10313 ∈ P := S2 10313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10313 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10313 g10313 (by norm_num)

-- 2^7746 + 1: 107 | 433777+1 and 107 | 641+1.
theorem k54x3_1291 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7746 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7746 = (2 ^ 200) ^ 38 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g867553 : 867553 ∈ P := S2 867553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 867553 (by norm_num))
  have g433777 : 433777 ∈ P := S1 433777 (by norm_num) (by norm_num) (hnz (by norm_num)) 867553 g867553 (by norm_num)
  have g4229317 : 4229317 ∈ P := S2 4229317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4229317 (by norm_num))
  have g641 : 641 ∈ P := S1 641 (by norm_num) (by norm_num) (hnz (by norm_num)) 4229317 g4229317 (by norm_num)
  exact absurd (S3 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 433777 g433777 641 g641 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2594 + 1: 3 | 5189+1 and 3 | 83009+1.
theorem k54_1297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2594 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2594 = (2 ^ 200) ^ 12 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5189 : 5189 ∈ P := S2 5189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5189 (by norm_num))
  have g83009 : 83009 ∈ P := S2 83009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83009 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5189 g5189 83009 g83009 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2602 + 1: 3 | 947129+1 and 3 | 131+1.
theorem k54_1301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2602 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2602 = (2 ^ 200) ^ 13 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g947129 : 947129 ∈ P := S2 947129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 947129 (by norm_num))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 131 g131 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2606 + 1: 3 | 67757+1 and 3 | 23+1.
theorem k54_1303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2606 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2606 = (2 ^ 200) ^ 13 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67757 : 67757 ∈ P := S2 67757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67757 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2614 + 1: 3^2 | 10979+1.
theorem k54_1307 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2614 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2614 = (2 ^ 200) ^ 13 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109789 : 109789 ∈ P := S2 109789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109789 (by norm_num))
  have g10979 : 10979 ∈ P := S1 10979 (by norm_num) (by norm_num) (hnz (by norm_num)) 109789 g109789 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10979 g10979 (by norm_num)

-- 2^2638 + 1: 3^2 | 1439+1.
theorem k54_1319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2638 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2638 = (2 ^ 200) ^ 13 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31657 : 31657 ∈ P := S2 31657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31657 (by norm_num))
  have g1439 : 1439 ∈ P := S1 1439 (by norm_num) (by norm_num) (hnz (by norm_num)) 31657 g31657 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1439 g1439 (by norm_num)

-- 2^7926 + 1: 3^2 | 17+1.
theorem k54x3_1321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 7926 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 7926 = (2 ^ 200) ^ 39 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g63409 : 63409 ∈ P := S2 63409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63409 (by norm_num))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 63409 g63409 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

-- 2^2654 + 1: 3^2 | 5309+1.
theorem k54_1327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2654 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2654 = (2 ^ 200) ^ 13 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5309 : 5309 ∈ P := S2 5309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5309 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 (by norm_num)

-- 2^2722 + 1: 3^2 | 157877+1.
theorem k54_1361 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2722 = (2 ^ 200) ^ 13 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157877 : 157877 ∈ P := S2 157877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157877 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 157877 g157877 (by norm_num)

-- 2^2734 + 1: 3 | 35427173+1 and 3 | 10253+1.
theorem k54_1367 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2734 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2734 = (2 ^ 200) ^ 13 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35427173 : 35427173 ∈ P := S2 35427173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35427173 (by norm_num))
  have g82021 : 82021 ∈ P := S2 82021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82021 (by norm_num))
  have g41011 : 41011 ∈ P := S1 41011 (by norm_num) (by norm_num) (hnz (by norm_num)) 82021 g82021 (by norm_num)
  have g10253 : 10253 ∈ P := S1 10253 (by norm_num) (by norm_num) (hnz (by norm_num)) 41011 g41011 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35427173 g35427173 10253 g10253 (by norm_num) (by norm_num)) (by norm_num)

-- 2^8238 + 1: 7 | 13+1 and 7 | 16477+1.
theorem k54x3_1373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8238 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8238 = (2 ^ 200) ^ 41 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g16477 : 16477 ∈ P := S2 16477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16477 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 16477 g16477 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2762 + 1: 3^2 | 17+1.
theorem k54_1381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2762 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2762 = (2 ^ 200) ^ 13 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17036017 : 17036017 ∈ P := S2 17036017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17036017 (by norm_num))
  have g8518009 : 8518009 ∈ P := S1 8518009 (by norm_num) (by norm_num) (hnz (by norm_num)) 17036017 g17036017 (by norm_num)
  have g851801 : 851801 ∈ P := S1 851801 (by norm_num) (by norm_num) (hnz (by norm_num)) 8518009 g8518009 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 851801 g851801 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

-- 2^2798 + 1: 3^2 | 1163969+1.
theorem k54_1399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2798 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2798 = (2 ^ 200) ^ 13 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1163969 : 1163969 ∈ P := S2 1163969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1163969 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1163969 g1163969 (by norm_num)

-- 2^2818 + 1: 3 | 11273+1 and 3 | 129629+1.
theorem k54_1409 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2818 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2818 = (2 ^ 200) ^ 14 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11273 : 11273 ∈ P := S2 11273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11273 (by norm_num))
  have g129629 : 129629 ∈ P := S2 129629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129629 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 129629 g129629 (by norm_num) (by norm_num)) (by norm_num)

-- 2^8538 + 1: 13 | 2^8538+1 and 13 | 5693+1.
theorem k54x3_1423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8538 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8538 = (2 ^ 200) ^ 42 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5693 : 5693 ∈ P := S2 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5693 (by norm_num))
  exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 5693 g5693 (by norm_num)

-- 2^2854 + 1: 3^2 | 713501+1.
theorem k54_1427 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2854 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2854 = (2 ^ 200) ^ 14 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g713501 : 713501 ∈ P := S2 713501 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 713501 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 713501 g713501 (by norm_num)

-- 2^2858 + 1: 3^2 | 953+1.
theorem k54_1429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2858 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2858 = (2 ^ 200) ^ 14 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5717 : 5717 ∈ P := S2 5717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5717 (by norm_num))
  have g953 : 953 ∈ P := S1 953 (by norm_num) (by norm_num) (hnz (by norm_num)) 5717 g5717 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 953 g953 (by norm_num)

-- 2^2878 + 1: 3 | 564089+1 and 3 | 18803+1.
theorem k54_1439 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2878 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2878 = (2 ^ 200) ^ 14 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g564089 : 564089 ∈ P := S2 564089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 564089 (by norm_num))
  have g18803 : 18803 ∈ P := S1 18803 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 18803 g18803 (by norm_num) (by norm_num)) (by norm_num)

-- 2^8682 + 1: 34729 | 2^8682+1 and 34729 | 69457+1.
theorem k54x3_1447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8682 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8682 = (2 ^ 200) ^ 43 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g69457 : 69457 ∈ P := S2 69457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69457 (by norm_num))
  exact S4 34729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34729 (by norm_num)) 69457 g69457 (by norm_num)

-- 2^2902 + 1: 3 | 133493+1 and 3 | 11+1.
theorem k54_1451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2902 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2902 = (2 ^ 200) ^ 14 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g133493 : 133493 ∈ P := S2 133493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133493 (by norm_num))
  have g6163849 : 6163849 ∈ P := S2 6163849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6163849 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163849 g6163849 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 133493 g133493 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2906 + 1: 3^2 | 5813+1.
theorem k54_1453 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2906 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2906 = (2 ^ 200) ^ 14 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5813 : 5813 ∈ P := S2 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5813 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)

-- 2^8754 + 1: 7 | 13+1 and 7 | 87541+1.
theorem k54x3_1459 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8754 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8754 = (2 ^ 200) ^ 43 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g87541 : 87541 ∈ P := S2 87541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87541 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 87541 g87541 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2942 + 1: 3^2 | 3923+1.
theorem k54_1471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2942 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2942 = (2 ^ 200) ^ 14 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23537 : 23537 ∈ P := S2 23537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23537 (by norm_num))
  have g3923 : 3923 ∈ P := S1 3923 (by norm_num) (by norm_num) (hnz (by norm_num)) 23537 g23537 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3923 g3923 (by norm_num)

-- 2^2962 + 1: 3 | 3424073+1 and 3 | 41+1.
theorem k54_1481 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2962 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2962 = (2 ^ 200) ^ 14 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3424073 : 3424073 ∈ P := S2 3424073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3424073 (by norm_num))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- 2^2966 + 1: 11^2 | 13035571+1.
theorem k54_1483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2966 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2966 = (2 ^ 200) ^ 14 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26071141 : 26071141 ∈ P := S2 26071141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26071141 (by norm_num))
  have g13035571 : 13035571 ∈ P := S1 13035571 (by norm_num) (by norm_num) (hnz (by norm_num)) 26071141 g26071141 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13035571 g13035571 (by norm_num)

-- 2^2974 + 1: 3^2 | 11897+1.
theorem k54_1487 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2974 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2974 = (2 ^ 200) ^ 14 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11897 : 11897 ∈ P := S2 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11897 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11897 g11897 (by norm_num)

-- 2^2978 + 1: 3^2 | 59561+1.
theorem k54_1489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2978 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2978 = (2 ^ 200) ^ 14 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g59561 : 59561 ∈ P := S2 59561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59561 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59561 g59561 (by norm_num)

-- 2^2986 + 1: 3 | 47777+1 and 3 | 173189+1.
theorem k54_1493 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2986 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2986 = (2 ^ 200) ^ 14 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47777 : 47777 ∈ P := S2 47777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47777 (by norm_num))
  have g173189 : 173189 ∈ P := S2 173189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173189 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47777 g47777 173189 g173189 (by norm_num) (by norm_num)) (by norm_num)

-- 2^8994 + 1: 7 | 13+1 and 7 | 17989+1.
theorem k54x3_1499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8994 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8994 = (2 ^ 200) ^ 44 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g17989 : 17989 ∈ P := S2 17989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17989 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 17989 g17989 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3022 + 1: 3^2 | 2267+1.
theorem k54_1511 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3022 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3022 = (2 ^ 200) ^ 15 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18133 : 18133 ∈ P := S2 18133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18133 (by norm_num))
  have g9067 : 9067 ∈ P := S1 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) 18133 g18133 (by norm_num)
  have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)

-- 2^9138 + 1: 7 | 13+1 and 7 | 100519+1.
theorem k54x3_1523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9138 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9138 = (2 ^ 200) ^ 45 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g201037 : 201037 ∈ P := S2 201037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201037 (by norm_num))
  have g100519 : 100519 ∈ P := S1 100519 (by norm_num) (by norm_num) (hnz (by norm_num)) 201037 g201037 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 100519 g100519 (by norm_num) (by norm_num)) (by norm_num)

-- 2^9186 + 1: 7 | 13+1 and 7 | 55117+1.
theorem k54x3_1531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9186 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9186 = (2 ^ 200) ^ 45 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g55117 : 55117 ∈ P := S2 55117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55117 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 55117 g55117 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3086 + 1: 3^2 | 6173+1.
theorem k54_1543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3086 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3086 = (2 ^ 200) ^ 15 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6173 : 6173 ∈ P := S2 6173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6173 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6173 g6173 (by norm_num)

-- 2^3098 + 1: 3 | 6197+1 and 3 | 11+1.
theorem k54_1549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3098 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3098 = (2 ^ 200) ^ 15 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6197 : 6197 ∈ P := S2 6197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6197 (by norm_num))
  have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^9318 + 1: 3^2 | 233+1.
theorem k54x3_1553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9318 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9318 = (2 ^ 200) ^ 46 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18637 : 18637 ∈ P := S2 18637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18637 (by norm_num))
  have g9319 : 9319 ∈ P := S1 9319 (by norm_num) (by norm_num) (hnz (by norm_num)) 18637 g18637 (by norm_num)
  have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 9319 g9319 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)

-- 2^9354 + 1: 3^2 | 809+1.
theorem k54x3_1559 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9354 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9354 = (2 ^ 200) ^ 46 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g299329 : 299329 ∈ P := S2 299329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 299329 (by norm_num))
  have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 299329 g299329 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 (by norm_num)

-- 2^3134 + 1: 11 | 6269+1 and 11 | 75217+1.
theorem k54_1567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3134 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3134 = (2 ^ 200) ^ 15 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6269 : 6269 ∈ P := S2 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6269 (by norm_num))
  have g75217 : 75217 ∈ P := S2 75217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75217 (by norm_num))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6269 g6269 75217 g75217 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3142 + 1: 3 | 691241+1 and 3 | 23+1.
theorem k54_1571 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3142 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3142 = (2 ^ 200) ^ 15 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g691241 : 691241 ∈ P := S2 691241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691241 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3158 + 1: 3^2 | 6317+1.
theorem k54_1579 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3158 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3158 = (2 ^ 200) ^ 15 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6317 : 6317 ∈ P := S2 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6317 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)

-- 2^3166 + 1: 3 | 5654477+1 and 3 | 29+1.
theorem k54_1583 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3166 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3166 = (2 ^ 200) ^ 15 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5654477 : 5654477 ∈ P := S2 5654477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5654477 (by norm_num))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3194 + 1: 3^2 | 6389+1.
theorem k54_1597 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3194 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3194 = (2 ^ 200) ^ 15 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6389 : 6389 ∈ P := S2 6389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6389 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6389 g6389 (by norm_num)

-- 2^3202 + 1: 3 | 12809+1 and 3 | 512321+1.
theorem k54_1601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3202 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3202 = (2 ^ 200) ^ 16 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12809 : 12809 ∈ P := S2 12809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12809 (by norm_num))
  have g512321 : 512321 ∈ P := S2 512321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 512321 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12809 g12809 512321 g512321 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3214 + 1: 3 | 668513+1 and 3 | 11+1.
theorem k54_1607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3214 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3214 = (2 ^ 200) ^ 16 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g668513 : 668513 ∈ P := S2 668513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 668513 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3218 + 1: 3 | 5702297+1 and 3 | 1931+1.
theorem k54_1609 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3218 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3218 = (2 ^ 200) ^ 16 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5702297 : 5702297 ∈ P := S2 5702297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5702297 (by norm_num))
  have g19309 : 19309 ∈ P := S2 19309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19309 (by norm_num))
  have g1931 : 1931 ∈ P := S1 1931 (by norm_num) (by norm_num) (hnz (by norm_num)) 19309 g19309 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5702297 g5702297 1931 g1931 (by norm_num) (by norm_num)) (by norm_num)

-- 2^9678 + 1: 3^2 | 17+1.
theorem k54x3_1613 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9678 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9678 = (2 ^ 200) ^ 48 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2167873 : 2167873 ∈ P := S2 2167873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2167873 (by norm_num))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2167873 g2167873 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

-- 2^3238 + 1: 3 | 12953+1 and 3 | 3043721+1.
theorem k54_1619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3238 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3238 = (2 ^ 200) ^ 16 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12953 : 12953 ∈ P := S2 12953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12953 (by norm_num))
  have g3043721 : 3043721 ∈ P := S2 3043721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3043721 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12953 g12953 3043721 g3043721 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3242 + 1: 3 | 26675177+1 and 3 | 137+1.
theorem k54_1621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3242 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3242 = (2 ^ 200) ^ 16 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26675177 : 26675177 ∈ P := S2 26675177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26675177 (by norm_num))
  have g72883 : 72883 ∈ P := S1 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 137 g137 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3254 + 1: 3^2 | 45557+1.
theorem k54_1627 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3254 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3254 = (2 ^ 200) ^ 16 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45557 : 45557 ∈ P := S2 45557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45557 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45557 g45557 (by norm_num)

-- 2^9822 + 1: 7 | 13+1 and 7 | 15381253+1.
theorem k54x3_1637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9822 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9822 = (2 ^ 200) ^ 49 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g15381253 : 15381253 ∈ P := S2 15381253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15381253 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 15381253 g15381253 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3314 + 1: 3^2 | 26513+1.
theorem k54_1657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3314 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3314 = (2 ^ 200) ^ 16 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26513 : 26513 ∈ P := S2 26513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26513 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26513 g26513 (by norm_num)

-- 2^3326 + 1: 3 | 6653+1 and 3 | 266081+1.
theorem k54_1663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3326 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3326 = (2 ^ 200) ^ 16 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6653 : 6653 ∈ P := S2 6653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6653 (by norm_num))
  have g266081 : 266081 ∈ P := S2 266081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266081 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6653 g6653 266081 g266081 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3334 + 1: 3^2 | 38180969+1.
theorem k54_1667 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3334 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3334 = (2 ^ 200) ^ 16 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g38180969 : 38180969 ∈ P := S2 38180969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38180969 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 38180969 g38180969 (by norm_num)

-- 2^10014 + 1: 3 | 2003+1 and 3 | 167+1.
theorem k54x3_1669 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10014 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10014 = (2 ^ 200) ^ 50 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20029 : 20029 ∈ P := S2 20029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20029 (by norm_num))
  have g2003 : 2003 ∈ P := S1 2003 (by norm_num) (by norm_num) (hnz (by norm_num)) 20029 g20029 (by norm_num)
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 2003 g2003 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2003 g2003 167 g167 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3386 + 1: 3^2 | 71+1.
theorem k54_1693 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3386 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3386 = (2 ^ 200) ^ 16 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10381477 : 10381477 ∈ P := S2 10381477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10381477 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 10381477 g10381477 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- 2^3394 + 1: 3 | 13577+1 and 3 | 1622333+1.
theorem k54_1697 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3394 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3394 = (2 ^ 200) ^ 16 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13577 : 13577 ∈ P := S2 13577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13577 (by norm_num))
  have g1622333 : 1622333 ∈ P := S2 1622333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1622333 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13577 g13577 1622333 g1622333 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3398 + 1: 3 | 67961+1 and 3 | 2039+1.
theorem k54_1699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3398 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3398 = (2 ^ 200) ^ 16 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67961 : 67961 ∈ P := S2 67961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67961 (by norm_num))
  have g20389 : 20389 ∈ P := S2 20389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20389 (by norm_num))
  have g2039 : 2039 ∈ P := S1 2039 (by norm_num) (by norm_num) (hnz (by norm_num)) 20389 g20389 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67961 g67961 2039 g2039 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3418 + 1: 41^2 | 205081+1.
theorem k54_1709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3418 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3418 = (2 ^ 200) ^ 17 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g205081 : 205081 ∈ P := S2 205081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 205081 (by norm_num))
  exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 205081 g205081 (by norm_num)

-- 2^3442 + 1: 3^2 | 251+1.
theorem k54_1721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3442 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3442 = (2 ^ 200) ^ 17 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g96377 : 96377 ∈ P := S2 96377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96377 (by norm_num))
  have g16063 : 16063 ∈ P := S1 16063 (by norm_num) (by norm_num) (hnz (by norm_num)) 96377 g96377 (by norm_num)
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 16063 g16063 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- 2^3466 + 1: 3^2 | 71+1.
theorem k54_1733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3466 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3466 = (2 ^ 200) ^ 17 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1060597 : 1060597 ∈ P := S2 1060597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1060597 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1060597 g1060597 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- 2^3494 + 1: 3^2 | 27953+1.
theorem k54_1747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3494 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3494 = (2 ^ 200) ^ 17 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27953 : 27953 ∈ P := S2 27953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27953 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27953 g27953 (by norm_num)

-- 2^3506 + 1: 11^2 | 15840109+1.
theorem k54_1753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3506 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3506 = (2 ^ 200) ^ 17 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15840109 : 15840109 ∈ P := S2 15840109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15840109 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15840109 g15840109 (by norm_num)

-- 2^10554 + 1: 13 | 2^10554+1 and 13 | 1794181+1.
theorem k54x3_1759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10554 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10554 = (2 ^ 200) ^ 52 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1794181 : 1794181 ∈ P := S2 1794181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1794181 (by norm_num))
  exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 1794181 g1794181 (by norm_num)

-- 2^3554 + 1: 3^2 | 7109+1.
theorem k54_1777 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3554 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3554 = (2 ^ 200) ^ 17 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7109 : 7109 ∈ P := S2 7109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7109 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7109 g7109 (by norm_num)

-- 2^3566 + 1: 3^2 | 1889981+1.
theorem k54_1783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3566 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3566 = (2 ^ 200) ^ 17 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1889981 : 1889981 ∈ P := S2 1889981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1889981 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1889981 g1889981 (by norm_num)

-- 2^10722 + 1: 3 | 132953+1 and 3 | 173+1.
theorem k54x3_1787 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10722 = (2 ^ 200) ^ 53 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1329529 : 1329529 ∈ P := S2 1329529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1329529 (by norm_num))
  have g132953 : 132953 ∈ P := S1 132953 (by norm_num) (by norm_num) (hnz (by norm_num)) 1329529 g1329529 (by norm_num)
  have g171553 : 171553 ∈ P := S2 171553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 171553 (by norm_num))
  have g2767 : 2767 ∈ P := S1 2767 (by norm_num) (by norm_num) (hnz (by norm_num)) 171553 g171553 (by norm_num)
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 2767 g2767 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 132953 g132953 173 g173 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3578 + 1: 79 | 157+1 and 79 | 1867717+1.
theorem k54_1789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3578 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3578 = (2 ^ 200) ^ 17 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g1867717 : 1867717 ∈ P := S2 1867717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1867717 (by norm_num))
  exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 1867717 g1867717 (by norm_num) (by norm_num)) (by norm_num)

-- 2^10806 + 1: 3^2 | 107+1.
theorem k54x3_1801 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10806 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10806 = (2 ^ 200) ^ 54 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21613 : 21613 ∈ P := S2 21613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21613 (by norm_num))
  have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 21613 g21613 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)

-- 2^3622 + 1: 3^2 | 14489+1.
theorem k54_1811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3622 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3622 = (2 ^ 200) ^ 18 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14489 : 14489 ∈ P := S2 14489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14489 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14489 g14489 (by norm_num)

-- 2^3646 + 1: 3^2 | 58337+1.
theorem k54_1823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3646 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3646 = (2 ^ 200) ^ 18 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58337 : 58337 ∈ P := S2 58337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58337 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58337 g58337 (by norm_num)

-- 2^3662 + 1: 3^2 | 2267+1.
theorem k54_1831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3662 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3662 = (2 ^ 200) ^ 18 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g95213 : 95213 ∈ P := S2 95213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95213 (by norm_num))
  have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 95213 g95213 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)

-- 2^3694 + 1: 11^2 | 125597+1.
theorem k54_1847 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3694 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3694 = (2 ^ 200) ^ 18 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g125597 : 125597 ∈ P := S2 125597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125597 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 125597 g125597 (by norm_num)

-- 2^3722 + 1: 7^2 | 2009881+1.
theorem k54_1861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3722 = (2 ^ 200) ^ 18 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2009881 : 2009881 ∈ P := S2 2009881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2009881 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2009881 g2009881 (by norm_num)

-- 2^3734 + 1: 3^2 | 4481+1.
theorem k54_1867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3734 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3734 = (2 ^ 200) ^ 18 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44809 : 44809 ∈ P := S2 44809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44809 (by norm_num))
  have g4481 : 4481 ∈ P := S1 4481 (by norm_num) (by norm_num) (hnz (by norm_num)) 44809 g44809 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4481 g4481 (by norm_num)

-- 2^11226 + 1: 7 | 13+1 and 7 | 89809+1.
theorem k54x3_1871 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11226 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11226 = (2 ^ 200) ^ 56 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g89809 : 89809 ∈ P := S2 89809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89809 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 89809 g89809 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3746 + 1: 13^2 | 44953+1.
theorem k54_1873 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3746 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3746 = (2 ^ 200) ^ 18 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44953 : 44953 ∈ P := S2 44953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44953 (by norm_num))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 44953 g44953 (by norm_num)

-- 2^11262 + 1: 7 | 13+1 and 7 | 1126201+1.
theorem k54x3_1877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11262 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11262 = (2 ^ 200) ^ 56 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g1126201 : 1126201 ∈ P := S2 1126201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1126201 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1126201 g1126201 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3758 + 1: 3^2 | 179+1.
theorem k54_1879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3758 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3758 = (2 ^ 200) ^ 18 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7517 : 7517 ∈ P := S2 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7517 (by norm_num))
  have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 7517 g7517 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)

-- 2^3778 + 1: 3^2 | 30979601+1.
theorem k54_1889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3778 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3778 = (2 ^ 200) ^ 18 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30979601 : 30979601 ∈ P := S2 30979601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30979601 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30979601 g30979601 (by norm_num)

-- 2^11442 + 1: 3 | 3089+1 and 3 | 101+1.
theorem k54x3_1907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11442 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11442 = (2 ^ 200) ^ 57 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31168009 : 31168009 ∈ P := S2 31168009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31168009 (by norm_num))
  have g3089 : 3089 ∈ P := S1 3089 (by norm_num) (by norm_num) (hnz (by norm_num)) 31168009 g31168009 (by norm_num)
  have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 31168009 g31168009 (by norm_num)
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 1009 g1009 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3089 g3089 101 g101 (by norm_num) (by norm_num)) (by norm_num)

-- 2^11478 + 1: 13 | 2^11478+1 and 13 | 619813+1.
theorem k54x3_1913 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11478 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11478 = (2 ^ 200) ^ 57 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g619813 : 619813 ∈ P := S2 619813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 619813 (by norm_num))
  exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 619813 g619813 (by norm_num)

-- 2^3862 + 1: 3^2 | 1871+1.
theorem k54_1931 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3862 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3862 = (2 ^ 200) ^ 19 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8550469 : 8550469 ∈ P := S2 8550469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8550469 (by norm_num))
  have g1871 : 1871 ∈ P := S1 1871 (by norm_num) (by norm_num) (hnz (by norm_num)) 8550469 g8550469 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1871 g1871 (by norm_num)

-- 2^3866 + 1: 3 | 1721+1 and 3 | 41+1.
theorem k54_1933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3866 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3866 = (2 ^ 200) ^ 19 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g533509 : 533509 ∈ P := S2 533509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533509 (by norm_num))
  have g1721 : 1721 ∈ P := S1 1721 (by norm_num) (by norm_num) (hnz (by norm_num)) 533509 g533509 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3898 + 1: 3 | 5769041+1 and 3 | 26818241+1.
theorem k54_1949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3898 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3898 = (2 ^ 200) ^ 19 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5769041 : 5769041 ∈ P := S2 5769041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5769041 (by norm_num))
  have g26818241 : 26818241 ∈ P := S2 26818241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26818241 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5769041 g5769041 26818241 g26818241 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3902 + 1: 3^2 | 54629+1.
theorem k54_1951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3902 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3902 = (2 ^ 200) ^ 19 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54629 : 54629 ∈ P := S2 54629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54629 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54629 g54629 (by norm_num)

-- 2^11838 + 1: 23677 | 2^11838+1 and 23677 | 47353+1.
theorem k54x3_1973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11838 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11838 = (2 ^ 200) ^ 59 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47353 : 47353 ∈ P := S2 47353 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47353 (by norm_num))
  exact S4 23677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23677 (by norm_num)) 47353 g47353 (by norm_num)

-- 2^11874 + 1: 7 | 13+1 and 7 | 6221977+1.
theorem k54x3_1979 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11874 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11874 = (2 ^ 200) ^ 59 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g6221977 : 6221977 ∈ P := S2 6221977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6221977 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 6221977 g6221977 (by norm_num) (by norm_num)) (by norm_num)

-- 2^3974 + 1: 3^2 | 53+1.
theorem k54_1987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3974 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3974 = (2 ^ 200) ^ 19 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7949 : 7949 ∈ P := S2 7949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7949 (by norm_num))
  have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 7949 g7949 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

-- 2^3986 + 1: 3^2 | 1299437+1.
theorem k54_1993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3986 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3986 = (2 ^ 200) ^ 19 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1299437 : 1299437 ∈ P := S2 1299437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1299437 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1299437 g1299437 (by norm_num)

-- 2^11982 + 1: 7 | 13+1 and 7 | 95857+1.
theorem k54x3_1997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11982 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11982 = (2 ^ 200) ^ 59 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g95857 : 95857 ∈ P := S2 95857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95857 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 95857 g95857 (by norm_num) (by norm_num)) (by norm_num)

-- 2^11994 + 1: 7 | 13+1 and 7 | 47977+1.
theorem k54x3_1999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11994 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11994 = (2 ^ 200) ^ 59 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g47977 : 47977 ∈ P := S2 47977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47977 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 47977 g47977 (by norm_num) (by norm_num)) (by norm_num)

-- 2^12018 + 1: 13 | 2^12018+1 and 13 | 48073+1.
theorem k54x3_2003 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12018 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12018 = (2 ^ 200) ^ 60 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g48073 : 48073 ∈ P := S2 48073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48073 (by norm_num))
  exact S4 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num)) 48073 g48073 (by norm_num)

-- 2^4022 + 1: 3^2 | 1097+1.
theorem k54_2011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4022 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4022 = (2 ^ 200) ^ 20 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24133 : 24133 ∈ P := S2 24133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24133 (by norm_num))
  have g1097 : 1097 ∈ P := S1 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133 g24133 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)

-- 2^4034 + 1: 3^2 | 269+1.
theorem k54_2017 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4034 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4034 = (2 ^ 200) ^ 20 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8069 : 8069 ∈ P := S2 8069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8069 (by norm_num))
  have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 8069 g8069 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)

-- 2^4054 + 1: 3^2 | 16217+1.
theorem k54_2027 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4054 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4054 = (2 ^ 200) ^ 20 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16217 : 16217 ∈ P := S2 16217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16217 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16217 g16217 (by norm_num)

-- 2^4058 + 1: 3^2 | 8117+1.
theorem k54_2029 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4058 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4058 = (2 ^ 200) ^ 20 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8117 : 8117 ∈ P := S2 8117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8117 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8117 g8117 (by norm_num)

-- 2^4078 + 1: 3^2 | 2447+1.
theorem k54_2039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4078 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4078 = (2 ^ 200) ^ 20 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24469 : 24469 ∈ P := S2 24469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24469 (by norm_num))
  have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 24469 g24469 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2447 g2447 (by norm_num)

-- 2^4126 + 1: 3 | 11+1 and 3 | 7877+1.
theorem k54_2063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4126 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4126 = (2 ^ 200) ^ 20 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173293 : 173293 ∈ P := S2 173293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173293 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
  have g7877 : 7877 ∈ P := S1 7877 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 7877 g7877 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4138 + 1: 3^2 | 41381+1.
theorem k54_2069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4138 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4138 = (2 ^ 200) ^ 20 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41381 : 41381 ∈ P := S2 41381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41381 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41381 g41381 (by norm_num)

-- 2^4162 + 1: 3 | 41621+1 and 3 | 665921+1.
theorem k54_2081 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4162 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4162 = (2 ^ 200) ^ 20 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41621 : 41621 ∈ P := S2 41621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41621 (by norm_num))
  have g665921 : 665921 ∈ P := S2 665921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 665921 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41621 g41621 665921 g665921 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4166 + 1: 3 | 5082521+1 and 3 | 101+1.
theorem k54_2083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4166 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4166 = (2 ^ 200) ^ 20 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5082521 : 5082521 ∈ P := S2 5082521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5082521 (by norm_num))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 101 g101 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4178 + 1: 3 | 83561+1 and 3 | 23+1.
theorem k54_2089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4178 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4178 = (2 ^ 200) ^ 20 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83561 : 83561 ∈ P := S2 83561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83561 (by norm_num))
  have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 (by norm_num)
  have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4198 + 1: 3^2 | 92357+1.
theorem k54_2099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4198 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4198 = (2 ^ 200) ^ 20 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g92357 : 92357 ∈ P := S2 92357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92357 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92357 g92357 (by norm_num)

-- 2^4222 + 1: 3 | 16889+1 and 3 | 563+1.
theorem k54_2111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4222 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4222 = (2 ^ 200) ^ 21 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16889 : 16889 ∈ P := S2 16889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16889 (by norm_num))
  have g563 : 563 ∈ P := S1 563 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 563 g563 (by norm_num) (by norm_num)) (by norm_num)

-- 2^12678 + 1: 11^2 | 241+1.
theorem k54x3_2113 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12678 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12678 = (2 ^ 200) ^ 63 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3473773 : 3473773 ∈ P := S2 3473773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3473773 (by norm_num))
  have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 3473773 g3473773 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)

-- 2^4262 + 1: 3^2 | 33584561+1.
theorem k54_2131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4262 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4262 = (2 ^ 200) ^ 21 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g33584561 : 33584561 ∈ P := S2 33584561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33584561 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33584561 g33584561 (by norm_num)

-- 2^4274 + 1: 3^2 | 1162529+1.
theorem k54_2137 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4274 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4274 = (2 ^ 200) ^ 21 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1162529 : 1162529 ∈ P := S2 1162529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1162529 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162529 g1162529 (by norm_num)

-- 2^4282 + 1: 3 | 2001407+1 and 3 | 41+1.
theorem k54_2141 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4282 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4282 = (2 ^ 200) ^ 21 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20014069 : 20014069 ∈ P := S2 20014069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20014069 (by norm_num))
  have g2001407 : 2001407 ∈ P := S1 2001407 (by norm_num) (by norm_num) (hnz (by norm_num)) 20014069 g20014069 (by norm_num)
  have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4286 + 1: 3 | 8573+1 and 3 | 17186861+1.
theorem k54_2143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4286 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4286 = (2 ^ 200) ^ 21 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8573 : 8573 ∈ P := S2 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8573 (by norm_num))
  have g17186861 : 17186861 ∈ P := S2 17186861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17186861 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 17186861 g17186861 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4306 + 1: 7 | 51673+1 and 7 | 13+1.
theorem k54_2153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4306 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4306 = (2 ^ 200) ^ 21 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g51673 : 51673 ∈ P := S2 51673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51673 (by norm_num))
  have g3691 : 3691 ∈ P := S1 3691 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3691 g3691 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 13 g13 (by norm_num) (by norm_num)) (by norm_num)

-- 2^12966 + 1: 7 | 13+1 and 7 | 77797+1.
theorem k54x3_2161 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12966 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12966 = (2 ^ 200) ^ 64 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g77797 : 77797 ∈ P := S2 77797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77797 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 77797 g77797 (by norm_num) (by norm_num)) (by norm_num)

-- 2^13074 + 1: 7^2 | 287629+1.
theorem k54x3_2179 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 13074 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 13074 = (2 ^ 200) ^ 65 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g287629 : 287629 ∈ P := S2 287629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 287629 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 287629 g287629 (by norm_num)

-- 2^13218 + 1: 7 | 13+1 and 7 | 4150453+1.
theorem k54x3_2203 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 13218 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 13218 = (2 ^ 200) ^ 66 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g4150453 : 4150453 ∈ P := S2 4150453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4150453 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 4150453 g4150453 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4414 + 1: 3^2 | 17657+1.
theorem k54_2207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4414 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4414 = (2 ^ 200) ^ 22 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17657 : 17657 ∈ P := S2 17657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657 g17657 (by norm_num)

-- 2^4426 + 1: 7 | 398341+1 and 7 | 1513693+1.
theorem k54_2213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4426 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4426 = (2 ^ 200) ^ 22 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398341 : 398341 ∈ P := S2 398341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 398341 (by norm_num))
  have g1513693 : 1513693 ∈ P := S2 1513693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1513693 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 398341 g398341 1513693 g1513693 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4442 + 1: 3^2 | 7658009+1.
theorem k54_2221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4442 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4442 = (2 ^ 200) ^ 22 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7658009 : 7658009 ∈ P := S2 7658009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7658009 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7658009 g7658009 (by norm_num)

-- 2^4474 + 1: 3^2 | 393713+1.
theorem k54_2237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4474 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4474 = (2 ^ 200) ^ 22 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g393713 : 393713 ∈ P := S2 393713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 393713 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 393713 g393713 (by norm_num)

-- 2^4478 + 1: 3^2 | 626921+1.
theorem k54_2239 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4478 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4478 = (2 ^ 200) ^ 22 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g626921 : 626921 ∈ P := S2 626921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 626921 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 626921 g626921 (by norm_num)

-- 2^4486 + 1: 3^2 | 1709+1.
theorem k54_2243 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4486 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4486 = (2 ^ 200) ^ 22 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g71777 : 71777 ∈ P := S2 71777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71777 (by norm_num))
  have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 71777 g71777 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)

-- 2^4502 + 1: 3^2 | 71+1.
theorem k54_2251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4502 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4502 = (2 ^ 200) ^ 22 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g837373 : 837373 ∈ P := S2 837373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 837373 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 837373 g837373 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- 2^4538 + 1: 3 | 63533+1 and 3 | 10589+1.
theorem k54_2269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4538 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4538 = (2 ^ 200) ^ 22 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g63533 : 63533 ∈ P := S2 63533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63533 (by norm_num))
  have g10589 : 10589 ∈ P := S1 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 10589 g10589 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4546 + 1: 3^2 | 593+1.
theorem k54_2273 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4546 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4546 = (2 ^ 200) ^ 22 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27277 : 27277 ∈ P := S2 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
  have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)

-- 2^4562 + 1: 7 | 164233+1 and 7 | 11731+1.
theorem k54_2281 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4562 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4562 = (2 ^ 200) ^ 22 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g164233 : 164233 ∈ P := S2 164233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164233 (by norm_num))
  have g11731 : 11731 ∈ P := S1 11731 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 11731 g11731 (by norm_num) (by norm_num)) (by norm_num)

-- 2^13722 + 1: 7 | 13+1 and 7 | 349+1.
theorem k54x3_2287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 13722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 13722 = (2 ^ 200) ^ 68 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13 (by norm_num))
  have g603769 : 603769 ∈ P := S2 603769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 603769 (by norm_num))
  have g349 : 349 ∈ P := S1 349 (by norm_num) (by norm_num) (hnz (by norm_num)) 603769 g603769 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 349 g349 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4586 + 1: 3 | 9173+1 and 3 | 11+1.
theorem k54_2293 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4586 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4586 = (2 ^ 200) ^ 22 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9173 : 9173 ∈ P := S2 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4594 + 1: 3^2 | 71+1.
theorem k54_2297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4594 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4594 = (2 ^ 200) ^ 22 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g275641 : 275641 ∈ P := S2 275641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275641 (by norm_num))
  have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 275641 g275641 (by norm_num)
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- 2^4618 + 1: 3^2 | 32326001+1.
theorem k54_2309 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4618 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4618 = (2 ^ 200) ^ 23 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32326001 : 32326001 ∈ P := S2 32326001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32326001 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32326001 g32326001 (by norm_num)

-- 2^4622 + 1: 3^2 | 64709+1.
theorem k54_2311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4622 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4622 = (2 ^ 200) ^ 23 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g64709 : 64709 ∈ P := S2 64709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64709 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64709 g64709 (by norm_num)

-- 2^4666 + 1: 3^2 | 251+1.
theorem k54_2333 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4666 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4666 = (2 ^ 200) ^ 23 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g363949 : 363949 ∈ P := S2 363949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363949 (by norm_num))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 363949 g363949 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- 2^6530 + 1: 3 | 41+1 and 3 | 639941+1.
theorem k54x5_653 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 6530 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 6530 = (2 ^ 200) ^ 32 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g639941 : 639941 ∈ P := S2 639941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 639941 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 639941 g639941 (by norm_num) (by norm_num)) (by norm_num)

-- 2^6830 + 1: 3 | 41+1 and 3 | 95621+1.
theorem k54x5_683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 6830 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 6830 = (2 ^ 200) ^ 34 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g95621 : 95621 ∈ P := S2 95621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95621 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 95621 g95621 (by norm_num) (by norm_num)) (by norm_num)

-- 2^8210 + 1: 3 | 41+1 and 3 | 16421+1.
theorem k54x5_821 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 8210 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 8210 = (2 ^ 200) ^ 41 * 2 ^ 10 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 10 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g16421 : 16421 ∈ P := S2 16421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16421 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 16421 g16421 (by norm_num) (by norm_num)) (by norm_num)

-- 2^9770 + 1: 3 | 41+1 and 3 | 19541+1.
theorem k54x5_977 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9770 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9770 = (2 ^ 200) ^ 48 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g19541 : 19541 ∈ P := S2 19541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19541 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 19541 g19541 (by norm_num) (by norm_num)) (by norm_num)

-- 2^9830 + 1: 3 | 41+1 and 3 | 19661+1.
theorem k54x5_983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 9830 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 9830 = (2 ^ 200) ^ 49 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g19661 : 19661 ∈ P := S2 19661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19661 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 19661 g19661 (by norm_num) (by norm_num)) (by norm_num)

-- 2^10210 + 1: 7 | 41+1 and 7 | 1102681+1.
theorem k54x5_1021 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10210 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10210 = (2 ^ 200) ^ 51 * 2 ^ 10 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 10 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1102681 : 1102681 ∈ P := S2 1102681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1102681 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1102681 g1102681 (by norm_num) (by norm_num)) (by norm_num)

-- 2^10610 + 1: 3^2 | 21221+1.
theorem k54x5_1061 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 10610 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 10610 = (2 ^ 200) ^ 53 * 2 ^ 10 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 10 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g21221 : 21221 ∈ P := S2 21221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21221 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21221 g21221 (by norm_num)

-- 2^11530 + 1: 7 | 41+1 and 7 | 1106881+1.
theorem k54x5_1153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 11530 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 11530 = (2 ^ 200) ^ 57 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1106881 : 1106881 ∈ P := S2 1106881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1106881 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1106881 g1106881 (by norm_num) (by norm_num)) (by norm_num)

-- 2^12770 + 1: 3^2 | 25541+1.
theorem k54x5_1277 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12770 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12770 = (2 ^ 200) ^ 63 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25541 : 25541 ∈ P := S2 25541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25541 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 25541 g25541 (by norm_num)

-- 2^12790 + 1: 7 | 41+1 and 7 | 41047+1.
theorem k54x5_1279 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12790 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12790 = (2 ^ 200) ^ 63 * 2 ^ 190 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 190 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g3530041 : 3530041 ∈ P := S2 3530041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3530041 (by norm_num))
  have g41047 : 41047 ∈ P := S1 41047 (by norm_num) (by norm_num) (hnz (by norm_num)) 3530041 g3530041 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 41047 g41047 (by norm_num) (by norm_num)) (by norm_num)

-- 2^12910 + 1: 3 | 41+1 and 3 | 11+1.
theorem k54x5_1291 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 12910 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 12910 = (2 ^ 200) ^ 64 * 2 ^ 110 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 110 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g2633641 : 2633641 ∈ P := S2 2633641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2633641 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2633641 g2633641 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^13730 + 1: 3 | 41+1 and 3 | 109841+1.
theorem k54x5_1373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 13730 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 13730 = (2 ^ 200) ^ 68 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g109841 : 109841 ∈ P := S2 109841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109841 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 109841 g109841 (by norm_num) (by norm_num)) (by norm_num)

-- 2^14230 + 1: 3 | 41+1 and 3 | 5693+1.
theorem k54x5_1423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 14230 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 14230 = (2 ^ 200) ^ 71 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g5693 : 5693 ∈ P := S2 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5693 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 5693 g5693 (by norm_num) (by norm_num)) (by norm_num)

-- 2^14330 + 1: 3 | 41+1 and 3 | 28661+1.
theorem k54x5_1433 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 14330 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 14330 = (2 ^ 200) ^ 71 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g28661 : 28661 ∈ P := S2 28661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28661 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 28661 g28661 (by norm_num) (by norm_num)) (by norm_num)

-- 2^15230 + 1: 3 | 41+1 and 3 | 852881+1.
theorem k54x5_1523 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 15230 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 15230 = (2 ^ 200) ^ 76 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g852881 : 852881 ∈ P := S2 852881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 852881 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 852881 g852881 (by norm_num) (by norm_num)) (by norm_num)

-- 2^15310 + 1: 7 | 41+1 and 7 | 55117+1.
theorem k54x5_1531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 15310 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 15310 = (2 ^ 200) ^ 76 * 2 ^ 110 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 110 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g55117 : 55117 ∈ P := S2 55117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55117 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 55117 g55117 (by norm_num) (by norm_num)) (by norm_num)

-- 2^15590 + 1: 3 | 41+1 and 3 | 31181+1.
theorem k54x5_1559 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 15590 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 15590 = (2 ^ 200) ^ 77 * 2 ^ 190 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 190 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g31181 : 31181 ∈ P := S2 31181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31181 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 31181 g31181 (by norm_num) (by norm_num)) (by norm_num)

-- 2^16130 + 1: 3 | 41+1 and 3 | 32261+1.
theorem k54x5_1613 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 16130 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 16130 = (2 ^ 200) ^ 80 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g32261 : 32261 ∈ P := S2 32261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32261 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 32261 g32261 (by norm_num) (by norm_num)) (by norm_num)

-- 2^16370 + 1: 7 | 41+1 and 7 | 15381253+1.
theorem k54x5_1637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 16370 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 16370 = (2 ^ 200) ^ 81 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g15381253 : 15381253 ∈ P := S2 15381253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15381253 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 15381253 g15381253 (by norm_num) (by norm_num)) (by norm_num)

-- 2^17230 + 1: 41 | 2^17230+1 and 41 | 163+1.
theorem k54x5_1723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 17230 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 17230 = (2 ^ 200) ^ 86 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10338001 : 10338001 ∈ P := S2 10338001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10338001 (by norm_num))
  have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 10338001 g10338001 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
  exact S4 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num)) 163 g163 (by norm_num)

-- 2^17590 + 1: 3^2 | 251+1.
theorem k54x5_1759 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 17590 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 17590 = (2 ^ 200) ^ 87 * 2 ^ 190 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 190 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4854841 : 4854841 ∈ P := S2 4854841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4854841 (by norm_num))
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 4854841 g4854841 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- 2^17870 + 1: 3 | 41+1 and 3 | 132953+1.
theorem k54x5_1787 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 17870 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 17870 = (2 ^ 200) ^ 89 * 2 ^ 70 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 70 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1329529 : 1329529 ∈ P := S2 1329529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1329529 (by norm_num))
  have g132953 : 132953 ∈ P := S1 132953 (by norm_num) (by norm_num) (hnz (by norm_num)) 1329529 g1329529 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 132953 g132953 (by norm_num) (by norm_num)) (by norm_num)

-- 2^18710 + 1: 7 | 41+1 and 7 | 13+1.
theorem k54x5_1871 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 18710 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 18710 = (2 ^ 200) ^ 93 * 2 ^ 110 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 110 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g22453 : 22453 ∈ P := S2 22453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22453 (by norm_num))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 22453 g22453 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)

-- 2^18770 + 1: 3^2 | 262781+1.
theorem k54x5_1877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 18770 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 18770 = (2 ^ 200) ^ 93 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 93 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g262781 : 262781 ∈ P := S2 262781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 262781 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 262781 g262781 (by norm_num)

-- 2^19070 + 1: 3 | 41+1 and 3 | 113+1.
theorem k54x5_1907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19070 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19070 = (2 ^ 200) ^ 95 * 2 ^ 70 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 70 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1807837 : 1807837 ∈ P := S2 1807837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1807837 (by norm_num))
  have g903919 : 903919 ∈ P := S1 903919 (by norm_num) (by norm_num) (hnz (by norm_num)) 1807837 g1807837 (by norm_num)
  have g11299 : 11299 ∈ P := S1 11299 (by norm_num) (by norm_num) (hnz (by norm_num)) 903919 g903919 (by norm_num)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 11299 g11299 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 113 g113 (by norm_num) (by norm_num)) (by norm_num)

-- 2^19130 + 1: 3 | 41+1 and 3 | 38261+1.
theorem k54x5_1913 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19130 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19130 = (2 ^ 200) ^ 95 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g38261 : 38261 ∈ P := S2 38261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38261 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 38261 g38261 (by norm_num) (by norm_num)) (by norm_num)

-- 2^19730 + 1: 3 | 41+1 and 3 | 39461+1.
theorem k54x5_1973 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19730 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19730 = (2 ^ 200) ^ 98 * 2 ^ 130 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 130 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g39461 : 39461 ∈ P := S2 39461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39461 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 39461 g39461 (by norm_num) (by norm_num)) (by norm_num)

-- 2^19790 + 1: 3^2 | 39581+1.
theorem k54x5_1979 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19790 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19790 = (2 ^ 200) ^ 98 * 2 ^ 190 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 190 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g39581 : 39581 ∈ P := S2 39581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39581 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 39581 g39581 (by norm_num)

-- 2^19970 + 1: 7 | 41+1 and 7 | 1437841+1.
theorem k54x5_1997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19970 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19970 = (2 ^ 200) ^ 99 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1437841 : 1437841 ∈ P := S2 1437841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1437841 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1437841 g1437841 (by norm_num) (by norm_num)) (by norm_num)

-- 2^19990 + 1: 3 | 41+1 and 3 | 11+1.
theorem k54x5_1999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 19990 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 19990 = (2 ^ 200) ^ 99 * 2 ^ 190 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 190 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g1079461 : 1079461 ∈ P := S2 1079461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1079461 (by norm_num))
  have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 1079461 g1079461 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 373 g373 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^20030 + 1: 3^2 | 17+1.
theorem k54x5_2003 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 20030 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 20030 = (2 ^ 200) ^ 100 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g29444101 : 29444101 ∈ P := S2 29444101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29444101 (by norm_num))
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 29444101 g29444101 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

-- 2^20870 + 1: 3 | 41+1 and 3 | 29+1.
theorem k54x5_2087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 20870 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 20870 = (2 ^ 200) ^ 104 * 2 ^ 70 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 70 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g22038721 : 22038721 ∈ P := S2 22038721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22038721 (by norm_num))
  have g11019361 : 11019361 ∈ P := S1 11019361 (by norm_num) (by norm_num) (hnz (by norm_num)) 22038721 g22038721 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 11019361 g11019361 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- 2^22030 + 1: 11^2 | 660901+1.
theorem k54x5_2203 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 22030 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 22030 = (2 ^ 200) ^ 110 * 2 ^ 30 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 30 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g660901 : 660901 ∈ P := S2 660901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 660901 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 660901 g660901 (by norm_num)

-- 2^22670 + 1: 3^2 | 45341+1.
theorem k54x5_2267 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 22670 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 22670 = (2 ^ 200) ^ 113 * 2 ^ 70 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 70 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45341 : 45341 ∈ P := S2 45341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45341 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45341 g45341 (by norm_num)

-- 2^4678 + 1: 7 | 28069+1 and 7 | 355529+1.
theorem k54_2339 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4678 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4678 = (2 ^ 200) ^ 23 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g28069 : 28069 ∈ P := S2 28069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28069 (by norm_num))
  have g355529 : 355529 ∈ P := S2 355529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 355529 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28069 g28069 355529 g355529 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4682 + 1: 3 | 1161137+1 and 3 | 11+1.
theorem k54_2341 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4682 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4682 = (2 ^ 200) ^ 23 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1161137 : 1161137 ∈ P := S2 1161137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161137 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4694 + 1: 79 | 157+1 and 79 | 628997+1.
theorem k54_2347 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4694 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4694 = (2 ^ 200) ^ 23 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g628997 : 628997 ∈ P := S2 628997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628997 (by norm_num))
  exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 628997 g628997 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4702 + 1: 3 | 19936481+1 and 3 | 25391+1.
theorem k54_2351 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4702 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4702 = (2 ^ 200) ^ 23 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19936481 : 19936481 ∈ P := S2 19936481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19936481 (by norm_num))
  have g253909 : 253909 ∈ P := S2 253909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 253909 (by norm_num))
  have g25391 : 25391 ∈ P := S1 25391 (by norm_num) (by norm_num) (hnz (by norm_num)) 253909 g253909 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19936481 g19936481 25391 g25391 (by norm_num) (by norm_num)) (by norm_num)

-- 2^23570 + 1: 3 | 41+1 and 3 | 11785001+1.
theorem k54x5_2357 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 23570 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 23570 = (2 ^ 200) ^ 117 * 2 ^ 170 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 170 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g11785001 : 11785001 ∈ P := S2 11785001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11785001 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 11785001 g11785001 (by norm_num) (by norm_num)) (by norm_num)

-- 2^4742 + 1: 3^2 | 3509081+1.
theorem k54_2371 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4742 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4742 = (2 ^ 200) ^ 23 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3509081 : 3509081 ∈ P := S2 3509081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3509081 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3509081 g3509081 (by norm_num)

-- 2^4754 + 1: 3 | 237701+1 and 3 | 173+1.
theorem k54_2377 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4754 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4754 = (2 ^ 200) ^ 23 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g237701 : 237701 ∈ P := S2 237701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237701 (by norm_num))
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 173 g173 (by norm_num) (by norm_num)) (by norm_num)

-- 2^23810 + 1: 7 | 41+1 and 7 | 139+1.
theorem k54x5_2381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 23810 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 23810 = (2 ^ 200) ^ 119 * 2 ^ 10 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 10 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41 : 41 ∈ P := S2 41 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41 (by norm_num))
  have g36000721 : 36000721 ∈ P := S2 36000721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36000721 (by norm_num))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 36000721 g36000721 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 139 g139 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem s54x3_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_601 hP E (tpd (d := 1202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_653 hP E (tpd (d := 3918) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_683 hP E (tpd (d := 4098) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_751 hP E (tpd (d := 1502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_811 hP E (tpd (d := 1622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_821 hP E (tpd (d := 4926) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_967 hP E (tpd (d := 1934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_977 hP E (tpd (d := 5862) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_983 hP E (tpd (d := 5898) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_991 hP E (tpd (d := 1982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1009 hP E (tpd (d := 2018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1019 hP E (tpd (d := 2038) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1021 hP E (tpd (d := 6126) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1031 hP E (tpd (d := 2062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1033 hP E (tpd (d := 2066) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1039 hP E (tpd (d := 2078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1049 hP E (tpd (d := 2098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1051 hP E (tpd (d := 2102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1063 hP E (tpd (d := 2126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1069 hP E (tpd (d := 2138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1087 hP E (tpd (d := 2174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1091 hP E (tpd (d := 2182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1093 hP E (tpd (d := 2186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1097 hP E (tpd (d := 2194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1103 hP E (tpd (d := 2206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1109 hP E (tpd (d := 2218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1117 hP E (tpd (d := 2234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1123 hP E (tpd (d := 2246) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1129 hP E (tpd (d := 2258) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1151 hP E (tpd (d := 2302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1153 hP E (tpd (d := 6918) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1163 hP E (tpd (d := 2326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1171 hP E (tpd (d := 2342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1181 hP E (tpd (d := 2362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1187 hP E (tpd (d := 2374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1193 hP E (tpd (d := 7158) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1201 hP E (tpd (d := 2402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1213 hP E (tpd (d := 7278) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1217 hP E (tpd (d := 2434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1223 hP E (tpd (d := 2446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1229 hP E (tpd (d := 2458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1231 hP E (tpd (d := 2462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1237 hP E (tpd (d := 2474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1249 hP E (tpd (d := 2498) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1259 hP E (tpd (d := 2518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1277 hP E (tpd (d := 7662) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1279 hP E (tpd (d := 7674) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1283 hP E (tpd (d := 2566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1289 hP E (tpd (d := 2578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1291 hP E (tpd (d := 7746) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1297 hP E (tpd (d := 2594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1301 hP E (tpd (d := 2602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1303 hP E (tpd (d := 2606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1307 hP E (tpd (d := 2614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1319 hP E (tpd (d := 2638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1321 hP E (tpd (d := 7926) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1327 hP E (tpd (d := 2654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1361 hP E (tpd (d := 2722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1367 hP E (tpd (d := 2734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1373 hP E (tpd (d := 8238) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1381 hP E (tpd (d := 2762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1399 hP E (tpd (d := 2798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1409 hP E (tpd (d := 2818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1423 hP E (tpd (d := 8538) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1427 hP E (tpd (d := 2854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1429 hP E (tpd (d := 2858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1439 hP E (tpd (d := 2878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1447 hP E (tpd (d := 8682) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1451 hP E (tpd (d := 2902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1453 hP E (tpd (d := 2906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1459 hP E (tpd (d := 8754) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1471 hP E (tpd (d := 2942) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1481 hP E (tpd (d := 2962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1483 hP E (tpd (d := 2966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1487 hP E (tpd (d := 2974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1489 hP E (tpd (d := 2978) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1493 hP E (tpd (d := 2986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1499 hP E (tpd (d := 8994) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1511 hP E (tpd (d := 3022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1523 hP E (tpd (d := 9138) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1531 hP E (tpd (d := 9186) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1543 hP E (tpd (d := 3086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1549 hP E (tpd (d := 3098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1553 hP E (tpd (d := 9318) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1559 hP E (tpd (d := 9354) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1567 hP E (tpd (d := 3134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1571 hP E (tpd (d := 3142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1579 hP E (tpd (d := 3158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1583 hP E (tpd (d := 3166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1597 hP E (tpd (d := 3194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1601 hP E (tpd (d := 3202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1607 hP E (tpd (d := 3214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1609 hP E (tpd (d := 3218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1613 hP E (tpd (d := 9678) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1619 hP E (tpd (d := 3238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1621 hP E (tpd (d := 3242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1627 hP E (tpd (d := 3254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1637 hP E (tpd (d := 9822) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1657 hP E (tpd (d := 3314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1663 hP E (tpd (d := 3326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({1667, 1669, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1667 hP E (tpd (d := 3334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1669 hP E (tpd (d := 10014) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1693 hP E (tpd (d := 3386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1697 hP E (tpd (d := 3394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1699 hP E (tpd (d := 3398) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1709 hP E (tpd (d := 3418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1721 hP E (tpd (d := 3442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1733 hP E (tpd (d := 3466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1747 hP E (tpd (d := 3494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1753 hP E (tpd (d := 3506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1759 hP E (tpd (d := 10554) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1777 hP E (tpd (d := 3554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1783 hP E (tpd (d := 3566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1787 hP E (tpd (d := 10722) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1789 hP E (tpd (d := 3578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1801 hP E (tpd (d := 10806) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1811 hP E (tpd (d := 3622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1823 hP E (tpd (d := 3646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1831 hP E (tpd (d := 3662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1847 hP E (tpd (d := 3694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1861 hP E (tpd (d := 3722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1867 hP E (tpd (d := 3734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1871 hP E (tpd (d := 11226) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1873 hP E (tpd (d := 3746) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1877 hP E (tpd (d := 11262) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1879 hP E (tpd (d := 3758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1889 hP E (tpd (d := 3778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1907 hP E (tpd (d := 11442) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1913 hP E (tpd (d := 11478) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1931 hP E (tpd (d := 3862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1933 hP E (tpd (d := 3866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1949 hP E (tpd (d := 3898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1951 hP E (tpd (d := 3902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1973 hP E (tpd (d := 11838) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1979 hP E (tpd (d := 11874) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1987 hP E (tpd (d := 3974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1993 hP E (tpd (d := 3986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1997 hP E (tpd (d := 11982) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_1999 hP E (tpd (d := 11994) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2003 hP E (tpd (d := 12018) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2011 hP E (tpd (d := 4022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2017 hP E (tpd (d := 4034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2027 hP E (tpd (d := 4054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2029 hP E (tpd (d := 4058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2039 hP E (tpd (d := 4078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2063 hP E (tpd (d := 4126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2069 hP E (tpd (d := 4138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2081 hP E (tpd (d := 4162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2083 hP E (tpd (d := 4166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2089 hP E (tpd (d := 4178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({2099, 2111, 2113, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2287, 2293, 2297, 2309} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_2099 hP E (tpd (d := 4198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2111 hP E (tpd (d := 4222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2113 hP E (tpd (d := 12678) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2131 hP E (tpd (d := 4262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2137 hP E (tpd (d := 4274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2141 hP E (tpd (d := 4282) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2143 hP E (tpd (d := 4286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2153 hP E (tpd (d := 4306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2161 hP E (tpd (d := 12966) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2179 hP E (tpd (d := 13074) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2203 hP E (tpd (d := 13218) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2207 hP E (tpd (d := 4414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2213 hP E (tpd (d := 4426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2221 hP E (tpd (d := 4442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2237 hP E (tpd (d := 4474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2239 hP E (tpd (d := 4478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2243 hP E (tpd (d := 4486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2251 hP E (tpd (d := 4502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2269 hP E (tpd (d := 4538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2273 hP E (tpd (d := 4546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2281 hP E (tpd (d := 4562) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x3_2287 hP E (tpd (d := 13722) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2293 hP E (tpd (d := 4586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2297 hP E (tpd (d := 4594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2309 hP E (tpd (d := 4618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x3_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({2311, 2333} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact k54_2311 hP E (tpd (d := 4622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2333 hP E (tpd (d := 4666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem s54x3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 3 ∣ m) :
    ∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2113, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333} : Finset ℕ), ¬ q ∣ m := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s54x3_0 hP E h4 hm 601 (by simp)
  · exact s54x3_0 hP E h4 hm 653 (by simp)
  · exact s54x3_0 hP E h4 hm 683 (by simp)
  · exact s54x3_0 hP E h4 hm 751 (by simp)
  · exact s54x3_0 hP E h4 hm 811 (by simp)
  · exact s54x3_0 hP E h4 hm 821 (by simp)
  · exact s54x3_0 hP E h4 hm 967 (by simp)
  · exact s54x3_0 hP E h4 hm 977 (by simp)
  · exact s54x3_0 hP E h4 hm 983 (by simp)
  · exact s54x3_0 hP E h4 hm 991 (by simp)
  · exact s54x3_0 hP E h4 hm 1009 (by simp)
  · exact s54x3_0 hP E h4 hm 1019 (by simp)
  · exact s54x3_0 hP E h4 hm 1021 (by simp)
  · exact s54x3_0 hP E h4 hm 1031 (by simp)
  · exact s54x3_0 hP E h4 hm 1033 (by simp)
  · exact s54x3_0 hP E h4 hm 1039 (by simp)
  · exact s54x3_0 hP E h4 hm 1049 (by simp)
  · exact s54x3_0 hP E h4 hm 1051 (by simp)
  · exact s54x3_0 hP E h4 hm 1063 (by simp)
  · exact s54x3_0 hP E h4 hm 1069 (by simp)
  · exact s54x3_0 hP E h4 hm 1087 (by simp)
  · exact s54x3_0 hP E h4 hm 1091 (by simp)
  · exact s54x3_0 hP E h4 hm 1093 (by simp)
  · exact s54x3_0 hP E h4 hm 1097 (by simp)
  · exact s54x3_0 hP E h4 hm 1103 (by simp)
  · exact s54x3_1 hP E h4 hm 1109 (by simp)
  · exact s54x3_1 hP E h4 hm 1117 (by simp)
  · exact s54x3_1 hP E h4 hm 1123 (by simp)
  · exact s54x3_1 hP E h4 hm 1129 (by simp)
  · exact s54x3_1 hP E h4 hm 1151 (by simp)
  · exact s54x3_1 hP E h4 hm 1153 (by simp)
  · exact s54x3_1 hP E h4 hm 1163 (by simp)
  · exact s54x3_1 hP E h4 hm 1171 (by simp)
  · exact s54x3_1 hP E h4 hm 1181 (by simp)
  · exact s54x3_1 hP E h4 hm 1187 (by simp)
  · exact s54x3_1 hP E h4 hm 1193 (by simp)
  · exact s54x3_1 hP E h4 hm 1201 (by simp)
  · exact s54x3_1 hP E h4 hm 1213 (by simp)
  · exact s54x3_1 hP E h4 hm 1217 (by simp)
  · exact s54x3_1 hP E h4 hm 1223 (by simp)
  · exact s54x3_1 hP E h4 hm 1229 (by simp)
  · exact s54x3_1 hP E h4 hm 1231 (by simp)
  · exact s54x3_1 hP E h4 hm 1237 (by simp)
  · exact s54x3_1 hP E h4 hm 1249 (by simp)
  · exact s54x3_1 hP E h4 hm 1259 (by simp)
  · exact s54x3_1 hP E h4 hm 1277 (by simp)
  · exact s54x3_1 hP E h4 hm 1279 (by simp)
  · exact s54x3_1 hP E h4 hm 1283 (by simp)
  · exact s54x3_1 hP E h4 hm 1289 (by simp)
  · exact s54x3_1 hP E h4 hm 1291 (by simp)
  · exact s54x3_2 hP E h4 hm 1297 (by simp)
  · exact s54x3_2 hP E h4 hm 1301 (by simp)
  · exact s54x3_2 hP E h4 hm 1303 (by simp)
  · exact s54x3_2 hP E h4 hm 1307 (by simp)
  · exact s54x3_2 hP E h4 hm 1319 (by simp)
  · exact s54x3_2 hP E h4 hm 1321 (by simp)
  · exact s54x3_2 hP E h4 hm 1327 (by simp)
  · exact s54x3_2 hP E h4 hm 1361 (by simp)
  · exact s54x3_2 hP E h4 hm 1367 (by simp)
  · exact s54x3_2 hP E h4 hm 1373 (by simp)
  · exact s54x3_2 hP E h4 hm 1381 (by simp)
  · exact s54x3_2 hP E h4 hm 1399 (by simp)
  · exact s54x3_2 hP E h4 hm 1409 (by simp)
  · exact s54x3_2 hP E h4 hm 1423 (by simp)
  · exact s54x3_2 hP E h4 hm 1427 (by simp)
  · exact s54x3_2 hP E h4 hm 1429 (by simp)
  · exact s54x3_2 hP E h4 hm 1439 (by simp)
  · exact s54x3_2 hP E h4 hm 1447 (by simp)
  · exact s54x3_2 hP E h4 hm 1451 (by simp)
  · exact s54x3_2 hP E h4 hm 1453 (by simp)
  · exact s54x3_2 hP E h4 hm 1459 (by simp)
  · exact s54x3_2 hP E h4 hm 1471 (by simp)
  · exact s54x3_2 hP E h4 hm 1481 (by simp)
  · exact s54x3_2 hP E h4 hm 1483 (by simp)
  · exact s54x3_2 hP E h4 hm 1487 (by simp)
  · exact s54x3_3 hP E h4 hm 1489 (by simp)
  · exact s54x3_3 hP E h4 hm 1493 (by simp)
  · exact s54x3_3 hP E h4 hm 1499 (by simp)
  · exact s54x3_3 hP E h4 hm 1511 (by simp)
  · exact s54x3_3 hP E h4 hm 1523 (by simp)
  · exact s54x3_3 hP E h4 hm 1531 (by simp)
  · exact s54x3_3 hP E h4 hm 1543 (by simp)
  · exact s54x3_3 hP E h4 hm 1549 (by simp)
  · exact s54x3_3 hP E h4 hm 1553 (by simp)
  · exact s54x3_3 hP E h4 hm 1559 (by simp)
  · exact s54x3_3 hP E h4 hm 1567 (by simp)
  · exact s54x3_3 hP E h4 hm 1571 (by simp)
  · exact s54x3_3 hP E h4 hm 1579 (by simp)
  · exact s54x3_3 hP E h4 hm 1583 (by simp)
  · exact s54x3_3 hP E h4 hm 1597 (by simp)
  · exact s54x3_3 hP E h4 hm 1601 (by simp)
  · exact s54x3_3 hP E h4 hm 1607 (by simp)
  · exact s54x3_3 hP E h4 hm 1609 (by simp)
  · exact s54x3_3 hP E h4 hm 1613 (by simp)
  · exact s54x3_3 hP E h4 hm 1619 (by simp)
  · exact s54x3_3 hP E h4 hm 1621 (by simp)
  · exact s54x3_3 hP E h4 hm 1627 (by simp)
  · exact s54x3_3 hP E h4 hm 1637 (by simp)
  · exact s54x3_3 hP E h4 hm 1657 (by simp)
  · exact s54x3_3 hP E h4 hm 1663 (by simp)
  · exact s54x3_4 hP E h4 hm 1667 (by simp)
  · exact s54x3_4 hP E h4 hm 1669 (by simp)
  · exact s54x3_4 hP E h4 hm 1693 (by simp)
  · exact s54x3_4 hP E h4 hm 1697 (by simp)
  · exact s54x3_4 hP E h4 hm 1699 (by simp)
  · exact s54x3_4 hP E h4 hm 1709 (by simp)
  · exact s54x3_4 hP E h4 hm 1721 (by simp)
  · exact s54x3_4 hP E h4 hm 1733 (by simp)
  · exact s54x3_4 hP E h4 hm 1747 (by simp)
  · exact s54x3_4 hP E h4 hm 1753 (by simp)
  · exact s54x3_4 hP E h4 hm 1759 (by simp)
  · exact s54x3_4 hP E h4 hm 1777 (by simp)
  · exact s54x3_4 hP E h4 hm 1783 (by simp)
  · exact s54x3_4 hP E h4 hm 1787 (by simp)
  · exact s54x3_4 hP E h4 hm 1789 (by simp)
  · exact s54x3_4 hP E h4 hm 1801 (by simp)
  · exact s54x3_4 hP E h4 hm 1811 (by simp)
  · exact s54x3_4 hP E h4 hm 1823 (by simp)
  · exact s54x3_4 hP E h4 hm 1831 (by simp)
  · exact s54x3_4 hP E h4 hm 1847 (by simp)
  · exact s54x3_4 hP E h4 hm 1861 (by simp)
  · exact s54x3_4 hP E h4 hm 1867 (by simp)
  · exact s54x3_4 hP E h4 hm 1871 (by simp)
  · exact s54x3_4 hP E h4 hm 1873 (by simp)
  · exact s54x3_4 hP E h4 hm 1877 (by simp)
  · exact s54x3_5 hP E h4 hm 1879 (by simp)
  · exact s54x3_5 hP E h4 hm 1889 (by simp)
  · exact s54x3_5 hP E h4 hm 1907 (by simp)
  · exact s54x3_5 hP E h4 hm 1913 (by simp)
  · exact s54x3_5 hP E h4 hm 1931 (by simp)
  · exact s54x3_5 hP E h4 hm 1933 (by simp)
  · exact s54x3_5 hP E h4 hm 1949 (by simp)
  · exact s54x3_5 hP E h4 hm 1951 (by simp)
  · exact s54x3_5 hP E h4 hm 1973 (by simp)
  · exact s54x3_5 hP E h4 hm 1979 (by simp)
  · exact s54x3_5 hP E h4 hm 1987 (by simp)
  · exact s54x3_5 hP E h4 hm 1993 (by simp)
  · exact s54x3_5 hP E h4 hm 1997 (by simp)
  · exact s54x3_5 hP E h4 hm 1999 (by simp)
  · exact s54x3_5 hP E h4 hm 2003 (by simp)
  · exact s54x3_5 hP E h4 hm 2011 (by simp)
  · exact s54x3_5 hP E h4 hm 2017 (by simp)
  · exact s54x3_5 hP E h4 hm 2027 (by simp)
  · exact s54x3_5 hP E h4 hm 2029 (by simp)
  · exact s54x3_5 hP E h4 hm 2039 (by simp)
  · exact s54x3_5 hP E h4 hm 2063 (by simp)
  · exact s54x3_5 hP E h4 hm 2069 (by simp)
  · exact s54x3_5 hP E h4 hm 2081 (by simp)
  · exact s54x3_5 hP E h4 hm 2083 (by simp)
  · exact s54x3_5 hP E h4 hm 2089 (by simp)
  · exact s54x3_6 hP E h4 hm 2099 (by simp)
  · exact s54x3_6 hP E h4 hm 2111 (by simp)
  · exact s54x3_6 hP E h4 hm 2113 (by simp)
  · exact s54x3_6 hP E h4 hm 2131 (by simp)
  · exact s54x3_6 hP E h4 hm 2137 (by simp)
  · exact s54x3_6 hP E h4 hm 2141 (by simp)
  · exact s54x3_6 hP E h4 hm 2143 (by simp)
  · exact s54x3_6 hP E h4 hm 2153 (by simp)
  · exact s54x3_6 hP E h4 hm 2161 (by simp)
  · exact s54x3_6 hP E h4 hm 2179 (by simp)
  · exact s54x3_6 hP E h4 hm 2203 (by simp)
  · exact s54x3_6 hP E h4 hm 2207 (by simp)
  · exact s54x3_6 hP E h4 hm 2213 (by simp)
  · exact s54x3_6 hP E h4 hm 2221 (by simp)
  · exact s54x3_6 hP E h4 hm 2237 (by simp)
  · exact s54x3_6 hP E h4 hm 2239 (by simp)
  · exact s54x3_6 hP E h4 hm 2243 (by simp)
  · exact s54x3_6 hP E h4 hm 2251 (by simp)
  · exact s54x3_6 hP E h4 hm 2269 (by simp)
  · exact s54x3_6 hP E h4 hm 2273 (by simp)
  · exact s54x3_6 hP E h4 hm 2281 (by simp)
  · exact s54x3_6 hP E h4 hm 2287 (by simp)
  · exact s54x3_6 hP E h4 hm 2293 (by simp)
  · exact s54x3_6 hP E h4 hm 2297 (by simp)
  · exact s54x3_6 hP E h4 hm 2309 (by simp)
  · exact s54x3_7 hP E h4 hm 2311 (by simp)
  · exact s54x3_7 hP E h4 hm 2333 (by simp)

set_option maxHeartbeats 4000000 in
theorem s54x5_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_601 hP E (tpd (d := 1202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_653 hP E (tpd (d := 6530) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_683 hP E (tpd (d := 6830) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_751 hP E (tpd (d := 1502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_811 hP E (tpd (d := 1622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_821 hP E (tpd (d := 8210) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_967 hP E (tpd (d := 1934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_977 hP E (tpd (d := 9770) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_983 hP E (tpd (d := 9830) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_991 hP E (tpd (d := 1982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1009 hP E (tpd (d := 2018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1019 hP E (tpd (d := 2038) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1021 hP E (tpd (d := 10210) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1031 hP E (tpd (d := 2062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1033 hP E (tpd (d := 2066) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1039 hP E (tpd (d := 2078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1049 hP E (tpd (d := 2098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1051 hP E (tpd (d := 2102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1061 hP E (tpd (d := 10610) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1063 hP E (tpd (d := 2126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1069 hP E (tpd (d := 2138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1087 hP E (tpd (d := 2174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1091 hP E (tpd (d := 2182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1093 hP E (tpd (d := 2186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1097 hP E (tpd (d := 2194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1103 hP E (tpd (d := 2206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1109 hP E (tpd (d := 2218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1117 hP E (tpd (d := 2234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1123 hP E (tpd (d := 2246) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1129 hP E (tpd (d := 2258) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1151 hP E (tpd (d := 2302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1153 hP E (tpd (d := 11530) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1163 hP E (tpd (d := 2326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1171 hP E (tpd (d := 2342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1181 hP E (tpd (d := 2362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1187 hP E (tpd (d := 2374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1201 hP E (tpd (d := 2402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1217 hP E (tpd (d := 2434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1223 hP E (tpd (d := 2446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1229 hP E (tpd (d := 2458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1231 hP E (tpd (d := 2462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1237 hP E (tpd (d := 2474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1249 hP E (tpd (d := 2498) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1259 hP E (tpd (d := 2518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1277 hP E (tpd (d := 12770) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1279 hP E (tpd (d := 12790) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1283 hP E (tpd (d := 2566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1289 hP E (tpd (d := 2578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1291 hP E (tpd (d := 12910) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1297 hP E (tpd (d := 2594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({1301, 1303, 1307, 1319, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1301 hP E (tpd (d := 2602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1303 hP E (tpd (d := 2606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1307 hP E (tpd (d := 2614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1319 hP E (tpd (d := 2638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1327 hP E (tpd (d := 2654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1361 hP E (tpd (d := 2722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1367 hP E (tpd (d := 2734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1373 hP E (tpd (d := 13730) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1381 hP E (tpd (d := 2762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1399 hP E (tpd (d := 2798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1409 hP E (tpd (d := 2818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1423 hP E (tpd (d := 14230) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1427 hP E (tpd (d := 2854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1429 hP E (tpd (d := 2858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1433 hP E (tpd (d := 14330) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1439 hP E (tpd (d := 2878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1451 hP E (tpd (d := 2902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1453 hP E (tpd (d := 2906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1471 hP E (tpd (d := 2942) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1481 hP E (tpd (d := 2962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1483 hP E (tpd (d := 2966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1487 hP E (tpd (d := 2974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1489 hP E (tpd (d := 2978) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1493 hP E (tpd (d := 2986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1511 hP E (tpd (d := 3022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({1523, 1531, 1543, 1549, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1693, 1697, 1699, 1709} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54x5_1523 hP E (tpd (d := 15230) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1531 hP E (tpd (d := 15310) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1543 hP E (tpd (d := 3086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1549 hP E (tpd (d := 3098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1559 hP E (tpd (d := 15590) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1567 hP E (tpd (d := 3134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1571 hP E (tpd (d := 3142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1579 hP E (tpd (d := 3158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1583 hP E (tpd (d := 3166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1597 hP E (tpd (d := 3194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1601 hP E (tpd (d := 3202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1607 hP E (tpd (d := 3214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1609 hP E (tpd (d := 3218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1613 hP E (tpd (d := 16130) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1619 hP E (tpd (d := 3238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1621 hP E (tpd (d := 3242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1627 hP E (tpd (d := 3254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1637 hP E (tpd (d := 16370) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1657 hP E (tpd (d := 3314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1663 hP E (tpd (d := 3326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1667 hP E (tpd (d := 3334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1693 hP E (tpd (d := 3386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1697 hP E (tpd (d := 3394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1699 hP E (tpd (d := 3398) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1709 hP E (tpd (d := 3418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({1721, 1723, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1721 hP E (tpd (d := 3442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1723 hP E (tpd (d := 17230) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1733 hP E (tpd (d := 3466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1747 hP E (tpd (d := 3494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1753 hP E (tpd (d := 3506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1759 hP E (tpd (d := 17590) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1777 hP E (tpd (d := 3554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1783 hP E (tpd (d := 3566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1787 hP E (tpd (d := 17870) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1789 hP E (tpd (d := 3578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1811 hP E (tpd (d := 3622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1823 hP E (tpd (d := 3646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1831 hP E (tpd (d := 3662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1847 hP E (tpd (d := 3694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1861 hP E (tpd (d := 3722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1867 hP E (tpd (d := 3734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1871 hP E (tpd (d := 18710) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1873 hP E (tpd (d := 3746) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1877 hP E (tpd (d := 18770) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1879 hP E (tpd (d := 3758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1889 hP E (tpd (d := 3778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1907 hP E (tpd (d := 19070) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1913 hP E (tpd (d := 19130) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1931 hP E (tpd (d := 3862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1933 hP E (tpd (d := 3866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2131, 2137, 2141} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1949 hP E (tpd (d := 3898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1951 hP E (tpd (d := 3902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1973 hP E (tpd (d := 19730) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1979 hP E (tpd (d := 19790) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1987 hP E (tpd (d := 3974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1993 hP E (tpd (d := 3986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1997 hP E (tpd (d := 19970) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_1999 hP E (tpd (d := 19990) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2003 hP E (tpd (d := 20030) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2011 hP E (tpd (d := 4022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2017 hP E (tpd (d := 4034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2027 hP E (tpd (d := 4054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2029 hP E (tpd (d := 4058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2039 hP E (tpd (d := 4078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2063 hP E (tpd (d := 4126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2069 hP E (tpd (d := 4138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2081 hP E (tpd (d := 4162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2083 hP E (tpd (d := 4166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2087 hP E (tpd (d := 20870) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2089 hP E (tpd (d := 4178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2099 hP E (tpd (d := 4198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2111 hP E (tpd (d := 4222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2131 hP E (tpd (d := 4262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2137 hP E (tpd (d := 4274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2141 hP E (tpd (d := 4282) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({2143, 2153, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_2143 hP E (tpd (d := 4286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2153 hP E (tpd (d := 4306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2203 hP E (tpd (d := 22030) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2207 hP E (tpd (d := 4414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2213 hP E (tpd (d := 4426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2221 hP E (tpd (d := 4442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2237 hP E (tpd (d := 4474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2239 hP E (tpd (d := 4478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2243 hP E (tpd (d := 4486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2251 hP E (tpd (d := 4502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2267 hP E (tpd (d := 22670) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2269 hP E (tpd (d := 4538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2273 hP E (tpd (d := 4546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2281 hP E (tpd (d := 4562) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2293 hP E (tpd (d := 4586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2297 hP E (tpd (d := 4594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2309 hP E (tpd (d := 4618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2311 hP E (tpd (d := 4622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2333 hP E (tpd (d := 4666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2339 hP E (tpd (d := 4678) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2341 hP E (tpd (d := 4682) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2347 hP E (tpd (d := 4694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2351 hP E (tpd (d := 4702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2357 hP E (tpd (d := 23570) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2371 hP E (tpd (d := 4742) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54x5_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({2377, 2381} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact k54_2377 hP E (tpd (d := 4754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54x5_2381 hP E (tpd (d := 23810) (by have h' := mod_of_dvd_two_mod_four (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hm hd) (by norm_num) h4; norm_num at h'; exact h'))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem s54x5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 5 ∣ m) :
    ∀ q ∈ ({601, 653, 683, 751, 811, 821, 967, 977, 983, 991, 1009, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1523, 1531, 1543, 1549, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381} : Finset ℕ), ¬ q ∣ m := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s54x5_0 hP E h4 hm 601 (by simp)
  · exact s54x5_0 hP E h4 hm 653 (by simp)
  · exact s54x5_0 hP E h4 hm 683 (by simp)
  · exact s54x5_0 hP E h4 hm 751 (by simp)
  · exact s54x5_0 hP E h4 hm 811 (by simp)
  · exact s54x5_0 hP E h4 hm 821 (by simp)
  · exact s54x5_0 hP E h4 hm 967 (by simp)
  · exact s54x5_0 hP E h4 hm 977 (by simp)
  · exact s54x5_0 hP E h4 hm 983 (by simp)
  · exact s54x5_0 hP E h4 hm 991 (by simp)
  · exact s54x5_0 hP E h4 hm 1009 (by simp)
  · exact s54x5_0 hP E h4 hm 1019 (by simp)
  · exact s54x5_0 hP E h4 hm 1021 (by simp)
  · exact s54x5_0 hP E h4 hm 1031 (by simp)
  · exact s54x5_0 hP E h4 hm 1033 (by simp)
  · exact s54x5_0 hP E h4 hm 1039 (by simp)
  · exact s54x5_0 hP E h4 hm 1049 (by simp)
  · exact s54x5_0 hP E h4 hm 1051 (by simp)
  · exact s54x5_0 hP E h4 hm 1061 (by simp)
  · exact s54x5_0 hP E h4 hm 1063 (by simp)
  · exact s54x5_0 hP E h4 hm 1069 (by simp)
  · exact s54x5_0 hP E h4 hm 1087 (by simp)
  · exact s54x5_0 hP E h4 hm 1091 (by simp)
  · exact s54x5_0 hP E h4 hm 1093 (by simp)
  · exact s54x5_0 hP E h4 hm 1097 (by simp)
  · exact s54x5_1 hP E h4 hm 1103 (by simp)
  · exact s54x5_1 hP E h4 hm 1109 (by simp)
  · exact s54x5_1 hP E h4 hm 1117 (by simp)
  · exact s54x5_1 hP E h4 hm 1123 (by simp)
  · exact s54x5_1 hP E h4 hm 1129 (by simp)
  · exact s54x5_1 hP E h4 hm 1151 (by simp)
  · exact s54x5_1 hP E h4 hm 1153 (by simp)
  · exact s54x5_1 hP E h4 hm 1163 (by simp)
  · exact s54x5_1 hP E h4 hm 1171 (by simp)
  · exact s54x5_1 hP E h4 hm 1181 (by simp)
  · exact s54x5_1 hP E h4 hm 1187 (by simp)
  · exact s54x5_1 hP E h4 hm 1201 (by simp)
  · exact s54x5_1 hP E h4 hm 1217 (by simp)
  · exact s54x5_1 hP E h4 hm 1223 (by simp)
  · exact s54x5_1 hP E h4 hm 1229 (by simp)
  · exact s54x5_1 hP E h4 hm 1231 (by simp)
  · exact s54x5_1 hP E h4 hm 1237 (by simp)
  · exact s54x5_1 hP E h4 hm 1249 (by simp)
  · exact s54x5_1 hP E h4 hm 1259 (by simp)
  · exact s54x5_1 hP E h4 hm 1277 (by simp)
  · exact s54x5_1 hP E h4 hm 1279 (by simp)
  · exact s54x5_1 hP E h4 hm 1283 (by simp)
  · exact s54x5_1 hP E h4 hm 1289 (by simp)
  · exact s54x5_1 hP E h4 hm 1291 (by simp)
  · exact s54x5_1 hP E h4 hm 1297 (by simp)
  · exact s54x5_2 hP E h4 hm 1301 (by simp)
  · exact s54x5_2 hP E h4 hm 1303 (by simp)
  · exact s54x5_2 hP E h4 hm 1307 (by simp)
  · exact s54x5_2 hP E h4 hm 1319 (by simp)
  · exact s54x5_2 hP E h4 hm 1327 (by simp)
  · exact s54x5_2 hP E h4 hm 1361 (by simp)
  · exact s54x5_2 hP E h4 hm 1367 (by simp)
  · exact s54x5_2 hP E h4 hm 1373 (by simp)
  · exact s54x5_2 hP E h4 hm 1381 (by simp)
  · exact s54x5_2 hP E h4 hm 1399 (by simp)
  · exact s54x5_2 hP E h4 hm 1409 (by simp)
  · exact s54x5_2 hP E h4 hm 1423 (by simp)
  · exact s54x5_2 hP E h4 hm 1427 (by simp)
  · exact s54x5_2 hP E h4 hm 1429 (by simp)
  · exact s54x5_2 hP E h4 hm 1433 (by simp)
  · exact s54x5_2 hP E h4 hm 1439 (by simp)
  · exact s54x5_2 hP E h4 hm 1451 (by simp)
  · exact s54x5_2 hP E h4 hm 1453 (by simp)
  · exact s54x5_2 hP E h4 hm 1471 (by simp)
  · exact s54x5_2 hP E h4 hm 1481 (by simp)
  · exact s54x5_2 hP E h4 hm 1483 (by simp)
  · exact s54x5_2 hP E h4 hm 1487 (by simp)
  · exact s54x5_2 hP E h4 hm 1489 (by simp)
  · exact s54x5_2 hP E h4 hm 1493 (by simp)
  · exact s54x5_2 hP E h4 hm 1511 (by simp)
  · exact s54x5_3 hP E h4 hm 1523 (by simp)
  · exact s54x5_3 hP E h4 hm 1531 (by simp)
  · exact s54x5_3 hP E h4 hm 1543 (by simp)
  · exact s54x5_3 hP E h4 hm 1549 (by simp)
  · exact s54x5_3 hP E h4 hm 1559 (by simp)
  · exact s54x5_3 hP E h4 hm 1567 (by simp)
  · exact s54x5_3 hP E h4 hm 1571 (by simp)
  · exact s54x5_3 hP E h4 hm 1579 (by simp)
  · exact s54x5_3 hP E h4 hm 1583 (by simp)
  · exact s54x5_3 hP E h4 hm 1597 (by simp)
  · exact s54x5_3 hP E h4 hm 1601 (by simp)
  · exact s54x5_3 hP E h4 hm 1607 (by simp)
  · exact s54x5_3 hP E h4 hm 1609 (by simp)
  · exact s54x5_3 hP E h4 hm 1613 (by simp)
  · exact s54x5_3 hP E h4 hm 1619 (by simp)
  · exact s54x5_3 hP E h4 hm 1621 (by simp)
  · exact s54x5_3 hP E h4 hm 1627 (by simp)
  · exact s54x5_3 hP E h4 hm 1637 (by simp)
  · exact s54x5_3 hP E h4 hm 1657 (by simp)
  · exact s54x5_3 hP E h4 hm 1663 (by simp)
  · exact s54x5_3 hP E h4 hm 1667 (by simp)
  · exact s54x5_3 hP E h4 hm 1693 (by simp)
  · exact s54x5_3 hP E h4 hm 1697 (by simp)
  · exact s54x5_3 hP E h4 hm 1699 (by simp)
  · exact s54x5_3 hP E h4 hm 1709 (by simp)
  · exact s54x5_4 hP E h4 hm 1721 (by simp)
  · exact s54x5_4 hP E h4 hm 1723 (by simp)
  · exact s54x5_4 hP E h4 hm 1733 (by simp)
  · exact s54x5_4 hP E h4 hm 1747 (by simp)
  · exact s54x5_4 hP E h4 hm 1753 (by simp)
  · exact s54x5_4 hP E h4 hm 1759 (by simp)
  · exact s54x5_4 hP E h4 hm 1777 (by simp)
  · exact s54x5_4 hP E h4 hm 1783 (by simp)
  · exact s54x5_4 hP E h4 hm 1787 (by simp)
  · exact s54x5_4 hP E h4 hm 1789 (by simp)
  · exact s54x5_4 hP E h4 hm 1811 (by simp)
  · exact s54x5_4 hP E h4 hm 1823 (by simp)
  · exact s54x5_4 hP E h4 hm 1831 (by simp)
  · exact s54x5_4 hP E h4 hm 1847 (by simp)
  · exact s54x5_4 hP E h4 hm 1861 (by simp)
  · exact s54x5_4 hP E h4 hm 1867 (by simp)
  · exact s54x5_4 hP E h4 hm 1871 (by simp)
  · exact s54x5_4 hP E h4 hm 1873 (by simp)
  · exact s54x5_4 hP E h4 hm 1877 (by simp)
  · exact s54x5_4 hP E h4 hm 1879 (by simp)
  · exact s54x5_4 hP E h4 hm 1889 (by simp)
  · exact s54x5_4 hP E h4 hm 1907 (by simp)
  · exact s54x5_4 hP E h4 hm 1913 (by simp)
  · exact s54x5_4 hP E h4 hm 1931 (by simp)
  · exact s54x5_4 hP E h4 hm 1933 (by simp)
  · exact s54x5_5 hP E h4 hm 1949 (by simp)
  · exact s54x5_5 hP E h4 hm 1951 (by simp)
  · exact s54x5_5 hP E h4 hm 1973 (by simp)
  · exact s54x5_5 hP E h4 hm 1979 (by simp)
  · exact s54x5_5 hP E h4 hm 1987 (by simp)
  · exact s54x5_5 hP E h4 hm 1993 (by simp)
  · exact s54x5_5 hP E h4 hm 1997 (by simp)
  · exact s54x5_5 hP E h4 hm 1999 (by simp)
  · exact s54x5_5 hP E h4 hm 2003 (by simp)
  · exact s54x5_5 hP E h4 hm 2011 (by simp)
  · exact s54x5_5 hP E h4 hm 2017 (by simp)
  · exact s54x5_5 hP E h4 hm 2027 (by simp)
  · exact s54x5_5 hP E h4 hm 2029 (by simp)
  · exact s54x5_5 hP E h4 hm 2039 (by simp)
  · exact s54x5_5 hP E h4 hm 2063 (by simp)
  · exact s54x5_5 hP E h4 hm 2069 (by simp)
  · exact s54x5_5 hP E h4 hm 2081 (by simp)
  · exact s54x5_5 hP E h4 hm 2083 (by simp)
  · exact s54x5_5 hP E h4 hm 2087 (by simp)
  · exact s54x5_5 hP E h4 hm 2089 (by simp)
  · exact s54x5_5 hP E h4 hm 2099 (by simp)
  · exact s54x5_5 hP E h4 hm 2111 (by simp)
  · exact s54x5_5 hP E h4 hm 2131 (by simp)
  · exact s54x5_5 hP E h4 hm 2137 (by simp)
  · exact s54x5_5 hP E h4 hm 2141 (by simp)
  · exact s54x5_6 hP E h4 hm 2143 (by simp)
  · exact s54x5_6 hP E h4 hm 2153 (by simp)
  · exact s54x5_6 hP E h4 hm 2203 (by simp)
  · exact s54x5_6 hP E h4 hm 2207 (by simp)
  · exact s54x5_6 hP E h4 hm 2213 (by simp)
  · exact s54x5_6 hP E h4 hm 2221 (by simp)
  · exact s54x5_6 hP E h4 hm 2237 (by simp)
  · exact s54x5_6 hP E h4 hm 2239 (by simp)
  · exact s54x5_6 hP E h4 hm 2243 (by simp)
  · exact s54x5_6 hP E h4 hm 2251 (by simp)
  · exact s54x5_6 hP E h4 hm 2267 (by simp)
  · exact s54x5_6 hP E h4 hm 2269 (by simp)
  · exact s54x5_6 hP E h4 hm 2273 (by simp)
  · exact s54x5_6 hP E h4 hm 2281 (by simp)
  · exact s54x5_6 hP E h4 hm 2293 (by simp)
  · exact s54x5_6 hP E h4 hm 2297 (by simp)
  · exact s54x5_6 hP E h4 hm 2309 (by simp)
  · exact s54x5_6 hP E h4 hm 2311 (by simp)
  · exact s54x5_6 hP E h4 hm 2333 (by simp)
  · exact s54x5_6 hP E h4 hm 2339 (by simp)
  · exact s54x5_6 hP E h4 hm 2341 (by simp)
  · exact s54x5_6 hP E h4 hm 2347 (by simp)
  · exact s54x5_6 hP E h4 hm 2351 (by simp)
  · exact s54x5_6 hP E h4 hm 2357 (by simp)
  · exact s54x5_6 hP E h4 hm 2371 (by simp)
  · exact s54x5_7 hP E h4 hm 2377 (by simp)
  · exact s54x5_7 hP E h4 hm 2381 (by simp)

-- Section 2. The step.

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hL hsm => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  by_cases c3 : 3 ∣ padicValNat 2 n
  · have := h1 n h hS he h4 hbig hsv h15 h25 h27 hL hsm c3 (s54x3 hP E h4 c3)
    omega
  · have c5 : 5 ∣ padicValNat 2 n := hsm.resolve_left c3
    have := h2 n h hS he h4 hbig hsv h15 h25 h27 hL hsm c5 (s54x5 hP E h4 c5)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
