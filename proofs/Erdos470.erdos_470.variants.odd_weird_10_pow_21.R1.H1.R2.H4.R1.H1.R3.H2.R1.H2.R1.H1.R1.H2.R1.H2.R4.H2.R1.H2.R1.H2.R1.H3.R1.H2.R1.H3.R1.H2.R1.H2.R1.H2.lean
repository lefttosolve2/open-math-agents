import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapted from my PRs 270231 and 267012. Exclude extra exponents
-- by deficiency or size, then fill the excess using three blocks.
-- A shifted product and Lucas certificate exclude excess 30.

namespace Deficient431

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h


lemma small_sum {m : ℕ} (hd : m.Deficient) :
    (∑ i ∈ m.divisors, i) < 2 * m := by
  have h : (∑ i ∈ m.properDivisors, i) < m := hd
  have hm : m ≠ 0 := by omega
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 433 ≤ p) :
    p.Coprime 53512207905 := by
  rw [show 53512207905 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 431 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (47) := by
    exact h 47 (by decide) (by decide)
  have c7 : p.Coprime (431) := by
    exact h 431 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 53512207905, d) = 107017666560 := by
  rw [show 53512207905 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 47) (431) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (47) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 47 by norm_num),
    sigma_prime (show Nat.Prime 431 by norm_num)]


def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 53512207905 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 53512207905) (gap : d + 30 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

set_option maxHeartbeats 6500000 in
lemma block : covers 17837402635 53504040470 := by
  have c0 := seed
  have c1 : covers 39 108 := grow c0 (d := 39) (by decide) (by decide) (by decide)
  have c2 : covers 69 177 := grow c1 (d := 69) (by decide) (by decide) (by decide)
  have c3 : covers 141 318 := grow c2 (d := 141) (by decide) (by decide) (by decide)
  have c4 : covers 285 603 := grow c3 (d := 285) (by decide) (by decide) (by decide)
  have c5 : covers 465 1068 := grow c4 (d := 465) (by decide) (by decide) (by decide)
  have c6 : covers 897 1965 := grow c5 (d := 897) (by decide) (by decide) (by decide)
  have c7 : covers 1833 3798 := grow c6 (d := 1833) (by decide) (by decide) (by decide)
  have c8 : covers 3705 7503 := grow c7 (d := 3705) (by decide) (by decide) (by decide)
  have c9 : covers 7285 14788 := grow c8 (d := 7285) (by decide) (by decide) (by decide)
  have c10 : covers 14053 28841 := grow c9 (d := 14053) (by decide) (by decide) (by decide)
  have c11 : covers 28405 57246 := grow c10 (d := 28405) (by decide) (by decide) (by decide)
  have c12 : covers 56823 114069 := grow c11 (d := 56823) (by decide) (by decide) (by decide)
  have c13 : covers 85215 199284 := grow c12 (d := 85215) (by decide) (by decide) (by decide)
  have c14 : covers 94705 293989 := grow c13 (d := 94705) (by decide) (by decide) (by decide)
  have c15 : covers 100533 394522 := grow c14 (d := 100533) (by decide) (by decide) (by decide)
  have c16 : covers 101285 495807 := grow c15 (d := 101285) (by decide) (by decide) (by decide)
  have c17 : covers 102695 598502 := grow c16 (d := 102695) (by decide) (by decide) (by decide)
  have c18 : covers 106457 704959 := grow c17 (d := 106457) (by decide) (by decide) (by decide)
  have c19 : covers 114855 819814 := grow c18 (d := 114855) (by decide) (by decide) (by decide)
  have c20 : covers 122835 942649 := grow c19 (d := 122835) (by decide) (by decide) (by decide)
  have c21 : covers 128869 1071518 := grow c20 (d := 128869) (by decide) (by decide) (by decide)
  have c22 : covers 138415 1209933 := grow c21 (d := 138415) (by decide) (by decide) (by decide)
  have c23 : covers 139035 1348968 := grow c22 (d := 139035) (by decide) (by decide) (by decide)
  have c24 : covers 148695 1497663 := grow c23 (d := 148695) (by decide) (by decide) (by decide)
  have c25 : covers 167555 1665218 := grow c24 (d := 167555) (by decide) (by decide) (by decide)
  have c26 : covers 173693 1838911 := grow c25 (d := 173693) (by decide) (by decide) (by decide)
  have c27 : covers 174135 2013046 := grow c26 (d := 174135) (by decide) (by decide) (by decide)
  have c28 : covers 176111 2189157 := grow c27 (d := 176111) (by decide) (by decide) (by decide)
  have c29 : covers 188347 2377504 := grow c28 (d := 188347) (by decide) (by decide) (by decide)
  have c30 : covers 200415 2577919 := grow c29 (d := 200415) (by decide) (by decide) (by decide)
  have c31 : covers 203205 2781124 := grow c30 (d := 203205) (by decide) (by decide) (by decide)
  have c32 : covers 210795 2991919 := grow c31 (d := 210795) (by decide) (by decide) (by decide)
  have c33 : covers 253859 3245778 := grow c32 (d := 253859) (by decide) (by decide) (by decide)
  have c34 : covers 263341 3509119 := grow c33 (d := 263341) (by decide) (by decide) (by decide)
  have c35 : covers 267007 3776126 := grow c34 (d := 267007) (by decide) (by decide) (by decide)
  have c36 : covers 284115 4060241 := grow c35 (d := 284115) (by decide) (by decide) (by decide)
  have c37 : covers 303855 4364096 := grow c36 (d := 303855) (by decide) (by decide) (by decide)
  have c38 : covers 307303 4671399 := grow c37 (d := 307303) (by decide) (by decide) (by decide)
  have c39 : covers 308085 4979484 := grow c38 (d := 308085) (by decide) (by decide) (by decide)
  have c40 : covers 319371 5298855 := grow c39 (d := 319371) (by decide) (by decide) (by decide)
  have c41 : covers 359879 5658734 := grow c40 (d := 359879) (by decide) (by decide) (by decide)
  have c42 : covers 384883 6043617 := grow c41 (d := 384883) (by decide) (by decide) (by decide)
  have c43 : covers 386607 6430224 := grow c42 (d := 386607) (by decide) (by decide) (by decide)
  have c44 : covers 415245 6845469 := grow c43 (d := 415245) (by decide) (by decide) (by decide)
  have c45 : covers 435643 7281112 := grow c44 (d := 435643) (by decide) (by decide) (by decide)
  have c46 : covers 465911 7747023 := grow c45 (d := 465911) (by decide) (by decide) (by decide)
  have c47 : covers 502665 8249688 := grow c46 (d := 502665) (by decide) (by decide) (by decide)
  have c48 : covers 521079 8770767 := grow c47 (d := 521079) (by decide) (by decide) (by decide)
  have c49 : covers 528333 9299100 := grow c48 (d := 528333) (by decide) (by decide) (by decide)
  have c50 : covers 532285 9831385 := grow c49 (d := 532285) (by decide) (by decide) (by decide)
  have c51 : covers 565041 10396426 := grow c50 (d := 565041) (by decide) (by decide) (by decide)
  have c52 : covers 627967 11024393 := grow c51 (d := 627967) (by decide) (by decide) (by decide)
  have c53 : covers 636709 11661102 := grow c52 (d := 636709) (by decide) (by decide) (by decide)
  have c54 : covers 644345 12305447 := grow c53 (d := 644345) (by decide) (by decide) (by decide)
  have c55 : covers 761577 13067024 := grow c54 (d := 761577) (by decide) (by decide) (by decide)
  have c56 : covers 790023 13857047 := grow c55 (d := 790023) (by decide) (by decide) (by decide)
  have c57 : covers 801021 14658068 := grow c56 (d := 801021) (by decide) (by decide) (by decide)
  have c58 : covers 868465 15526533 := grow c57 (d := 868465) (by decide) (by decide) (by decide)
  have c59 : covers 880555 16407088 := grow c58 (d := 880555) (by decide) (by decide) (by decide)
  have c60 : covers 921909 17328997 := grow c59 (d := 921909) (by decide) (by decide) (by decide)
  have c61 : covers 941735 18270732 := grow c60 (d := 941735) (by decide) (by decide) (by decide)
  have c62 : covers 1079637 19350369 := grow c61 (d := 1079637) (by decide) (by decide) (by decide)
  have c63 : covers 1154649 20505018 := grow c62 (d := 1154649) (by decide) (by decide) (by decide)
  have c64 : covers 1269295 21774313 := grow c63 (d := 1269295) (by decide) (by decide) (by decide)
  have c65 : covers 1306929 23081242 := grow c64 (d := 1306929) (by decide) (by decide) (by decide)
  have c66 : covers 1316705 24397947 := grow c65 (d := 1316705) (by decide) (by decide) (by decide)
  have c67 : covers 1335035 25732982 := grow c66 (d := 1335035) (by decide) (by decide) (by decide)
  have c68 : covers 1397733 27130715 := grow c67 (d := 1397733) (by decide) (by decide) (by decide)
  have c69 : covers 1536515 28667230 := grow c68 (d := 1536515) (by decide) (by decide) (by decide)
  have c70 : covers 1596855 30264085 := grow c69 (d := 1596855) (by decide) (by decide) (by decide)
  have c71 : covers 1799395 32063480 := grow c70 (d := 1799395) (by decide) (by decide) (by decide)
  have c72 : covers 1883901 33947381 := grow c71 (d := 1883901) (by decide) (by decide) (by decide)
  have c73 : covers 1910127 35857508 := grow c72 (d := 1910127) (by decide) (by decide) (by decide)
  have c74 : covers 1924415 37781923 := grow c73 (d := 1924415) (by decide) (by decide) (by decide)
  have c75 : covers 1933035 39714958 := grow c74 (d := 1933035) (by decide) (by decide) (by decide)
  have c76 : covers 2178215 41893173 := grow c75 (d := 2178215) (by decide) (by decide) (by decide)
  have c77 : covers 2329555 44222728 := grow c76 (d := 2329555) (by decide) (by decide) (by decide)
  have c78 : covers 2448511 46671239 := grow c77 (d := 2448511) (by decide) (by decide) (by decide)
  have c79 : covers 2605395 49276634 := grow c78 (d := 2605395) (by decide) (by decide) (by decide)
  have c80 : covers 2641665 51918299 := grow c79 (d := 2641665) (by decide) (by decide) (by decide)
  have c81 : covers 2825205 54743504 := grow c80 (d := 2825205) (by decide) (by decide) (by decide)
  have c82 : covers 3139835 57883339 := grow c81 (d := 3139835) (by decide) (by decide) (by decide)
  have c83 : covers 3183545 61066884 := grow c82 (d := 3183545) (by decide) (by decide) (by decide)
  have c84 : covers 3300167 64367051 := grow c83 (d := 3300167) (by decide) (by decide) (by decide)
  have c85 : covers 3807885 68174936 := grow c84 (d := 3807885) (by decide) (by decide) (by decide)
  have c86 : covers 3950115 72125051 := grow c85 (d := 3950115) (by decide) (by decide) (by decide)
  have c87 : covers 3994939 76119990 := grow c86 (d := 3994939) (by decide) (by decide) (by decide)
  have c88 : covers 4005105 80125095 := grow c87 (d := 4005105) (by decide) (by decide) (by decide)
  have c89 : covers 4609545 84734640 := grow c88 (d := 4609545) (by decide) (by decide) (by decide)
  have c90 : covers 5003479 89738119 := grow c89 (d := 5003479) (by decide) (by decide) (by decide)
  have c91 : covers 5398185 95136304 := grow c90 (d := 5398185) (by decide) (by decide) (by decide)
  have c92 : covers 5773245 100909549 := grow c91 (d := 5773245) (by decide) (by decide) (by decide)
  have c93 : covers 5838757 106748306 := grow c92 (d := 5838757) (by decide) (by decide) (by decide)
  have c94 : covers 6056843 112805149 := grow c93 (d := 6056843) (by decide) (by decide) (by decide)
  have c95 : covers 6534645 119339794 := grow c94 (d := 6534645) (by decide) (by decide) (by decide)
  have c96 : covers 6988665 126328459 := grow c95 (d := 6988665) (by decide) (by decide) (by decide)
  have c97 : covers 7345533 133673992 := grow c96 (d := 7345533) (by decide) (by decide) (by decide)
  have c98 : covers 8163571 141837563 := grow c97 (d := 8163571) (by decide) (by decide) (by decide)
  have c99 : covers 8277217 150114780 := grow c98 (d := 8277217) (by decide) (by decide) (by decide)
  have c100 : covers 8852309 158967089 := grow c99 (d := 8852309) (by decide) (by decide) (by decide)
  have c101 : covers 9419505 168386594 := grow c100 (d := 9419505) (by decide) (by decide) (by decide)
  have c102 : covers 9550635 177937229 := grow c101 (d := 9550635) (by decide) (by decide) (by decide)
  have c103 : covers 9900501 187837730 := grow c102 (d := 9900501) (by decide) (by decide) (by decide)
  have c104 : covers 11931373 199769103 := grow c103 (d := 11931373) (by decide) (by decide) (by decide)
  have c105 : covers 11984817 211753920 := grow c104 (d := 11984817) (by decide) (by decide) (by decide)
  have c106 : covers 12242555 223996475 := grow c105 (d := 12242555) (by decide) (by decide) (by decide)
  have c107 : covers 14443241 238439716 := grow c106 (d := 14443241) (by decide) (by decide) (by decide)
  have c108 : covers 15010437 253450153 := grow c107 (d := 15010437) (by decide) (by decide) (by decide)
  have c109 : covers 16500835 269950988 := grow c108 (d := 16500835) (by decide) (by decide) (by decide)
  have c110 : covers 17516271 287467259 := grow c109 (d := 17516271) (by decide) (by decide) (by decide)
  have c111 : covers 18170529 305637788 := grow c110 (d := 18170529) (by decide) (by decide) (by decide)
  have c112 : covers 19974695 325612483 := grow c111 (d := 19974695) (by decide) (by decide) (by decide)
  have c113 : covers 24490713 350103196 := grow c112 (d := 24490713) (by decide) (by decide) (by decide)
  have c114 : covers 24831651 374934847 := grow c113 (d := 24831651) (by decide) (by decide) (by decide)
  have c115 : covers 25017395 399952242 := grow c114 (d := 25017395) (by decide) (by decide) (by decide)
  have c116 : covers 26556927 426509169 := grow c115 (d := 26556927) (by decide) (by decide) (by decide)
  have c117 : covers 29193785 455702954 := grow c116 (d := 29193785) (by decide) (by decide) (by decide)
  have c118 : covers 30284215 485987169 := grow c117 (d := 30284215) (by decide) (by decide) (by decide)
  have c119 : covers 35794119 521781288 := grow c118 (d := 35794119) (by decide) (by decide) (by decide)
  have c120 : covers 36727665 558508953 := grow c119 (d := 36727665) (by decide) (by decide) (by decide)
  have c121 : covers 40817855 599326808 := grow c120 (d := 40817855) (by decide) (by decide) (by decide)
  have c122 : covers 41386085 640712893 := grow c121 (d := 41386085) (by decide) (by decide) (by decide)
  have c123 : covers 43329723 684042616 := grow c122 (d := 43329723) (by decide) (by decide) (by decide)
  have c124 : covers 44261545 728304161 := grow c123 (d := 44261545) (by decide) (by decide) (by decide)
  have c125 : covers 49502505 777806666 := grow c124 (d := 49502505) (by decide) (by decide) (by decide)
  have c126 : covers 59656865 837463531 := grow c125 (d := 59656865) (by decide) (by decide) (by decide)
  have c127 : covers 59924085 897387616 := grow c126 (d := 59924085) (by decide) (by decide) (by decide)
  have c128 : covers 72216205 969603821 := grow c127 (d := 72216205) (by decide) (by decide) (by decide)
  have c129 : covers 75052185 1044656006 := grow c128 (d := 75052185) (by decide) (by decide) (by decide)
  have c130 : covers 75903841 1120559847 := grow c129 (d := 75903841) (by decide) (by decide) (by decide)
  have c131 : covers 87581355 1208141202 := grow c130 (d := 87581355) (by decide) (by decide) (by decide)
  have c132 : covers 90852645 1298993847 := grow c131 (d := 90852645) (by decide) (by decide) (by decide)
  have c133 : covers 115080017 1414073864 := grow c132 (d := 115080017) (by decide) (by decide) (by decide)
  have c134 : covers 122453565 1536527429 := grow c133 (d := 122453565) (by decide) (by decide) (by decide)
  have c135 : covers 124158255 1660685684 := grow c134 (d := 124158255) (by decide) (by decide) (by decide)
  have c136 : covers 132784635 1793470319 := grow c135 (d := 132784635) (by decide) (by decide) (by decide)
  have c137 : covers 155107849 1948578168 := grow c136 (d := 155107849) (by decide) (by decide) (by decide)
  have c138 : covers 178970595 2127548763 := grow c137 (d := 178970595) (by decide) (by decide) (by decide)
  have c139 : covers 187762133 2315310896 := grow c138 (d := 187762133) (by decide) (by decide) (by decide)
  have c140 : covers 216648615 2531959511 := grow c139 (d := 216648615) (by decide) (by decide) (by decide)
  have c141 : covers 227711523 2759671034 := grow c140 (d := 227711523) (by decide) (by decide) (by decide)
  have c142 : covers 274421579 3034092613 := grow c141 (d := 274421579) (by decide) (by decide) (by decide)
  have c143 : covers 345240051 3379332664 := grow c142 (d := 345240051) (by decide) (by decide) (by decide)
  have c144 : covers 379519205 3758851869 := grow c143 (d := 379519205) (by decide) (by decide) (by decide)
  have c145 : covers 465323547 4224175416 := grow c144 (d := 465323547) (by decide) (by decide) (by decide)
  have c146 : covers 563286399 4787461815 := grow c145 (d := 563286399) (by decide) (by decide) (by decide)
  have c147 : covers 575400085 5362861900 := grow c146 (d := 575400085) (by decide) (by decide) (by decide)
  have c148 : covers 775539245 6138401145 := grow c147 (d := 775539245) (by decide) (by decide) (by decide)
  have c149 : covers 823264737 6961665882 := grow c148 (d := 823264737) (by decide) (by decide) (by decide)
  have c150 : covers 938810665 7900476547 := grow c149 (d := 938810665) (by decide) (by decide) (by decide)
  have c151 : covers 1138557615 9039034162 := grow c150 (d := 1138557615) (by decide) (by decide) (by decide)
  have c152 : covers 1372107895 10411142057 := grow c151 (d := 1372107895) (by decide) (by decide) (by decide)
  have c153 : covers 1726200255 12137342312 := grow c152 (d := 1726200255) (by decide) (by decide) (by decide)
  have c154 : covers 2326617735 14463960047 := grow c153 (d := 2326617735) (by decide) (by decide) (by decide)
  have c155 : covers 2816431995 17280392042 := grow c154 (d := 2816431995) (by decide) (by decide) (by decide)
  have c156 : covers 3567480527 20847872569 := grow c155 (d := 3567480527) (by decide) (by decide) (by decide)
  have c157 : covers 4116323685 24964196254 := grow c156 (d := 4116323685) (by decide) (by decide) (by decide)
  have c158 : covers 10702441581 35666637835 := grow c157 (d := 10702441581) (by decide) (by decide) (by decide)
  have c159 : covers 17837402635 53504040470 := grow c158 (d := 17837402635) (by decide) (by decide) (by decide)
  exact c159

namespace Lucas16651237

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 16651237) (b : Bool) : ZMod 16651237 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 16651237) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 16651237) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 1) = 1 := by
  rw [show (16651237 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (16651237 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (16651237 - 1 : ℕ) / 3 =
        [true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase3 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (16651237 - 1 : ℕ) / 7 =
        [true, false, false, true, false, false, false, true, false, false, true, false, true, true, true, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase4 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 167) ≠ 1 := by
  rw [show (16651237 - 1 : ℕ) / 167 =
        [true, true, false, false, false, false, true, false, true, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase5 :
    (6 : ZMod 16651237) ^ ((16651237 - 1 : ℕ) / 1187) ≠ 1 := by
  rw [show (16651237 - 1 : ℕ) / 1187 =
        [true, true, false, true, true, false, true, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 16651237 := by
  apply lucas_primality 16651237 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 16651237 - 1 = (2^2 * 3 * 7 * 167 * 1187 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 167 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 1187 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas16651237

namespace Lucas66604949

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 66604949) (b : Bool) : ZMod 66604949 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 66604949) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 66604949) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (2 : ZMod 66604949) ^ ((66604949 - 1 : ℕ) / 1) = 1 := by
  rw [show (66604949 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (2 : ZMod 66604949) ^ ((66604949 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (66604949 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (2 : ZMod 66604949) ^ ((66604949 - 1 : ℕ) / 16651237) ≠ 1 := by
  rw [show (66604949 - 1 : ℕ) / 16651237 =
        [true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 66604949 := by
  apply lucas_primality 66604949 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 66604949 - 1 = (2^2 * 16651237 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with h | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 16651237 := (Nat.prime_dvd_prime_iff_eq hr Lucas16651237.check).mp h
    subst r
    exact powerCase2

end Lucas66604949

namespace Lucas133209899

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 133209899) (b : Bool) : ZMod 133209899 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 133209899) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 133209899) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (2 : ZMod 133209899) ^ ((133209899 - 1 : ℕ) / 1) = 1 := by
  rw [show (133209899 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (2 : ZMod 133209899) ^ ((133209899 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (133209899 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, true, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (2 : ZMod 133209899) ^ ((133209899 - 1 : ℕ) / 66604949) ≠ 1 := by
  rw [show (133209899 - 1 : ℕ) / 66604949 =
        [true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 133209899 := by
  apply lucas_primality 133209899 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 133209899 - 1 = (2 * 66604949 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with h | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 66604949 := (Nat.prime_dvd_prime_iff_eq hr Lucas66604949.check).mp h
    subst r
    exact powerCase2

end Lucas133209899

set_option maxHeartbeats 2000000 in
lemma not_thirty {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 15859 ≤ p) (ord : p ≤ q) (hi : q ≤ 1180000)
    (he : 30 + 6749250 * (p * q) = 107017666560 * (p + q + 1)) : False := by
  have h1 : 3567255552 ≤ 224975 * p := by omega
  have h2 : 3567255552 ≤ 224975 * q := by omega
  have eqn : (224975 * p - 3567255552) * (224975 * q - 3567255552) =
      133209899 * 95534301971 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have hd : 133209899 ∣ (224975 * p - 3567255552) * (224975 * q - 3567255552) :=
    ⟨95534301971, eqn⟩
  have none : ∀ x : ℕ, x.Prime → 15859 ≤ x → x ≤ 1180000 → ¬ 133209899 ∣ 224975 * x - 3567255552 := by
    clear hd eqn he
    intro x hx a b h
    obtain ⟨k, hk⟩ := h
    have eq : x + 133209899 * (14501*x) = 133209899 * (8586184*k + 229931204) + 82705172 := by omega
    have le : 14501*x ≤ 8586184*k + 229931204 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 133209899 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 133209899 le
    linarith only [hle, eq, b]
  rcases Lucas133209899.check.dvd_mul.mp hd with bad | bad
  · exact none p hp lo (ord.trans hi) bad
  · exact none q hq (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 15859 ≤ p) (hi : p ≤ 1180000)
    (small : 31 ≤ E) (big : E ≤ 53504040470 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 53512207905) ∧ (∀ i ∈ b, i ∣ 53512207905) := by
  by_cases h : E ≤ 53504040470
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 53504040470 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 53504040471 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 15859 ≤ p) (lt : p < q) (hi : q ≤ 1180000)
    (small : 31 ≤ E) (big : E ≤ 107008000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 53512207905) ∧ (∀ i ∈ b, i ∣ 53512207905) ∧ (∀ i ∈ c, i ∣ 53512207905) := by
  by_cases low : E ≤ 53504040470 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 53504000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 53504000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 53512207905) : p * i ∈ (53512207905 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 53512207905 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 15859 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (53512207905 * p * q).properDivisors, d) = 53512207905 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 53512207905) ∧ (∀ i ∈ b, i ∣ 53512207905) ∧ (∀ i ∈ c, i ∣ 53512207905)) :
    Nat.Pseudoperfect (53512207905 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (53512207905 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 53512207905 < 53512207905 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 53512207905 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (53512207905 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 15859 ≤ p) (lt : p < q)
    (bound : 53512207905 * p * q < 10 ^ 21) : ¬ Nat.Weird (53512207905 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (53512207905 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (53512207905 * p * q).divisors, d) = 107017666560 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 53512207905 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 53512207905 * p * q < ∑ d ∈ (53512207905 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 6749250 * (p * q) = 107017666560 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 15859 * p + 15859 * q ≤ p * q + 15859 * 15859 := by
    nlinarith [show 15859 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1180000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 53512207905 lo)
    rw [mul_assoc] at l bound
    omega
  have big : E ≤ 107008000000 * p := by omega
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty hp hq lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by omega
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 433 ≤ p)
    (hd : Nat.Deficient (53512207905 * p)) : 15859 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  have h : 15857 ≤ p := by omega
  by_contra bad
  have hi : p ≤ 15858 := by omega
  interval_cases p <;> norm_num at hp

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 15859 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 53512207905 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (53512207905 * p ^ a * q ^ b) := by
  have high : 15859 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 15859 ≤ x → i ≤ k → 15859 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 53512207905 * 15859 ^ 2 * 15859 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 53512207905 * 15859 ^ 1 * 15859 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt bound

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 53512207905)
    (ineq : 2 * (53512207905 * r) * (r + 1) ≤ 107017666560 * (1 + r + r^2)) :
    ¬ Nat.Deficient (53512207905 * r) := by
  intro hd
  have small := small_sum hd
  have full := sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 53512207905 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient431

set_option maxHeartbeats 6000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (431, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 433) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 1 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 13 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 23 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 31 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 47 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 431 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 53512207905 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
    rw [show 53512207905 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 431 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (53512207905 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 53512207905 * p by positivity)
  have strong := Deficient431.cutoff hp lo hd
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 53512207905 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
      rw [show 53512207905 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 47 * 431 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 431 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 53512207905 * 23 < 53512207905 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 strong) (show 15859 ≤ q by omega)
      omega
    exact Deficient431.no_extra (r := 23) (m := 2326617735) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 53512207905 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
      rw [show 53512207905 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 47 * 431 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 47 he6)) (pow_dvd_pow 431 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 53512207905 * 31 < 53512207905 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 strong) (show 15859 ≤ q by omega)
      omega
    exact Deficient431.no_extra (r := 31) (m := 1726200255) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one6 : e6 = 1 := by
    by_contra bad
    have hv : 53512207905 * 47 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
      rw [show 53512207905 * 47 = 3 * 5 * 13 * 19 * 23 * 31 * 47^2 * 431 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 (show 2 ≤ e6 by omega))) (pow_dvd_pow 431 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 53512207905 * 47 < 53512207905 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 strong) (show 15859 ≤ q by omega)
      omega
    exact Deficient431.no_extra (r := 47) (m := 1138557615) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one7 : e7 = 1 := by
    by_contra bad
    have hv : 53512207905 * 431 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^a * q^b := by
      rw [show 53512207905 * 431 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 431 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    have low := Nat.mul_le_mul (Nat.mul_le_mul_left (53512207905 * 431) strong) (show 15859 ≤ q by omega)
    omega
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have one3 : e3 = 1 := (h3.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, one6, one7] at hlt hw
  exact Deficient431.tail hp hq strong (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  exact close_case
