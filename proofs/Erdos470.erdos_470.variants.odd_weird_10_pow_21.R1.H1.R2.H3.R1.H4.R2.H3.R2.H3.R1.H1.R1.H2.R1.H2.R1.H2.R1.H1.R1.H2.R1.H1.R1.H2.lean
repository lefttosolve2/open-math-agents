import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my arguments in PRs 270231 and 270839.
-- If 179 occurs twice, deficiency forces the next primes above the
-- size cap. Otherwise three divisor blocks cover the excess, except
-- for 6, which is ruled out by a shifted factorization.

namespace Deficient179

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 181 ≤ p) :
    p.Coprime 2732300571 := by
  rw [show 2732300571 = 3 * 7 * 11 * 13^2 * 17 * 23 * 179 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 179 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (7) := by
    exact h 7 (by decide) (by decide)
  have c2 : p.Coprime (11) := by
    exact h 11 (by decide) (by decide)
  have c3 : p.Coprime (13^2) := by
    apply Nat.Coprime.pow_right
    exact h 13 (by decide) (by decide)
  have c4 : p.Coprime (17) := by
    exact h 17 (by decide) (by decide)
  have c5 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c6 : p.Coprime (179) := by
    exact h 179 (by decide) (by decide)
  exact ((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 2732300571, d) = 5464350720 := by
  have h13 : (∑ d ∈ ((13 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (13 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 2732300571 = 3 * 7 * 11 * 13^2 * 17 * 23 * 179 by decide,
    (show Nat.Coprime (3 * 7 * 11 * 13^2 * 17 * 23) (179) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 13^2 * 17) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 13^2) (17) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11) (13^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7) (11) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (7) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 11 by norm_num),
    h13,
    sigma_prime (show Nat.Prime 17 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 179 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 10 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 2732300571 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 23 42 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide⟩
  · exact ⟨{1, 11}, by decide, by decide⟩
  · exact ⟨{13}, by decide, by decide⟩
  · exact ⟨{3, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 11}, by decide, by decide⟩
  · exact ⟨{3, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 13}, by decide, by decide⟩
  · exact ⟨{7, 11}, by decide, by decide⟩
  · exact ⟨{1, 7, 11}, by decide, by decide⟩
  · exact ⟨{7, 13}, by decide, by decide⟩
  · exact ⟨{3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
  · exact ⟨{3, 7, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 13}, by decide, by decide⟩
  · exact ⟨{1, 11, 13}, by decide, by decide⟩
  · exact ⟨{3, 23}, by decide, by decide⟩
  · exact ⟨{3, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 11, 17}, by decide, by decide⟩
  · exact ⟨{13, 17}, by decide, by decide⟩
  · exact ⟨{7, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 13}, by decide, by decide⟩
  · exact ⟨{3, 13, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{7, 13, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 13, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 13, 17}, by decide, by decide⟩
  · exact ⟨{1, 11, 13, 17}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 2732300571) (gap : d + 9 ≤ k) : covers d (k + d) := by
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
lemma block : covers 910766857 2731954869 := by
  have c0 := seed
  have c1 : covers 33 75 := grow c0 (d := 33) (by decide) (by decide) (by decide)
  have c2 : covers 51 126 := grow c1 (d := 51) (by decide) (by decide) (by decide)
  have c3 : covers 91 217 := grow c2 (d := 91) (by decide) (by decide) (by decide)
  have c4 : covers 187 404 := grow c3 (d := 187) (by decide) (by decide) (by decide)
  have c5 : covers 391 795 := grow c4 (d := 391) (by decide) (by decide) (by decide)
  have c6 : covers 759 1554 := grow c5 (d := 759) (by decide) (by decide) (by decide)
  have c7 : covers 1309 2863 := grow c6 (d := 1309) (by decide) (by decide) (by decide)
  have c8 : covers 2737 5600 := grow c7 (d := 2737) (by decide) (by decide) (by decide)
  have c9 : covers 5577 11177 := grow c8 (d := 5577) (by decide) (by decide) (by decide)
  have c10 : covers 7293 18470 := grow c9 (d := 7293) (by decide) (by decide) (by decide)
  have c11 : covers 8211 26681 := grow c10 (d := 8211) (by decide) (by decide) (by decide)
  have c12 : covers 8619 35300 := grow c11 (d := 8619) (by decide) (by decide) (by decide)
  have c13 : covers 9129 44429 := grow c12 (d := 9129) (by decide) (by decide) (by decide)
  have c14 : covers 9867 54296 := grow c13 (d := 9867) (by decide) (by decide) (by decide)
  have c15 : covers 11661 65957 := grow c14 (d := 11661) (by decide) (by decide) (by decide)
  have c16 : covers 12351 78308 := grow c15 (d := 12351) (by decide) (by decide) (by decide)
  have c17 : covers 12903 91211 := grow c16 (d := 12903) (by decide) (by decide) (by decide)
  have c18 : covers 13013 104224 := grow c17 (d := 13013) (by decide) (by decide) (by decide)
  have c19 : covers 13783 118007 := grow c18 (d := 13783) (by decide) (by decide) (by decide)
  have c20 : covers 15249 133256 := grow c19 (d := 15249) (by decide) (by decide) (by decide)
  have c21 : covers 16289 149545 := grow c20 (d := 16289) (by decide) (by decide) (by decide)
  have c22 : covers 17017 166562 := grow c21 (d := 17017) (by decide) (by decide) (by decide)
  have c23 : covers 20111 186673 := grow c22 (d := 20111) (by decide) (by decide) (by decide)
  have c24 : covers 21301 207974 := grow c23 (d := 21301) (by decide) (by decide) (by decide)
  have c25 : covers 23023 230997 := grow c24 (d := 23023) (by decide) (by decide) (by decide)
  have c26 : covers 25597 256594 := grow c25 (d := 25597) (by decide) (by decide) (by decide)
  have c27 : covers 27209 283803 := grow c26 (d := 27209) (by decide) (by decide) (by decide)
  have c28 : covers 28819 312622 := grow c27 (d := 28819) (by decide) (by decide) (by decide)
  have c29 : covers 30107 342729 := grow c28 (d := 30107) (by decide) (by decide) (by decide)
  have c30 : covers 30251 372980 := grow c29 (d := 30251) (by decide) (by decide) (by decide)
  have c31 : covers 31603 404583 := grow c30 (d := 31603) (by decide) (by decide) (by decide)
  have c32 : covers 33473 438056 := grow c31 (d := 33473) (by decide) (by decide) (by decide)
  have c33 : covers 35581 473637 := grow c32 (d := 35581) (by decide) (by decide) (by decide)
  have c34 : covers 39039 512676 := grow c33 (d := 39039) (by decide) (by decide) (by decide)
  have c35 : covers 39559 552235 := grow c34 (d := 39559) (by decide) (by decide) (by decide)
  have c36 : covers 41349 593584 := grow c35 (d := 41349) (by decide) (by decide) (by decide)
  have c37 : covers 42757 636341 := grow c36 (d := 42757) (by decide) (by decide) (by decide)
  have c38 : covers 45287 681628 := grow c37 (d := 45287) (by decide) (by decide) (by decide)
  have c39 : covers 48867 730495 := grow c38 (d := 48867) (by decide) (by decide) (by decide)
  have c40 : covers 51051 781546 := grow c39 (d := 51051) (by decide) (by decide) (by decide)
  have c41 : covers 53521 835067 := grow c40 (d := 53521) (by decide) (by decide) (by decide)
  have c42 : covers 55913 890980 := grow c41 (d := 55913) (by decide) (by decide) (by decide)
  have c43 : covers 60333 951313 := grow c42 (d := 60333) (by decide) (by decide) (by decide)
  have c44 : covers 63903 1015216 := grow c43 (d := 63903) (by decide) (by decide) (by decide)
  have c45 : covers 66079 1081295 := grow c44 (d := 66079) (by decide) (by decide) (by decide)
  have c46 : covers 69069 1150364 := grow c45 (d := 69069) (by decide) (by decide) (by decide)
  have c47 : covers 69989 1220353 := grow c46 (d := 69989) (by decide) (by decide) (by decide)
  have c48 : covers 76791 1297144 := grow c47 (d := 76791) (by decide) (by decide) (by decide)
  have c49 : covers 81627 1378771 := grow c48 (d := 81627) (by decide) (by decide) (by decide)
  have c50 : covers 86457 1465228 := grow c49 (d := 86457) (by decide) (by decide) (by decide)
  have c51 : covers 90321 1555549 := grow c50 (d := 90321) (by decide) (by decide) (by decide)
  have c52 : covers 90753 1646302 := grow c51 (d := 90753) (by decide) (by decide) (by decide)
  have c53 : covers 94809 1741111 := grow c52 (d := 94809) (by decide) (by decide) (by decide)
  have c54 : covers 100419 1841530 := grow c53 (d := 100419) (by decide) (by decide) (by decide)
  have c55 : covers 106743 1948273 := grow c54 (d := 106743) (by decide) (by decide) (by decide)
  have c56 : covers 118677 2066950 := grow c55 (d := 118677) (by decide) (by decide) (by decide)
  have c57 : covers 128271 2195221 := grow c56 (d := 128271) (by decide) (by decide) (by decide)
  have c58 : covers 135861 2331082 := grow c57 (d := 135861) (by decide) (by decide) (by decide)
  have c59 : covers 160563 2491645 := grow c58 (d := 160563) (by decide) (by decide) (by decide)
  have c60 : covers 167739 2659384 := grow c59 (d := 167739) (by decide) (by decide) (by decide)
  have c61 : covers 179179 2838563 := grow c60 (d := 179179) (by decide) (by decide) (by decide)
  have c62 : covers 198237 3036800 := grow c61 (d := 198237) (by decide) (by decide) (by decide)
  have c63 : covers 209967 3246767 := grow c62 (d := 209967) (by decide) (by decide) (by decide)
  have c64 : covers 211757 3458524 := grow c63 (d := 211757) (by decide) (by decide) (by decide)
  have c65 : covers 221221 3679745 := grow c64 (d := 221221) (by decide) (by decide) (by decide)
  have c66 : covers 234311 3914056 := grow c65 (d := 234311) (by decide) (by decide) (by decide)
  have c67 : covers 276913 4190969 := grow c66 (d := 276913) (by decide) (by decide) (by decide)
  have c68 : covers 299299 4490268 := grow c67 (d := 299299) (by decide) (by decide) (by decide)
  have c69 : covers 317009 4807277 := grow c68 (d := 317009) (by decide) (by decide) (by decide)
  have c70 : covers 332761 5140038 := grow c69 (d := 332761) (by decide) (by decide) (by decide)
  have c71 : covers 374647 5514685 := grow c70 (d := 374647) (by decide) (by decide) (by decide)
  have c72 : covers 391391 5906076 := grow c71 (d := 391391) (by decide) (by decide) (by decide)
  have c73 : covers 435149 6341225 := grow c72 (d := 435149) (by decide) (by decide) (by decide)
  have c74 : covers 462553 6803778 := grow c73 (d := 462553) (by decide) (by decide) (by decide)
  have c75 : covers 489923 7293701 := grow c74 (d := 489923) (by decide) (by decide) (by decide)
  have c76 : covers 514267 7807968 := grow c75 (d := 514267) (by decide) (by decide) (by decide)
  have c77 : covers 537537 8345505 := grow c76 (d := 537537) (by decide) (by decide) (by decide)
  have c78 : covers 588731 8934236 := grow c77 (d := 588731) (by decide) (by decide) (by decide)
  have c79 : covers 635271 9569507 := grow c78 (d := 635271) (by decide) (by decide) (by decide)
  have c80 : covers 663663 10233170 := grow c79 (d := 663663) (by decide) (by decide) (by decide)
  have c81 : covers 695773 10928943 := grow c80 (d := 695773) (by decide) (by decide) (by decide)
  have c82 : covers 702933 11631876 := grow c81 (d := 702933) (by decide) (by decide) (by decide)
  have c83 : covers 726869 12358745 := grow c82 (d := 726869) (by decide) (by decide) (by decide)
  have c84 : covers 769879 13128624 := grow c83 (d := 769879) (by decide) (by decide) (by decide)
  have c85 : covers 830739 13959363 := grow c84 (d := 830739) (by decide) (by decide) (by decide)
  have c86 : covers 897897 14857260 := grow c85 (d := 897897) (by decide) (by decide) (by decide)
  have c87 : covers 909857 15767117 := grow c86 (d := 909857) (by decide) (by decide) (by decide)
  have c88 : covers 951027 16718144 := grow c87 (d := 951027) (by decide) (by decide) (by decide)
  have c89 : covers 998283 17716427 := grow c88 (d := 998283) (by decide) (by decide) (by decide)
  have c90 : covers 1123941 18840368 := grow c89 (d := 1123941) (by decide) (by decide) (by decide)
  have c91 : covers 1174173 20014541 := grow c90 (d := 1174173) (by decide) (by decide) (by decide)
  have c92 : covers 1305447 21319988 := grow c91 (d := 1305447) (by decide) (by decide) (by decide)
  have c93 : covers 1387659 22707647 := grow c92 (d := 1387659) (by decide) (by decide) (by decide)
  have c94 : covers 1469769 24177416 := grow c93 (d := 1469769) (by decide) (by decide) (by decide)
  have c95 : covers 1542801 25720217 := grow c94 (d := 1542801) (by decide) (by decide) (by decide)
  have c96 : covers 1766193 27486410 := grow c95 (d := 1766193) (by decide) (by decide) (by decide)
  have c97 : covers 2087319 29573729 := grow c96 (d := 2087319) (by decide) (by decide) (by decide)
  have c98 : covers 2180607 31754336 := grow c97 (d := 2180607) (by decide) (by decide) (by decide)
  have c99 : covers 2309637 34063973 := grow c98 (d := 2309637) (by decide) (by decide) (by decide)
  have c100 : covers 2329327 36393300 := grow c99 (d := 2329327) (by decide) (by decide) (by decide)
  have c101 : covers 2729571 39122871 := grow c100 (d := 2729571) (by decide) (by decide) (by decide)
  have c102 : covers 3046043 42168914 := grow c101 (d := 3046043) (by decide) (by decide) (by decide)
  have c103 : covers 3599869 45768783 := grow c102 (d := 3599869) (by decide) (by decide) (by decide)
  have c104 : covers 4121117 49889900 := grow c103 (d := 4121117) (by decide) (by decide) (by decide)
  have c105 : covers 4870411 54760311 := grow c104 (d := 4870411) (by decide) (by decide) (by decide)
  have c106 : covers 5088083 59848394 := grow c105 (d := 5088083) (by decide) (by decide) (by decide)
  have c107 : covers 5389153 65237547 := grow c106 (d := 5389153) (by decide) (by decide) (by decide)
  have c108 : covers 5656937 70894484 := grow c107 (d := 5656937) (by decide) (by decide) (by decide)
  have c109 : covers 6368999 77263483 := grow c108 (d := 6368999) (by decide) (by decide) (by decide)
  have c110 : covers 6987981 84251464 := grow c109 (d := 6987981) (by decide) (by decide) (by decide)
  have c111 : covers 7653503 91904967 := grow c110 (d := 7653503) (by decide) (by decide) (by decide)
  have c112 : covers 9138129 101043096 := grow c111 (d := 9138129) (by decide) (by decide) (by decide)
  have c113 : covers 10008427 111051523 := grow c112 (d := 10008427) (by decide) (by decide) (by decide)
  have c114 : covers 10799607 121851130 := grow c113 (d := 10799607) (by decide) (by decide) (by decide)
  have c115 : covers 11828141 133679271 := grow c114 (d := 11828141) (by decide) (by decide) (by decide)
  have c116 : covers 12363351 146042622 := grow c115 (d := 12363351) (by decide) (by decide) (by decide)
  have c117 : covers 14611233 160653855 := grow c116 (d := 14611233) (by decide) (by decide) (by decide)
  have c118 : covers 15264249 175918104 := grow c117 (d := 15264249) (by decide) (by decide) (by decide)
  have c119 : covers 16167459 192085563 := grow c118 (d := 16167459) (by decide) (by decide) (by decide)
  have c120 : covers 16970811 209056374 := grow c119 (d := 16970811) (by decide) (by decide) (by decide)
  have c121 : covers 19106997 228163371 := grow c120 (d := 19106997) (by decide) (by decide) (by decide)
  have c122 : covers 22960509 251123880 := grow c121 (d := 22960509) (by decide) (by decide) (by decide)
  have c123 : covers 30025281 281149161 := grow c122 (d := 30025281) (by decide) (by decide) (by decide)
  have c124 : covers 35484423 316633584 := grow c123 (d := 35484423) (by decide) (by decide) (by decide)
  have c125 : covers 39598559 356232143 := grow c124 (d := 39598559) (by decide) (by decide) (by decide)
  have c126 : covers 53574521 409806664 := grow c125 (d := 53574521) (by decide) (by decide) (by decide)
  have c127 : covers 70058989 479865653 := grow c126 (d := 70058989) (by decide) (by decide) (by decide)
  have c128 : covers 82796987 562662640 := grow c127 (d := 82796987) (by decide) (by decide) (by decide)
  have c129 : covers 118795677 681458317 := grow c128 (d := 118795677) (by decide) (by decide) (by decide)
  have c130 : covers 130109551 811567868 := grow c129 (d := 130109551) (by decide) (by decide) (by decide)
  have c131 : covers 160723563 972291431 := grow c130 (d := 160723563) (by decide) (by decide) (by decide)
  have c132 : covers 210176967 1182468398 := grow c131 (d := 210176967) (by decide) (by decide) (by decide)
  have c133 : covers 248390961 1430859359 := grow c132 (d := 248390961) (by decide) (by decide) (by decide)
  have c134 : covers 390328653 1821188012 := grow c133 (d := 390328653) (by decide) (by decide) (by decide)
  have c135 : covers 910766857 2731954869 := grow c134 (d := 910766857) (by decide) (by decide) (by decide)
  exact c135

namespace Lucas39384469

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 39384469) (b : Bool) : ZMod 39384469 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 39384469) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 39384469) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (2 : ZMod 39384469) ^ ((39384469 - 1 : ℕ) / 1) = 1 := by
  rw [show (39384469 - 1 : ℕ) / 1 =
        [true, false, false, true, false, true, true, false, false, false, true, true, true, true, false, true, false, true, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (2 : ZMod 39384469) ^ ((39384469 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (39384469 - 1 : ℕ) / 2 =
        [true, false, false, true, false, true, true, false, false, false, true, true, true, true, false, true, false, true, true, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (2 : ZMod 39384469) ^ ((39384469 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (39384469 - 1 : ℕ) / 3 =
        [true, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, true, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase3 :
    (2 : ZMod 39384469) ^ ((39384469 - 1 : ℕ) / 40519) ≠ 1 := by
  rw [show (39384469 - 1 : ℕ) / 40519 =
        [true, true, true, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 39384469 := by
  apply lucas_primality 39384469 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 39384469 - 1 = (2^2 * 3^5 * 40519 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 40519 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas39384469

set_option maxHeartbeats 1500000 in
lemma not_six {p q : ℕ} (lo : 21821 ≤ p) (ord : p ≤ q) (hi : q ≤ 17000000)
    (he : 6 + 250422 * (p * q) = 5464350720 * (p + q + 1)) : False := by
  have h1 : 910725120 ≤ 41737 * p := by omega
  have h2 : 910725120 ≤ 41737 * q := by omega
  have eqn : (41737 * p - 910725120) * (41737 * q - 910725120) =
      39384469 * 21060541787 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (41737*p - 910725120 + 910725120) * (41737*q - 910725120 + 910725120) =
        41737*p*(41737*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 39384469 ∣ (41737 * p - 910725120) * (41737 * q - 910725120) :=
    ⟨21060541787, eqn⟩
  have none : ∀ x : ℕ, 21821 ≤ x → x ≤ 17000000 → ¬ 39384469 ∣ 41737 * x - 910725120 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have eq : x + 39384469 * (1355059*k + 31334339) =
        39384469 * (1436*x) + 32598911 := by omega
    have small : 1436*x < 1355059*k + 31334339 := by
      linarith only [eq, b]
    have impossible := Nat.mul_le_mul_left 39384469 (Nat.succ_le_of_lt small)
    linarith only [eq, impossible, Nat.zero_le x]
  rcases Lucas39384469.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 21821 ≤ p) (hi : p ≤ 17000000)
    (small : 10 ≤ E) (big : E ≤ 2731954869 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 2732300571) ∧ (∀ i ∈ b, i ∣ 2732300571) := by
  by_cases h : E ≤ 2731954869
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 10) / p
  let r := (E - 10) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 10 := Nat.mod_add_div _ _
  have lk : 10 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 9 by omega)
    omega
  have uk : k ≤ 2731954869 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 2731954870 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 10) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 21821 ≤ p) (lt : p < q) (hi : q ≤ 17000000)
    (small : 10 ≤ E) (big : E ≤ 2732300571 * p + 2731954869 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 2732300571) ∧ (∀ i ∈ b, i ∣ 2732300571) ∧ (∀ i ∈ c, i ∣ 2732300571) := by
  by_cases low : E ≤ 2731954869 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 2732300571 * p + 10 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 10 ≤ E - 2732300571 * p by omega) (by omega)
    refine ⟨a, {2732300571}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 1000000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 10 ≤ E - 1000000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 2732300571) : p * i ∈ (2732300571 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 2732300571 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 21821 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (2732300571 * p * q).properDivisors, d) = 2732300571 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 2732300571) ∧ (∀ i ∈ b, i ∣ 2732300571) ∧ (∀ i ∈ c, i ∣ 2732300571)) :
    Nat.Pseudoperfect (2732300571 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (2732300571 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 2732300571 < 2732300571 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 2732300571 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (2732300571 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 21821 ≤ p) (lt : p < q)
    (bound : 2732300571 * p * q < 10 ^ 21) : ¬ Nat.Weird (2732300571 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (2732300571 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (2732300571 * p * q).divisors, d) = 5464350720 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 2732300571 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 2732300571 * p * q < ∑ d ∈ (2732300571 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 250422 * (p * q) = 5464350720 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 21821 * p + 21821 * q ≤ p * q + 21821 * 21821 := by
    nlinarith [show 21821 ≤ q from lo.trans lt.le]
  have hi : q ≤ 17000000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2732300571 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 2732300571 * p + 2731954869 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 6 := by
    intro eq
    exact not_six lo lt.le hi (by rw [eq] at he; exact he)
  have small : 10 ≤ E := by
    have mul6 {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 6) (eq : e + 6*u = 6*v) : 10 ≤ e := by
      omega
    exact mul6 (u := 41737*(p*q)) (v := 910725120*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 181 ≤ p)
    (hd : Nat.Deficient (2732300571 * p)) : 21821 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 21821 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 2732300571 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (2732300571 * p ^ a * q ^ b) := by
  have high : 21821 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 21821 ≤ x → i ≤ k → 21821 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 2732300571 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 2732300571 * 21821 ^ 2 * 21821 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 2732300571 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 2732300571 * 21821 ^ 1 * 21821 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt bound

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 2732300571)
    (ineq : 2 * (2732300571 * r) * (r + 1) ≤ 5464350720 * (1 + r + r^2)) :
    ¬ Nat.Deficient (2732300571 * r) := by
  intro hd
  have small := small_sum hd
  have full := sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 2732300571 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

set_option maxHeartbeats 1800000 in
lemma square_cutoff {p : ℕ} (hp : p.Prime) (hl : 181 ≤ p)
    (hd : Nat.Deficient (489081802209*p)) : 67608 ≤ p := by
  have c : p.Coprime 489081802209 := by
    rw [show 489081802209 = 2732300571 * 179 by decide]
    exact (base_coprime hp hl).mul_right
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have full := sigma_base
  rw [show 2732300571 = 15264249 * 179 by decide,
    (show Nat.Coprime 15264249 179 by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 179 by norm_num)] at full
  have pref : (∑ i ∈ Nat.divisors 15264249, i) = 30357504 := by linarith only [full]
  have sq : (∑ i ∈ ((179 : ℕ)^2).divisors, i) = 32221 := by
    rw [Nat.sum_divisors_prime_pow (show Nat.Prime 179 by norm_num)]
    norm_num [Finset.sum_range_succ]
  have sm : (∑ i ∈ Nat.divisors 489081802209, i) = 978149136384 := by
    rw [show 489081802209 = 15264249 * 179^2 by decide,
      (show Nat.Coprime 15264249 (179^2) by decide).sum_divisors_mul, pref, sq]
  have small := small_sum hd
  rw [c.symm.sum_divisors_mul, sm, sigma_prime hp] at small
  omega

end Deficient179

set_option maxHeartbeats 5500000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (7, 1, true), (11, 1, true), (13, 2, true), (17, 1, false), (23, 1, false), (179, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 181) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 1 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 7 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 11 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 13 := h3.2.1.symm
  have he3 : 2 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 17 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 23 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 179 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_nil_left_iff.mp s7 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 7^e1 * 11^e2 * 13^e3 * 17^e4 * 23^e5 * 179^e6 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 2732300571 * p * q ∣ 3^e0 * 7^e1 * 11^e2 * 13^e3 * 17^e4 * 23^e5 * 179^e6 * p^a * q^b := by
    rw [show 2732300571 = 3 * 7 * 11 * 13^2 * 17 * 23 * 179 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 13 he3)) (pow_dvd_pow 17 he4)) (pow_dvd_pow 23 he5)) (pow_dvd_pow 179 he6)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (2732300571 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 2732300571 * p by positivity)
  have strong := Deficient179.cutoff hp lo hd
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 2732300571 * 17 ∣ 3^e0 * 7^e1 * 11^e2 * 13^e3 * 17^e4 * 23^e5 * 179^e6 * p^a * q^b := by
      rw [show 2732300571 * 17 = 3 * 7 * 11 * 13^2 * 17^2 * 23 * 179 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 13 he3)) (pow_dvd_pow 17 (show 2 ≤ e4 by omega))) (pow_dvd_pow 23 he5)) (pow_dvd_pow 179 he6)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 2732300571 * 17 < 2732300571 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 2732300571 strong) (show 21821 ≤ q by omega)
      omega
    exact Deficient179.no_extra (r := 17) (m := 160723563) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 2732300571 * 23 ∣ 3^e0 * 7^e1 * 11^e2 * 13^e3 * 17^e4 * 23^e5 * 179^e6 * p^a * q^b := by
      rw [show 2732300571 * 23 = 3 * 7 * 11 * 13^2 * 17 * 23^2 * 179 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 13 he3)) (pow_dvd_pow 17 he4)) (pow_dvd_pow 23 (show 2 ≤ e5 by omega))) (pow_dvd_pow 179 he6)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 2732300571 * 23 < 2732300571 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 2732300571 strong) (show 21821 ≤ q by omega)
      omega
    exact Deficient179.no_extra (r := 23) (m := 118795677) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one6 : e6 = 1 := by
    by_contra bad
    have hv : 489081802209 * p * q ∣ 3^e0 * 7^e1 * 11^e2 * 13^e3 * 17^e4 * 23^e5 * 179^e6 * p^a * q^b := by
      rw [show 489081802209 = 3 * 7 * 11 * 13^2 * 17 * 23 * 179^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 13 he3)) (pow_dvd_pow 17 he4)) (pow_dvd_pow 23 he5)) (pow_dvd_pow 179 (show 2 ≤ e6 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    have hdef : Nat.Deficient (489081802209*p) := by
      apply hproper
      apply Nat.mem_properDivisors.mpr
      refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
        (show 0 < 489081802209*p by positivity)
    have hh := Deficient179.square_cutoff hp lo hdef
    have l := Nat.mul_le_mul (Nat.mul_le_mul_left 489081802209 hh) (show 67608 ≤ q by omega)
    omega
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have one3 : e3 = 2 := (h3.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, one6] at hlt hw
  exact Deficient179.tail hp hq strong (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  exact close_case
