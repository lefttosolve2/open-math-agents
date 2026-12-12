import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends the three-block argument of my PR 266863 and the Lucas
-- certificate method of my PR 267012. Here the only positive excess
-- below the interval is 30, impossible by a shifted factorization.

namespace Deficient2473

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 2475 ≤ p) :
    p.Coprime 280912014435 := by
  rw [show 280912014435 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 2473 → p.Coprime k := by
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
  have c6 : p.Coprime (43) := by
    exact h 43 (by decide) (by decide)
  have c7 : p.Coprime (2473) := by
    exact h 2473 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 280912014435, d) = 561801461760 := by
  rw [show 280912014435 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 43) (2473) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (43) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 43 by norm_num),
    sigma_prime (show Nat.Prime 2473 by norm_num)]


def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 280912014435 ∧ x ≤ m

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
    (div : d ∣ 280912014435) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
lemma block : covers 93637338145 280793341932 := by
  have c0 := seed
  have c1 : covers 39 108 := grow c0 (d := 39) (by decide) (by decide) (by decide)
  have c2 : covers 69 177 := grow c1 (d := 69) (by decide) (by decide) (by decide)
  have c3 : covers 129 306 := grow c2 (d := 129) (by decide) (by decide) (by decide)
  have c4 : covers 247 553 := grow c3 (d := 247) (by decide) (by decide) (by decide)
  have c5 : covers 465 1018 := grow c4 (d := 465) (by decide) (by decide) (by decide)
  have c6 : covers 897 1915 := grow c5 (d := 897) (by decide) (by decide) (by decide)
  have c7 : covers 1767 3682 := grow c6 (d := 1767) (by decide) (by decide) (by decide)
  have c8 : covers 3565 7247 := grow c7 (d := 3565) (by decide) (by decide) (by decide)
  have c9 : covers 6665 13912 := grow c8 (d := 6665) (by decide) (by decide) (by decide)
  have c10 : covers 13547 27459 := grow c9 (d := 13547) (by decide) (by decide) (by decide)
  have c11 : covers 25327 52786 := grow c10 (d := 25327) (by decide) (by decide) (by decide)
  have c12 : covers 51987 104773 := grow c11 (d := 51987) (by decide) (by decide) (by decide)
  have c13 : covers 96447 201220 := grow c12 (d := 96447) (by decide) (by decide) (by decide)
  have c14 : covers 192855 394075 := grow c13 (d := 192855) (by decide) (by decide) (by decide)
  have c15 : covers 383315 777390 := grow c14 (d := 383315) (by decide) (by decide) (by decide)
  have c16 : covers 739427 1516817 := grow c15 (d := 739427) (by decide) (by decide) (by decide)
  have c17 : covers 1456597 2973414 := grow c16 (d := 1456597) (by decide) (by decide) (by decide)
  have c18 : covers 2912605 5886019 := grow c17 (d := 2912605) (by decide) (by decide) (by decide)
  have c19 : covers 5403505 11289524 := grow c18 (d := 5403505) (by decide) (by decide) (by decide)
  have c20 : covers 6912035 18201559 := grow c19 (d := 6912035) (by decide) (by decide) (by decide)
  have c21 : covers 7282985 25484544 := grow c20 (d := 7282985) (by decide) (by decide) (by decide)
  have c22 : covers 7337391 32821935 := grow c21 (d := 7337391) (by decide) (by decide) (by decide)
  have c23 : covers 7572773 40394708 := grow c22 (d := 7572773) (by decide) (by decide) (by decide)
  have c24 : covers 8737815 49132523 := grow c23 (d := 8737815) (by decide) (by decide) (by decide)
  have c25 : covers 8816245 57948768 := grow c24 (d := 8816245) (by decide) (by decide) (by decide)
  have c26 : covers 9162465 67111233 := grow c25 (d := 9162465) (by decide) (by decide) (by decide)
  have c27 : covers 9889527 77000760 := grow c26 (d := 9889527) (by decide) (by decide) (by decide)
  have c28 : covers 10102205 87102965 := grow c27 (d := 10102205) (by decide) (by decide) (by decide)
  have c29 : covers 11091405 98194370 := grow c28 (d := 11091405) (by decide) (by decide) (by decide)
  have c30 : covers 12228985 110423355 := grow c29 (d := 12228985) (by decide) (by decide) (by decide)
  have c31 : covers 14049113 124472468 := grow c30 (d := 14049113) (by decide) (by decide) (by decide)
  have c32 : covers 14949285 139421753 := grow c31 (d := 14949285) (by decide) (by decide) (by decide)
  have c33 : covers 16210515 155632268 := grow c32 (d := 16210515) (by decide) (by decide) (by decide)
  have c34 : covers 16482545 172114813 := grow c33 (d := 16482545) (by decide) (by decide) (by decide)
  have c35 : covers 18935761 191050574 := grow c34 (d := 18935761) (by decide) (by decide) (by decide)
  have c36 : covers 20736105 211786679 := grow c35 (d := 20736105) (by decide) (by decide) (by decide)
  have c37 : covers 21848955 233635634 := grow c36 (d := 21848955) (by decide) (by decide) (by decide)
  have c38 : covers 22718319 256353953 := grow c37 (d := 22718319) (by decide) (by decide) (by decide)
  have c39 : covers 22922237 279276190 := grow c38 (d := 22922237) (by decide) (by decide) (by decide)
  have c40 : covers 26265733 305541923 := grow c39 (d := 26265733) (by decide) (by decide) (by decide)
  have c41 : covers 26448735 331990658 := grow c40 (d := 26448735) (by decide) (by decide) (by decide)
  have c42 : covers 30306615 362297273 := grow c41 (d := 30306615) (by decide) (by decide) (by decide)
  have c43 : covers 31795361 394092634 := grow c42 (d := 31795361) (by decide) (by decide) (by decide)
  have c44 : covers 33501731 427594365 := grow c43 (d := 33501731) (by decide) (by decide) (by decide)
  have c45 : covers 36686955 464281320 := grow c44 (d := 36686955) (by decide) (by decide) (by decide)
  have c46 : covers 37863865 502145185 := grow c45 (d := 37863865) (by decide) (by decide) (by decide)
  have c47 : covers 42147339 544292524 := grow c46 (d := 42147339) (by decide) (by decide) (by decide)
  have c48 : covers 42854617 587147141 := grow c47 (d := 42854617) (by decide) (by decide) (by decide)
  have c49 : covers 46470143 633617284 := grow c48 (d := 46470143) (by decide) (by decide) (by decide)
  have c50 : covers 49447635 683064919 := grow c49 (d := 49447635) (by decide) (by decide) (by decide)
  have c51 : covers 56807283 739872202 := grow c50 (d := 56807283) (by decide) (by decide) (by decide)
  have c52 : covers 62633671 802505873 := grow c51 (d := 62633671) (by decide) (by decide) (by decide)
  have c53 : covers 68766711 871272584 := grow c52 (d := 68766711) (by decide) (by decide) (by decide)
  have c54 : covers 70245565 941518149 := grow c53 (d := 70245565) (by decide) (by decide) (by decide)
  have c55 : covers 75819707 1017337856 := grow c54 (d := 75819707) (by decide) (by decide) (by decide)
  have c56 : covers 78797199 1096135055 := grow c55 (d := 78797199) (by decide) (by decide) (by decide)
  have c57 : covers 94678805 1190813860 := grow c56 (d := 94678805) (by decide) (by decide) (by decide)
  have c58 : covers 95386083 1286199943 := grow c57 (d := 95386083) (by decide) (by decide) (by decide)
  have c59 : covers 100505193 1386705136 := grow c58 (d := 100505193) (by decide) (by decide) (by decide)
  have c60 : covers 113591595 1500296731 := grow c59 (d := 113591595) (by decide) (by decide) (by decide)
  have c61 : covers 114611185 1614907916 := grow c60 (d := 114611185) (by decide) (by decide) (by decide)
  have c62 : covers 128563851 1743471767 := grow c61 (d := 128563851) (by decide) (by decide) (by decide)
  have c63 : covers 131328665 1874800432 := grow c62 (d := 131328665) (by decide) (by decide) (by decide)
  have c64 : covers 139410429 2014210861 := grow c63 (d := 139410429) (by decide) (by decide) (by decide)
  have c65 : covers 158976805 2173187666 := grow c64 (d := 158976805) (by decide) (by decide) (by decide)
  have c66 : covers 167508655 2340696321 := grow c65 (d := 167508655) (by decide) (by decide) (by decide)
  have c67 : covers 187901013 2528597334 := grow c66 (d := 187901013) (by decide) (by decide) (by decide)
  have c68 : covers 210736695 2739334029 := grow c67 (d := 210736695) (by decide) (by decide) (by decide)
  have c69 : covers 214273085 2953607114 := grow c68 (d := 214273085) (by decide) (by decide) (by decide)
  have c70 : covers 227459121 3181066235 := grow c69 (d := 227459121) (by decide) (by decide) (by decide)
  have c71 : covers 232350715 3413416950 := grow c70 (d := 232350715) (by decide) (by decide) (by decide)
  have c72 : covers 284036415 3697453365 := grow c71 (d := 284036415) (by decide) (by decide) (by decide)
  have c73 : covers 313168355 4010621720 := grow c72 (d := 313168355) (by decide) (by decide) (by decide)
  have c74 : covers 343833555 4354455275 := grow c73 (d := 343833555) (by decide) (by decide) (by decide)
  have c75 : covers 379098535 4733553810 := grow c74 (d := 379098535) (by decide) (by decide) (by decide)
  have c76 : covers 393985995 5127539805 := grow c75 (d := 393985995) (by decide) (by decide) (by decide)
  have c77 : covers 435522503 5563062308 := grow c76 (d := 435522503) (by decide) (by decide) (by decide)
  have c78 : covers 476930415 6039992723 := grow c77 (d := 476930415) (by decide) (by decide) (by decide)
  have c79 : covers 502525965 6542518688 := grow c78 (d := 502525965) (by decide) (by decide) (by decide)
  have c80 : covers 604111859 7146630547 := grow c79 (d := 604111859) (by decide) (by decide) (by decide)
  have c81 : covers 642819255 7789449802 := grow c80 (d := 642819255) (by decide) (by decide) (by decide)
  have c82 : covers 697052145 8486501947 := grow c81 (d := 697052145) (by decide) (by decide) (by decide)
  have c83 : covers 814237723 9300739670 := grow c82 (d := 814237723) (by decide) (by decide) (by decide)
  have c84 : covers 939505065 10240244735 := grow c83 (d := 939505065) (by decide) (by decide) (by decide)
  have c85 : covers 985656191 11225900926 := grow c84 (d := 985656191) (by decide) (by decide) (by decide)
  have c86 : covers 1137295605 12363196531 := grow c85 (d := 1137295605) (by decide) (by decide) (by decide)
  have c87 : covers 1306567509 13669764040 := grow c86 (d := 1306567509) (by decide) (by decide) (by decide)
  have c88 : covers 1440574433 15110338473 := grow c87 (d := 1440574433) (by decide) (by decide) (by decide)
  have c89 : covers 1812335577 16922674050 := grow c88 (d := 1812335577) (by decide) (by decide) (by decide)
  have c90 : covers 2177612515 19100286565 := grow c89 (d := 2177612515) (by decide) (by decide) (by decide)
  have c91 : covers 2442713169 21542999734 := grow c90 (d := 2442713169) (by decide) (by decide) (by decide)
  have c92 : covers 2956968573 24499968307 := grow c91 (d := 2956968573) (by decide) (by decide) (by decide)
  have c93 : covers 3020559295 27520527602 := grow c92 (d := 3020559295) (by decide) (by decide) (by decide)
  have c94 : covers 4071188615 31591716217 := grow c93 (d := 4071188615) (by decide) (by decide) (by decide)
  have c95 : covers 4321723299 35913439516 := grow c94 (d := 4321723299) (by decide) (by decide) (by decide)
  have c96 : covers 4928280955 40841720471 := grow c95 (d := 4928280955) (by decide) (by decide) (by decide)
  have c97 : covers 6532837545 47374558016 := grow c96 (d := 6532837545) (by decide) (by decide) (by decide)
  have c98 : covers 7202872165 54577430181 := grow c97 (d := 7202872165) (by decide) (by decide) (by decide)
  have c99 : covers 9061677885 63639108066 := grow c98 (d := 9061677885) (by decide) (by decide) (by decide)
  have c100 : covers 12213565845 75852673911 := grow c99 (d := 12213565845) (by decide) (by decide) (by decide)
  have c101 : covers 14784842865 90637516776 := grow c100 (d := 14784842865) (by decide) (by decide) (by decide)
  have c102 : covers 18727467629 109364984405 := grow c101 (d := 18727467629) (by decide) (by decide) (by decide)
  have c103 : covers 21608616495 130973600900 := grow c102 (d := 21608616495) (by decide) (by decide) (by decide)
  have c104 : covers 56182402887 187156003787 := grow c103 (d := 56182402887) (by decide) (by decide) (by decide)
  have c105 : covers 93637338145 280793341932 := grow c104 (d := 93637338145) (by decide) (by decide) (by decide)
  exact c105

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 28617541) (b : Bool) : ZMod 28617541 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 28617541) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 28617541) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 1) = 1 := by
  rw [show (28617541 - 1 : ℕ) / 1 =
        [true, true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 2 =
        [true, true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 3 =
        [true, false, false, true, false, false, false, true, true, false, false, false, true, true, true, false, false, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase3 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 5 =
        [true, false, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase4 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 7 =
        [true, true, true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase5 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 61) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 61 =
        [true, true, true, false, false, true, false, true, false, false, false, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase6 :
    (6 : ZMod 28617541) ^ ((28617541 - 1 : ℕ) / 1117) ≠ 1 := by
  rw [show (28617541 - 1 : ℕ) / 1117 =
        [true, true, false, false, true, false, false, false, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma large_prime : Nat.Prime 28617541 := by
  apply lucas_primality 28617541 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 28617541 - 1 = (2^2 * 3 * 5 * 7 * 61 * 1117 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 61 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 1117 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

set_option maxHeartbeats 1500000 in
lemma not_thirty {p q : ℕ} (lo : 24907 ≤ p) (ord : p ≤ q) (hi : q ≤ 145000)
    (he : 30 + 22567110 * (p * q) = 561801461760 * (p + q + 1)) : False := by
  have h1 : 18726715392 ≤ 752237 * p := by omega
  have h2 : 18726715392 ≤ 752237 * q := by omega
  have eqn : (752237 * p - 18726715392) * (752237 * q - 18726715392) =
      28617541 * 12254859923191 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have hd : 28617541 ∣ (752237 * p - 18726715392) * (752237 * q - 18726715392) :=
    ⟨12254859923191, eqn⟩
  have none : ∀ x : ℕ, 24907 ≤ x → x ≤ 145000 → ¬ 28617541 ∣ 752237 * x - 18726715392 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have eq : x + 28617541 * (9017582*k + 5900915514) =
        28617541 * (237035*x) + 21408930 := by omega
    have small : 237035*x < 9017582*k + 5900915514 := by
      linarith only [eq, b]
    have impossible := Nat.mul_le_mul_left 28617541 (Nat.succ_le_of_lt small)
    linarith only [eq, impossible, Nat.zero_le x]
  rcases large_prime.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 24907 ≤ p) (hi : p ≤ 145000)
    (small : 31 ≤ E) (big : E ≤ 280793341932 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 280912014435) ∧ (∀ i ∈ b, i ∣ 280912014435) := by
  by_cases h : E ≤ 280793341932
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
  have uk : k ≤ 280793341932 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 280793341933 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 24907 ≤ p) (lt : p < q) (hi : q ≤ 145000)
    (small : 31 ≤ E) (big : E ≤ 561560000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 280912014435) ∧ (∀ i ∈ b, i ∣ 280912014435) ∧ (∀ i ∈ c, i ∣ 280912014435) := by
  by_cases low : E ≤ 280793341932 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 280780000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 280780000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 280912014435) : p * i ∈ (280912014435 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 280912014435 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 24907 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (280912014435 * p * q).properDivisors, d) = 280912014435 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 280912014435) ∧ (∀ i ∈ b, i ∣ 280912014435) ∧ (∀ i ∈ c, i ∣ 280912014435)) :
    Nat.Pseudoperfect (280912014435 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (280912014435 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 280912014435 < 280912014435 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 280912014435 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (280912014435 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 24907 ≤ p) (lt : p < q)
    (bound : 280912014435 * p * q < 10 ^ 21) : ¬ Nat.Weird (280912014435 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (280912014435 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (280912014435 * p * q).divisors, d) = 561801461760 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 280912014435 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 280912014435 * p * q < ∑ d ∈ (280912014435 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 22567110 * (p * q) = 561801461760 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 24907 * p + 24907 * q ≤ p * q + 24907 * 24907 := by
    nlinarith [show 24907 ≤ q from lo.trans lt.le]
  have hi : q ≤ 145000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 280912014435 lo)
    rw [mul_assoc] at l bound
    omega
  have big : E ≤ 561560000000 * p := by omega
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by omega
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 2475 ≤ p)
    (hd : Nat.Deficient (280912014435 * p)) : 24907 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  have h : 24895 ≤ p := by omega
  by_contra bad
  have hi : p ≤ 24906 := by omega
  interval_cases p <;> norm_num at hp

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 24907 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 280912014435 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (280912014435 * p ^ a * q ^ b) := by
  have high : 24907 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 24907 ≤ x → i ≤ k → 24907 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 280912014435 * 24907 ^ 2 * 24907 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 280912014435 * 24907 ^ 1 * 24907 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt bound

end Deficient2473

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2473, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2475) ∧ ys.length = 2 →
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
  have hx6 : x6 = 43 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 2473 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 43^e6 * 2473^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 280912014435 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 43^e6 * 2473^e7 * p^a * q^b := by
    rw [show 280912014435 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 43 he6)) (pow_dvd_pow 2473 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (280912014435 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 280912014435 * p by positivity)
  have strong := Deficient2473.cutoff hp lo hd
  have one : e7 = 1 := by
    by_contra bad
    have hv : 280912014435 * 2473 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 43^e6 * 2473^e7 * p^a * q^b := by
      rw [show 280912014435 * 2473 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 43 he6)) (pow_dvd_pow 2473 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    have low := Nat.mul_le_mul (Nat.mul_le_mul_left (280912014435 * 2473) strong) (show 24907 ≤ q by omega)
    omega
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have one3 : e3 = 1 := (h3.2.2.2 rfl).symm
  have one4 : e4 = 1 := (h4.2.2.2 rfl).symm
  have one5 : e5 = 1 := (h5.2.2.2 rfl).symm
  have one6 : e6 = 1 := (h6.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, one6, one] at hlt hw
  exact Deficient2473.tail hp hq strong (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  exact close_case
