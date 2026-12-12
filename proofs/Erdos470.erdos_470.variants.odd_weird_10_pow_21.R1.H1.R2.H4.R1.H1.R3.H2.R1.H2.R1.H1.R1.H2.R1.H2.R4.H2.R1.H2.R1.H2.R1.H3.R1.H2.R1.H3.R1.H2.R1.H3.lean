import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapted from my PRs 270231 and 267012. Exclude extra exponents
-- by deficiency or size, then fill the excess using three blocks.
-- A shifted product and Lucas certificate exclude excess 30.

namespace Deficient439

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 441 ≤ p) :
    p.Coprime 54505473945 := by
  rw [show 54505473945 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 439 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 439 → p.Coprime k := by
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
  have c7 : p.Coprime (439) := by
    exact h 439 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 54505473945, d) = 108999475200 := by
  rw [show 54505473945 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 439 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 47) (439) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 439 by norm_num)]


def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 54505473945 ∧ x ≤ m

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
    (div : d ∣ 54505473945) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
lemma block : covers 18168491315 54461521597 := by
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
  have c11 : covers 28535 57376 := grow c10 (d := 28535) (by decide) (by decide) (by decide)
  have c12 : covers 56823 114199 := grow c11 (d := 56823) (by decide) (by decide) (by decide)
  have c13 : covers 108433 222632 := grow c12 (d := 108433) (by decide) (by decide) (by decide)
  have c14 : covers 210795 433427 := grow c13 (d := 210795) (by decide) (by decide) (by decide)
  have c15 : covers 415245 848672 := grow c14 (d := 415245) (by decide) (by decide) (by decide)
  have c16 : covers 804687 1653359 := grow c15 (d := 804687) (by decide) (by decide) (by decide)
  have c17 : covers 1626495 3279854 := grow c16 (d := 1626495) (by decide) (by decide) (by decide)
  have c18 : covers 1918869 5198723 := grow c17 (d := 1918869) (by decide) (by decide) (by decide)
  have c19 : covers 1960135 7158858 := grow c18 (d := 1960135) (by decide) (by decide) (by decide)
  have c20 : covers 1968915 9127773 := grow c19 (d := 1968915) (by decide) (by decide) (by decide)
  have c21 : covers 2178215 11305988 := grow c20 (d := 2178215) (by decide) (by decide) (by decide)
  have c22 : covers 2372795 13678783 := grow c21 (d := 2372795) (by decide) (by decide) (by decide)
  have c23 : covers 2493959 16172742 := grow c22 (d := 2493959) (by decide) (by decide) (by decide)
  have c24 : covers 2641665 18814407 := grow c23 (d := 2641665) (by decide) (by decide) (by decide)
  have c25 : covers 2653755 21468162 := grow c24 (d := 2653755) (by decide) (by decide) (by decide)
  have c26 : covers 2877645 24345807 := grow c25 (d := 2877645) (by decide) (by decide) (by decide)
  have c27 : covers 3183545 27529352 := grow c26 (d := 3183545) (by decide) (by decide) (by decide)
  have c28 : covers 3198115 30727467 := grow c27 (d := 3198115) (by decide) (by decide) (by decide)
  have c29 : covers 3361423 34088890 := grow c28 (d := 3361423) (by decide) (by decide) (by decide)
  have c30 : covers 3878565 37967455 := grow c29 (d := 3878565) (by decide) (by decide) (by decide)
  have c31 : covers 4005105 41972560 := grow c30 (d := 4005105) (by decide) (by decide) (by decide)
  have c32 : covers 4023435 45995995 := grow c31 (d := 4023435) (by decide) (by decide) (by decide)
  have c33 : covers 4069091 50065086 := grow c32 (d := 4069091) (by decide) (by decide) (by decide)
  have c34 : covers 4695105 54760191 := grow c33 (d := 4695105) (by decide) (by decide) (by decide)
  have c35 : covers 5096351 59856542 := grow c34 (d := 5096351) (by decide) (by decide) (by decide)
  have c36 : covers 5398185 65254727 := grow c35 (d := 5398185) (by decide) (by decide) (by decide)
  have c37 : covers 5880405 71135132 := grow c36 (d := 5880405) (by decide) (by decide) (by decide)
  have c38 : covers 5947133 77082265 := grow c37 (d := 5947133) (by decide) (by decide) (by decide)
  have c39 : covers 6169267 83251532 := grow c38 (d := 6169267) (by decide) (by decide) (by decide)
  have c40 : covers 6534645 89786177 := grow c39 (d := 6534645) (by decide) (by decide) (by decide)
  have c41 : covers 7118385 96904562 := grow c40 (d := 7118385) (by decide) (by decide) (by decide)
  have c42 : covers 7481877 104386439 := grow c41 (d := 7481877) (by decide) (by decide) (by decide)
  have c43 : covers 8277217 112663656 := grow c42 (d := 8277217) (by decide) (by decide) (by decide)
  have c44 : covers 8315099 120978755 := grow c43 (d := 8315099) (by decide) (by decide) (by decide)
  have c45 : covers 9016621 129995376 := grow c44 (d := 9016621) (by decide) (by decide) (by decide)
  have c46 : covers 9550635 139546011 := grow c45 (d := 9550635) (by decide) (by decide) (by decide)
  have c47 : covers 9594345 149140356 := grow c46 (d := 9594345) (by decide) (by decide) (by decide)
  have c48 : covers 10084269 159224625 := grow c47 (d := 10084269) (by decide) (by decide) (by decide)
  have c49 : covers 12152837 171377462 := grow c48 (d := 12152837) (by decide) (by decide) (by decide)
  have c50 : covers 12207273 183584735 := grow c49 (d := 12207273) (by decide) (by decide) (by decide)
  have c51 : covers 12469795 196054530 := grow c50 (d := 12469795) (by decide) (by decide) (by decide)
  have c52 : covers 14711329 210765859 := grow c51 (d := 14711329) (by decide) (by decide) (by decide)
  have c53 : covers 15289053 226054912 := grow c52 (d := 15289053) (by decide) (by decide) (by decide)
  have c54 : covers 16807115 242862027 := grow c53 (d := 16807115) (by decide) (by decide) (by decide)
  have c55 : covers 17841399 260703426 := grow c54 (d := 17841399) (by decide) (by decide) (by decide)
  have c56 : covers 18507801 279211227 := grow c55 (d := 18507801) (by decide) (by decide) (by decide)
  have c57 : covers 20345455 299556682 := grow c56 (d := 20345455) (by decide) (by decide) (by decide)
  have c58 : covers 24831651 324388333 := grow c57 (d := 24831651) (by decide) (by decide) (by decide)
  have c59 : covers 24945297 349333630 := grow c58 (d := 24945297) (by decide) (by decide) (by decide)
  have c60 : covers 25481755 374815385 := grow c59 (d := 25481755) (by decide) (by decide) (by decide)
  have c61 : covers 27049863 401865248 := grow c60 (d := 27049863) (by decide) (by decide) (by decide)
  have c62 : covers 29735665 431600913 := grow c61 (d := 29735665) (by decide) (by decide) (by decide)
  have c63 : covers 30846335 462447248 := grow c62 (d := 30846335) (by decide) (by decide) (by decide)
  have c64 : covers 36458511 498905759 := grow c63 (d := 36458511) (by decide) (by decide) (by decide)
  have c65 : covers 37409385 536315144 := grow c64 (d := 37409385) (by decide) (by decide) (by decide)
  have c66 : covers 41386085 577701229 := grow c65 (d := 41386085) (by decide) (by decide) (by decide)
  have c67 : covers 41575495 619276724 := grow c66 (d := 41575495) (by decide) (by decide) (by decide)
  have c68 : covers 44133987 663410711 := grow c67 (d := 44133987) (by decide) (by decide) (by decide)
  have c69 : covers 45083105 708493816 := grow c68 (d := 45083105) (by decide) (by decide) (by decide)
  have c70 : covers 50421345 758915161 := grow c69 (d := 50421345) (by decide) (by decide) (by decide)
  have c71 : covers 60764185 819679346 := grow c70 (d := 60764185) (by decide) (by decide) (by decide)
  have c72 : covers 61036365 880715711 := grow c71 (d := 61036365) (by decide) (by decide) (by decide)
  have c73 : covers 73556645 954272356 := grow c72 (d := 73556645) (by decide) (by decide) (by decide)
  have c74 : covers 76445265 1030717621 := grow c73 (d := 76445265) (by decide) (by decide) (by decide)
  have c75 : covers 77312729 1108030350 := grow c74 (d := 77312729) (by decide) (by decide) (by decide)
  have c76 : covers 89206995 1197237345 := grow c75 (d := 89206995) (by decide) (by decide) (by decide)
  have c77 : covers 92539005 1289776350 := grow c76 (d := 92539005) (by decide) (by decide) (by decide)
  have c78 : covers 117216073 1406992423 := grow c77 (d := 117216073) (by decide) (by decide) (by decide)
  have c79 : covers 124158255 1531150678 := grow c78 (d := 124158255) (by decide) (by decide) (by decide)
  have c80 : covers 124726485 1655877163 := grow c79 (d := 124726485) (by decide) (by decide) (by decide)
  have c81 : covers 135249315 1791126478 := grow c80 (d := 135249315) (by decide) (by decide) (by decide)
  have c82 : covers 157986881 1949113359 := grow c81 (d := 157986881) (by decide) (by decide) (by decide)
  have c83 : covers 182292555 2131405914 := grow c82 (d := 182292555) (by decide) (by decide) (by decide)
  have c84 : covers 191247277 2322653191 := grow c83 (d := 191247277) (by decide) (by decide) (by decide)
  have c85 : covers 220669935 2543323126 := grow c84 (d := 220669935) (by decide) (by decide) (by decide)
  have c86 : covers 231938187 2775261313 := grow c85 (d := 231938187) (by decide) (by decide) (by decide)
  have c87 : covers 279515251 3054776564 := grow c86 (d := 279515251) (by decide) (by decide) (by decide)
  have c88 : covers 351648219 3406424783 := grow c87 (d := 351648219) (by decide) (by decide) (by decide)
  have c89 : covers 386563645 3792988428 := grow c88 (d := 386563645) (by decide) (by decide) (by decide)
  have c90 : covers 473960643 4266949071 := grow c89 (d := 473960643) (by decide) (by decide) (by decide)
  have c91 : covers 573741831 4840690902 := grow c90 (d := 573741831) (by decide) (by decide) (by decide)
  have c92 : covers 586080365 5426771267 := grow c91 (d := 586080365) (by decide) (by decide) (by decide)
  have c93 : covers 789934405 6216705672 := grow c92 (d := 789934405) (by decide) (by decide) (by decide)
  have c94 : covers 838545753 7055251425 := grow c93 (d := 838545753) (by decide) (by decide) (by decide)
  have c95 : covers 956236385 8011487810 := grow c94 (d := 956236385) (by decide) (by decide) (by decide)
  have c96 : covers 1159690935 9171178745 := grow c95 (d := 1159690935) (by decide) (by decide) (by decide)
  have c97 : covers 1397576255 10568755000 := grow c96 (d := 1397576255) (by decide) (by decide) (by decide)
  have c98 : covers 1758241095 12326996095 := grow c97 (d := 1758241095) (by decide) (by decide) (by decide)
  have c99 : covers 2369803215 14696799310 := grow c98 (d := 2369803215) (by decide) (by decide) (by decide)
  have c100 : covers 2868709155 17565508465 := grow c99 (d := 2868709155) (by decide) (by decide) (by decide)
  have c101 : covers 3633698263 21199206728 := grow c100 (d := 3633698263) (by decide) (by decide) (by decide)
  have c102 : covers 4192728765 25391935493 := grow c101 (d := 4192728765) (by decide) (by decide) (by decide)
  have c103 : covers 10901094789 36293030282 := grow c102 (d := 10901094789) (by decide) (by decide) (by decide)
  have c104 : covers 18168491315 54461521597 := grow c103 (d := 18168491315) (by decide) (by decide) (by decide)
  exact c104

namespace Lucas1118137

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1118137) (b : Bool) : ZMod 1118137 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 1118137) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 1118137) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2500000 in
lemma powerCase0 :
    (7 : ZMod 1118137) ^ ((1118137 - 1 : ℕ) / 1) = 1 := by
  rw [show (1118137 - 1 : ℕ) / 1 =
        [true, false, false, false, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase1 :
    (7 : ZMod 1118137) ^ ((1118137 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1118137 - 1 : ℕ) / 2 =
        [true, false, false, false, true, false, false, false, false, true, true, true, true, true, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase2 :
    (7 : ZMod 1118137) ^ ((1118137 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1118137 - 1 : ℕ) / 3 =
        [true, false, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2500000 in
lemma powerCase3 :
    (7 : ZMod 1118137) ^ ((1118137 - 1 : ℕ) / 46589) ≠ 1 := by
  rw [show (1118137 - 1 : ℕ) / 46589 =
        [true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1118137 := by
  apply lucas_primality 1118137 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1118137 - 1 = (2^3 * 3 * 46589 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 46589 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas1118137

set_option maxHeartbeats 2000000 in
lemma not_thirty {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 9511 ≤ p) (ord : p ≤ q) (hi : q ≤ 1940000)
    (he : 30 + 11472690 * (p * q) = 108999475200 * (p + q + 1)) : False := by
  have h1 : 3633315840 ≤ 382423 * p := by omega
  have h2 : 3633315840 ≤ 382423 * q := by omega
  have eqn : (382423 * p - 3633315840) * (382423 * q - 3633315840) =
      1118137 * 11807473911281 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have hd : 1118137 ∣ (382423 * p - 3633315840) * (382423 * q - 3633315840) :=
    ⟨11807473911281, eqn⟩
  have none : ∀ x : ℕ, x.Prime → 9511 ≤ x → x ≤ 1940000 → ¬ 1118137 ∣ 382423 * x - 3633315840 := by
    clear hd eqn he
    intro x hx a b h
    obtain ⟨k, hk⟩ := h
    have eq : x + 1118137 * (156910*x) = 1118137 * (458777*k + 1490767000) + 48680 := by omega
    have le : 156910*x ≤ 458777*k + 1490767000 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 1118137 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le le
    have xt : x = 1118137*t + 48680 := by linarith only [eq, ht]
    have hi' : t ≤ 1 := by omega
    subst x
    interval_cases t <;> norm_num at hx
  rcases Lucas1118137.check.dvd_mul.mp hd with bad | bad
  · exact none p hp lo (ord.trans hi) bad
  · exact none q hq (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 9511 ≤ p) (hi : p ≤ 1940000)
    (small : 31 ≤ E) (big : E ≤ 54461521597 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 54505473945) ∧ (∀ i ∈ b, i ∣ 54505473945) := by
  by_cases h : E ≤ 54461521597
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
  have uk : k ≤ 54461521597 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 54461521598 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 9511 ≤ p) (lt : p < q) (hi : q ≤ 1940000)
    (small : 31 ≤ E) (big : E ≤ 108920000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 54505473945) ∧ (∀ i ∈ b, i ∣ 54505473945) ∧ (∀ i ∈ c, i ∣ 54505473945) := by
  by_cases low : E ≤ 54461521597 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 54460000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 54460000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 54505473945) : p * i ∈ (54505473945 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 54505473945 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 9511 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (54505473945 * p * q).properDivisors, d) = 54505473945 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 54505473945) ∧ (∀ i ∈ b, i ∣ 54505473945) ∧ (∀ i ∈ c, i ∣ 54505473945)) :
    Nat.Pseudoperfect (54505473945 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (54505473945 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 54505473945 < 54505473945 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 54505473945 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (54505473945 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 9511 ≤ p) (lt : p < q)
    (bound : 54505473945 * p * q < 10 ^ 21) : ¬ Nat.Weird (54505473945 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (54505473945 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (54505473945 * p * q).divisors, d) = 108999475200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 54505473945 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 54505473945 * p * q < ∑ d ∈ (54505473945 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 11472690 * (p * q) = 108999475200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 9511 * p + 9511 * q ≤ p * q + 9511 * 9511 := by
    nlinarith [show 9511 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1940000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 54505473945 lo)
    rw [mul_assoc] at l bound
    omega
  have big : E ≤ 108920000000 * p := by omega
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty hp hq lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by omega
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 441 ≤ p)
    (hd : Nat.Deficient (54505473945 * p)) : 9511 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  have h : 9501 ≤ p := by omega
  by_contra bad
  have hi : p ≤ 9510 := by omega
  interval_cases p <;> norm_num at hp

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 9511 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 54505473945 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (54505473945 * p ^ a * q ^ b) := by
  have high : 9511 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 9511 ≤ x → i ≤ k → 9511 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 54505473945 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 54505473945 * 9511 ^ 2 * 9511 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 54505473945 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 54505473945 * 9511 ^ 1 * 9511 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt bound

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 54505473945)
    (ineq : 2 * (54505473945 * r) * (r + 1) ≤ 108999475200 * (1 + r + r^2)) :
    ¬ Nat.Deficient (54505473945 * r) := by
  intro hd
  have small := small_sum hd
  have full := sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 54505473945 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient439

set_option maxHeartbeats 6000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (439, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 441) ∧ ys.length = 2 →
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
  have hx7 : x7 = 439 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 54505473945 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
    rw [show 54505473945 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 439 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 439 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (54505473945 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 54505473945 * p by positivity)
  have strong := Deficient439.cutoff hp lo hd
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 54505473945 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
      rw [show 54505473945 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 47 * 439 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 439 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 54505473945 * 23 < 54505473945 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 54505473945 strong) (show 9511 ≤ q by omega)
      omega
    exact Deficient439.no_extra (r := 23) (m := 2369803215) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 54505473945 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
      rw [show 54505473945 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 47 * 439 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 47 he6)) (pow_dvd_pow 439 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 54505473945 * 31 < 54505473945 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 54505473945 strong) (show 9511 ≤ q by omega)
      omega
    exact Deficient439.no_extra (r := 31) (m := 1758241095) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one6 : e6 = 1 := by
    by_contra bad
    have hv : 54505473945 * 47 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
      rw [show 54505473945 * 47 = 3 * 5 * 13 * 19 * 23 * 31 * 47^2 * 439 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 (show 2 ≤ e6 by omega))) (pow_dvd_pow 439 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 54505473945 * 47 < 54505473945 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 54505473945 strong) (show 9511 ≤ q by omega)
      omega
    exact Deficient439.no_extra (r := 47) (m := 1159690935) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one7 : e7 = 1 := by
    by_contra bad
    have hv : 54505473945 * 439 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 439^e7 * p^a * q^b := by
      rw [show 54505473945 * 439 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 439^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 439 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    have low := Nat.mul_le_mul (Nat.mul_le_mul_left (54505473945 * 439) strong) (show 9511 ≤ q by omega)
    omega
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have one3 : e3 = 1 := (h3.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, one6, one7] at hlt hw
  exact Deficient439.tail hp hq strong (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  exact close_case
