import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Three disjoint blocks of divisors, extending my PR 270231.
-- In the upper range take the full prefix product in the middle block.
-- Lucas certificates exclude excesses 2 and 10.

namespace Deficient73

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 75 ≤ p) :
    p.Coprime 5382609375 := by
  rw [show 5382609375 = 3 * 5^6 * 11^2 * 13 * 73 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 73 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5^6) := by
    apply Nat.Coprime.pow_right
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (11^2) := by
    apply Nat.Coprime.pow_right
    exact h 11 (by decide) (by decide)
  have c3 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c4 : p.Coprime (73) := by
    exact h 73 (by decide) (by decide)
  exact ((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5382609375, d) = 10764549712 := by
  have h5 : (∑ d ∈ ((5 : ℕ)^6).divisors, d) = ∑ i ∈ Finset.range (6+1), (5 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h11 : (∑ d ∈ ((11 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (11 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5382609375 = 3 * 5^6 * 11^2 * 13 * 73 by decide,
    (show Nat.Coprime (3 * 5^6 * 11^2 * 13) (73) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5^6 * 11^2) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5^6) (11^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5^6) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    h5,
    h11,
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 73 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 11 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5382609375 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 15 35 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{11}, by decide, by decide⟩
  · exact ⟨{1, 11}, by decide, by decide⟩
  · exact ⟨{13}, by decide, by decide⟩
  · exact ⟨{3, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 11}, by decide, by decide⟩
  · exact ⟨{5, 11}, by decide, by decide⟩
  · exact ⟨{1, 5, 11}, by decide, by decide⟩
  · exact ⟨{5, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11}, by decide, by decide⟩
  · exact ⟨{3, 5, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 15}, by decide, by decide⟩
  · exact ⟨{11, 13}, by decide, by decide⟩
  · exact ⟨{1, 11, 13}, by decide, by decide⟩
  · exact ⟨{11, 15}, by decide, by decide⟩
  · exact ⟨{3, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 13}, by decide, by decide⟩
  · exact ⟨{5, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 5, 11, 13}, by decide, by decide⟩
  · exact ⟨{5, 11, 15}, by decide, by decide⟩
  · exact ⟨{3, 5, 11, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 11, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11, 15}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 5382609375) (gap : d + 10 ≤ k) : covers d (k + d) := by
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
lemma block : covers 1794203125 5381848612 := by
  have c0 := seed
  have c1 : covers 25 60 := grow c0 (d := 25) (by decide) (by decide) (by decide)
  have c2 : covers 39 99 := grow c1 (d := 39) (by decide) (by decide) (by decide)
  have c3 : covers 75 174 := grow c2 (d := 75) (by decide) (by decide) (by decide)
  have c4 : covers 143 317 := grow c3 (d := 143) (by decide) (by decide) (by decide)
  have c5 : covers 275 592 := grow c4 (d := 275) (by decide) (by decide) (by decide)
  have c6 : covers 429 1021 := grow c5 (d := 429) (by decide) (by decide) (by decide)
  have c7 : covers 975 1996 := grow c6 (d := 975) (by decide) (by decide) (by decide)
  have c8 : covers 1875 3871 := grow c7 (d := 1875) (by decide) (by decide) (by decide)
  have c9 : covers 3575 7446 := grow c8 (d := 3575) (by decide) (by decide) (by decide)
  have c10 : covers 6875 14321 := grow c9 (d := 6875) (by decide) (by decide) (by decide)
  have c11 : covers 9125 23446 := grow c10 (d := 9125) (by decide) (by decide) (by decide)
  have c12 : covers 9375 32821 := grow c11 (d := 9375) (by decide) (by decide) (by decide)
  have c13 : covers 10439 43260 := grow c12 (d := 10439) (by decide) (by decide) (by decide)
  have c14 : covers 10725 53985 := grow c13 (d := 10725) (by decide) (by decide) (by decide)
  have c15 : covers 12045 66030 := grow c14 (d := 12045) (by decide) (by decide) (by decide)
  have c16 : covers 14235 80265 := grow c15 (d := 14235) (by decide) (by decide) (by decide)
  have c17 : covers 15125 95390 := grow c16 (d := 15125) (by decide) (by decide) (by decide)
  have c18 : covers 15625 111015 := grow c17 (d := 15625) (by decide) (by decide) (by decide)
  have c19 : covers 17875 128890 := grow c18 (d := 17875) (by decide) (by decide) (by decide)
  have c20 : covers 20075 148965 := grow c19 (d := 20075) (by decide) (by decide) (by decide)
  have c21 : covers 20625 169590 := grow c20 (d := 20625) (by decide) (by decide) (by decide)
  have c22 : covers 23595 193185 := grow c21 (d := 23595) (by decide) (by decide) (by decide)
  have c23 : covers 23725 216910 := grow c22 (d := 23725) (by decide) (by decide) (by decide)
  have c24 : covers 24375 241285 := grow c23 (d := 24375) (by decide) (by decide) (by decide)
  have c25 : covers 26499 267784 := grow c24 (d := 26499) (by decide) (by decide) (by decide)
  have c26 : covers 27375 295159 := grow c25 (d := 27375) (by decide) (by decide) (by decide)
  have c27 : covers 31317 326476 := grow c26 (d := 31317) (by decide) (by decide) (by decide)
  have c28 : covers 34375 360851 := grow c27 (d := 34375) (by decide) (by decide) (by decide)
  have c29 : covers 39325 400176 := grow c28 (d := 39325) (by decide) (by decide) (by decide)
  have c30 : covers 40625 440801 := grow c29 (d := 40625) (by decide) (by decide) (by decide)
  have c31 : covers 44165 484966 := grow c30 (d := 44165) (by decide) (by decide) (by decide)
  have c32 : covers 45375 530341 := grow c31 (d := 45375) (by decide) (by decide) (by decide)
  have c33 : covers 45625 575966 := grow c32 (d := 45625) (by decide) (by decide) (by decide)
  have c34 : covers 46875 622841 := grow c33 (d := 46875) (by decide) (by decide) (by decide)
  have c35 : covers 52195 675036 := grow c34 (d := 52195) (by decide) (by decide) (by decide)
  have c36 : covers 53625 728661 := grow c35 (d := 53625) (by decide) (by decide) (by decide)
  have c37 : covers 60225 788886 := grow c36 (d := 60225) (by decide) (by decide) (by decide)
  have c38 : covers 71175 860061 := grow c37 (d := 71175) (by decide) (by decide) (by decide)
  have c39 : covers 75625 935686 := grow c38 (d := 75625) (by decide) (by decide) (by decide)
  have c40 : covers 89375 1025061 := grow c39 (d := 89375) (by decide) (by decide) (by decide)
  have c41 : covers 100375 1125436 := grow c40 (d := 100375) (by decide) (by decide) (by decide)
  have c42 : covers 103125 1228561 := grow c41 (d := 103125) (by decide) (by decide) (by decide)
  have c43 : covers 114829 1343390 := grow c42 (d := 114829) (by decide) (by decide) (by decide)
  have c44 : covers 117975 1461365 := grow c43 (d := 117975) (by decide) (by decide) (by decide)
  have c45 : covers 118625 1579990 := grow c44 (d := 118625) (by decide) (by decide) (by decide)
  have c46 : covers 121875 1701865 := grow c45 (d := 121875) (by decide) (by decide) (by decide)
  have c47 : covers 132495 1834360 := grow c46 (d := 132495) (by decide) (by decide) (by decide)
  have c48 : covers 136875 1971235 := grow c47 (d := 136875) (by decide) (by decide) (by decide)
  have c49 : covers 156585 2127820 := grow c48 (d := 156585) (by decide) (by decide) (by decide)
  have c50 : covers 171875 2299695 := grow c49 (d := 171875) (by decide) (by decide) (by decide)
  have c51 : covers 196625 2496320 := grow c50 (d := 196625) (by decide) (by decide) (by decide)
  have c52 : covers 203125 2699445 := grow c51 (d := 203125) (by decide) (by decide) (by decide)
  have c53 : covers 220825 2920270 := grow c52 (d := 220825) (by decide) (by decide) (by decide)
  have c54 : covers 226875 3147145 := grow c53 (d := 226875) (by decide) (by decide) (by decide)
  have c55 : covers 228125 3375270 := grow c54 (d := 228125) (by decide) (by decide) (by decide)
  have c56 : covers 260975 3636245 := grow c55 (d := 260975) (by decide) (by decide) (by decide)
  have c57 : covers 268125 3904370 := grow c56 (d := 268125) (by decide) (by decide) (by decide)
  have c58 : covers 301125 4205495 := grow c57 (d := 301125) (by decide) (by decide) (by decide)
  have c59 : covers 344487 4549982 := grow c58 (d := 344487) (by decide) (by decide) (by decide)
  have c60 : covers 355875 4905857 := grow c59 (d := 355875) (by decide) (by decide) (by decide)
  have c61 : covers 378125 5283982 := grow c60 (d := 378125) (by decide) (by decide) (by decide)
  have c62 : covers 446875 5730857 := grow c61 (d := 446875) (by decide) (by decide) (by decide)
  have c63 : covers 501875 6232732 := grow c62 (d := 501875) (by decide) (by decide) (by decide)
  have c64 : covers 515625 6748357 := grow c63 (d := 515625) (by decide) (by decide) (by decide)
  have c65 : covers 574145 7322502 := grow c64 (d := 574145) (by decide) (by decide) (by decide)
  have c66 : covers 589875 7912377 := grow c65 (d := 589875) (by decide) (by decide) (by decide)
  have c67 : covers 593125 8505502 := grow c66 (d := 593125) (by decide) (by decide) (by decide)
  have c68 : covers 609375 9114877 := grow c67 (d := 609375) (by decide) (by decide) (by decide)
  have c69 : covers 662475 9777352 := grow c68 (d := 662475) (by decide) (by decide) (by decide)
  have c70 : covers 684375 10461727 := grow c69 (d := 684375) (by decide) (by decide) (by decide)
  have c71 : covers 782925 11244652 := grow c70 (d := 782925) (by decide) (by decide) (by decide)
  have c72 : covers 983125 12227777 := grow c71 (d := 983125) (by decide) (by decide) (by decide)
  have c73 : covers 1104125 13331902 := grow c72 (d := 1104125) (by decide) (by decide) (by decide)
  have c74 : covers 1134375 14466277 := grow c73 (d := 1134375) (by decide) (by decide) (by decide)
  have c75 : covers 1140625 15606902 := grow c74 (d := 1140625) (by decide) (by decide) (by decide)
  have c76 : covers 1304875 16911777 := grow c75 (d := 1304875) (by decide) (by decide) (by decide)
  have c77 : covers 1340625 18252402 := grow c76 (d := 1340625) (by decide) (by decide) (by decide)
  have c78 : covers 1505625 19758027 := grow c77 (d := 1505625) (by decide) (by decide) (by decide)
  have c79 : covers 1722435 21480462 := grow c78 (d := 1722435) (by decide) (by decide) (by decide)
  have c80 : covers 1779375 23259837 := grow c79 (d := 1779375) (by decide) (by decide) (by decide)
  have c81 : covers 1890625 25150462 := grow c80 (d := 1890625) (by decide) (by decide) (by decide)
  have c82 : covers 2234375 27384837 := grow c81 (d := 2234375) (by decide) (by decide) (by decide)
  have c83 : covers 2509375 29894212 := grow c82 (d := 2509375) (by decide) (by decide) (by decide)
  have c84 : covers 2870725 32764937 := grow c83 (d := 2870725) (by decide) (by decide) (by decide)
  have c85 : covers 2949375 35714312 := grow c84 (d := 2949375) (by decide) (by decide) (by decide)
  have c86 : covers 2965625 38679937 := grow c85 (d := 2965625) (by decide) (by decide) (by decide)
  have c87 : covers 3312375 41992312 := grow c86 (d := 3312375) (by decide) (by decide) (by decide)
  have c88 : covers 3421875 45414187 := grow c87 (d := 3421875) (by decide) (by decide) (by decide)
  have c89 : covers 3914625 49328812 := grow c88 (d := 3914625) (by decide) (by decide) (by decide)
  have c90 : covers 4915625 54244437 := grow c89 (d := 4915625) (by decide) (by decide) (by decide)
  have c91 : covers 5520625 59765062 := grow c90 (d := 5520625) (by decide) (by decide) (by decide)
  have c92 : covers 5671875 65436937 := grow c91 (d := 5671875) (by decide) (by decide) (by decide)
  have c93 : covers 6524375 71961312 := grow c92 (d := 6524375) (by decide) (by decide) (by decide)
  have c94 : covers 6703125 78664437 := grow c93 (d := 6703125) (by decide) (by decide) (by decide)
  have c95 : covers 7528125 86192562 := grow c94 (d := 7528125) (by decide) (by decide) (by decide)
  have c96 : covers 8612175 94804737 := grow c95 (d := 8612175) (by decide) (by decide) (by decide)
  have c97 : covers 8896875 103701612 := grow c96 (d := 8896875) (by decide) (by decide) (by decide)
  have c98 : covers 12546875 116248487 := grow c97 (d := 12546875) (by decide) (by decide) (by decide)
  have c99 : covers 14353625 130602112 := grow c98 (d := 14353625) (by decide) (by decide) (by decide)
  have c100 : covers 14746875 145348987 := grow c99 (d := 14746875) (by decide) (by decide) (by decide)
  have c101 : covers 14828125 160177112 := grow c100 (d := 14828125) (by decide) (by decide) (by decide)
  have c102 : covers 16561875 176738987 := grow c101 (d := 16561875) (by decide) (by decide) (by decide)
  have c103 : covers 19573125 196312112 := grow c102 (d := 19573125) (by decide) (by decide) (by decide)
  have c104 : covers 24578125 220890237 := grow c103 (d := 24578125) (by decide) (by decide) (by decide)
  have c105 : covers 27603125 248493362 := grow c104 (d := 27603125) (by decide) (by decide) (by decide)
  have c106 : covers 32621875 281115237 := grow c105 (d := 32621875) (by decide) (by decide) (by decide)
  have c107 : covers 37640625 318755862 := grow c106 (d := 37640625) (by decide) (by decide) (by decide)
  have c108 : covers 43060875 361816737 := grow c107 (d := 43060875) (by decide) (by decide) (by decide)
  have c109 : covers 44484375 406301112 := grow c108 (d := 44484375) (by decide) (by decide) (by decide)
  have c110 : covers 71768125 478069237 := grow c109 (d := 71768125) (by decide) (by decide) (by decide)
  have c111 : covers 73734375 551803612 := grow c110 (d := 73734375) (by decide) (by decide) (by decide)
  have c112 : covers 82809375 634612987 := grow c111 (d := 82809375) (by decide) (by decide) (by decide)
  have c113 : covers 97865625 732478612 := grow c112 (d := 97865625) (by decide) (by decide) (by decide)
  have c114 : covers 138015625 870494237 := grow c113 (d := 138015625) (by decide) (by decide) (by decide)
  have c115 : covers 163109375 1033603612 := grow c114 (d := 163109375) (by decide) (by decide) (by decide)
  have c116 : covers 215304375 1248907987 := grow c115 (d := 215304375) (by decide) (by decide) (by decide)
  have c117 : covers 358840625 1607748612 := grow c116 (d := 358840625) (by decide) (by decide) (by decide)
  have c118 : covers 414046875 2021795487 := grow c117 (d := 414046875) (by decide) (by decide) (by decide)
  have c119 : covers 489328125 2511123612 := grow c118 (d := 489328125) (by decide) (by decide) (by decide)
  have c120 : covers 1076521875 3587645487 := grow c119 (d := 1076521875) (by decide) (by decide) (by decide)
  have c121 : covers 1794203125 5381848612 := grow c120 (d := 1794203125) (by decide) (by decide) (by decide)
  exact c121

namespace Lucas31200017983723

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 31200017983723) (b : Bool) : ZMod 31200017983723 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 31200017983723) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 31200017983723) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
lemma powerCase0 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 1) = 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 1 =
        [true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, true, true, true, true, true, true, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase1 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 2 =
        [true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, true, true, true, true, true, true, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase2 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 3 =
        [true, false, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false, true, false, false, true, true, false, true, true, true, false, false, false, false, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase3 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 7 =
        [true, false, false, false, false, false, false, true, true, false, true, true, true, false, false, false, false, true, false, true, false, false, true, false, false, false, true, true, true, true, false, false, false, false, true, false, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase4 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 479) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 479 =
        [true, true, true, true, false, false, true, false, true, false, true, false, false, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, false, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase5 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 15187) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 15187 =
        [true, true, true, true, false, true, false, false, true, true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase6 :
    (3 : ZMod 31200017983723) ^ ((31200017983723 - 1 : ℕ) / 34039) ≠ 1 := by
  rw [show (31200017983723 - 1 : ℕ) / 34039 =
        [true, true, false, true, true, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 31200017983723 := by
  apply lucas_primality 31200017983723 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 31200017983723 - 1 = (2 * 3^2 * 7 * 479 * 15187 * 34039 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 479 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 15187 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 34039 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas31200017983723

set_option maxHeartbeats 1800000 in
lemma exclude2 {p q : ℕ} (lo : 16091 ≤ p) (ord : p ≤ q) (hi : q ≤ 12000000)
    (he : 2 + 669038 * (p*q) = 10764549712 * (p+q+1)) : False := by
  have h1 : 5382274856 ≤ 334519*p := by omega
  have h2 : 5382274856 ≤ 334519*q := by omega
  have eqn : (334519*p - 5382274856) * (334519*q - 5382274856) =
      31200017983723 * 928547 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (334519*p - 5382274856 + 5382274856) *
        (334519*q - 5382274856 + 5382274856) = 334519*p*(334519*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 31200017983723 ∣ (334519*p - 5382274856) * (334519*q - 5382274856) :=
    ⟨928547, eqn⟩
  have none : ∀ x : ℕ, 16091 ≤ x → x ≤ 12000000 → ¬ 31200017983723 ∣ 334519*x - 5382274856 := by
    clear hd eqn he
    intro x a b
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rcases Lucas31200017983723.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

namespace Lucas70324873101991

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 70324873101991) (b : Bool) : ZMod 70324873101991 :=
  if b then a * a * 29 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (29 : ZMod 70324873101991) ^ (l.foldl digit n) =
      l.foldl squareBit ((29 : ZMod 70324873101991) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
lemma powerCase0 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 1) = 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase1 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, false, false, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, true, false, true, false, true, false, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase2 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 3 =
        [true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase3 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 5 =
        [true, true, false, false, true, true, false, false, true, false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, false, true, true, true, false, false, true, true, false, true, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase4 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 13 =
        [true, false, false, true, true, true, false, true, false, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, true, true, false, false, false, true, true, true, false, true, true, false, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase5 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 191) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 191 =
        [true, false, true, false, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase6 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 8839) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 8839 =
        [true, true, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
lemma powerCase7 :
    (29 : ZMod 70324873101991) ^ ((70324873101991 - 1 : ℕ) / 35603) ≠ 1 := by
  rw [show (70324873101991 - 1 : ℕ) / 35603 =
        [true, true, true, false, true, false, true, true, false, true, true, true, false, true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 70324873101991 := by
  apply lucas_primality 70324873101991 29
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 70324873101991 - 1 = (2 * 3^2 * 5 * 13 * 191 * 8839 * 35603 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((((h | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 191 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 8839 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 35603 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase7

end Lucas70324873101991

set_option maxHeartbeats 1800000 in
lemma exclude10 {p q : ℕ} (lo : 16091 ≤ p) (ord : p ≤ q) (hi : q ≤ 12000000)
    (he : 10 + 669038 * (p*q) = 10764549712 * (p+q+1)) : False := by
  have h1 : 5382274856 ≤ 334519*p := by omega
  have h2 : 5382274856 ≤ 334519*q := by omega
  have eqn : (334519*p - 5382274856) * (334519*q - 5382274856) =
      70324873101991 * 411955 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (334519*p - 5382274856 + 5382274856) *
        (334519*q - 5382274856 + 5382274856) = 334519*p*(334519*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 70324873101991 ∣ (334519*p - 5382274856) * (334519*q - 5382274856) :=
    ⟨411955, eqn⟩
  have none : ∀ x : ℕ, 16091 ≤ x → x ≤ 12000000 → ¬ 70324873101991 ∣ 334519*x - 5382274856 := by
    clear hd eqn he
    intro x a b
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rcases Lucas70324873101991.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 16091 ≤ p) (hi : p ≤ 12000000)
    (small : 11 ≤ E) (big : E ≤ 5381848612 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5382609375) ∧ (∀ i ∈ b, i ∣ 5382609375) := by
  by_cases h : E ≤ 5381848612
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 11) / p
  let r := (E - 11) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 11 := Nat.mod_add_div _ _
  have lk : 11 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 10 by omega)
    omega
  have uk : k ≤ 5381848612 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5381848613 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 11) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 16091 ≤ p) (lt : p < q) (hi : q ≤ 12000000)
    (small : 11 ≤ E) (big : E ≤ 5382609375 * p + 5381848612 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5382609375) ∧ (∀ i ∈ b, i ∣ 5382609375) ∧ (∀ i ∈ c, i ∣ 5382609375) := by
  by_cases low : E ≤ 5381848612 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5382609375 * p + 11 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 11 ≤ E - 5382609375 * p by omega) (by omega)
    refine ⟨a, {5382609375}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 1000000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 11 ≤ E - 1000000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 5382609375) : p * i ∈ (5382609375 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5382609375 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 16091 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5382609375 * p * q).properDivisors, d) = 5382609375 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5382609375) ∧ (∀ i ∈ b, i ∣ 5382609375) ∧ (∀ i ∈ c, i ∣ 5382609375)) :
    Nat.Pseudoperfect (5382609375 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5382609375 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5382609375 < 5382609375 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5382609375 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5382609375 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

lemma least_excess {e u v : ℕ} (pos : 0 < e) (e2 : e ≠ 2) (e6 : e ≠ 6) (e10 : e ≠ 10)
    (eq : e + 2 + 4*u = 4*v) : 11 ≤ e := by
  omega

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 16091 ≤ p) (lt : p < q)
    (bound : 5382609375 * p * q < 10 ^ 21) : ¬ Nat.Weird (5382609375 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5382609375 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5382609375 * p * q).divisors, d) = 10764549712 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5382609375 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5382609375 * p * q < ∑ d ∈ (5382609375 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 669038 * (p * q) = 10764549712 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 16091 * p + 16091 * q ≤ p * q + 16091 * 16091 := by
    nlinarith [show 16091 ≤ q from lo.trans lt.le]
  have hi : q ≤ 12000000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5382609375 lo)
    linarith only [l, bound]
  have big : E ≤ 5382609375 * p + 5381848612 * q := by
    linarith only [lo, lt, hprod, he]
  have bad2 : E ≠ 2 := by
    intro eq
    exact exclude2 lo lt.le hi (by rw [eq] at he; exact he)
  have bad10 : E ≠ 10 := by
    intro eq
    exact exclude10 lo lt.le hi (by rw [eq] at he; exact he)
  apply hw.2
  apply remove_pieces hp hq lo lt hE
  by_cases six : E = 6
  · subst E
    exact ⟨{1, 5}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  have odd := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  obtain ⟨k, hk⟩ := odd
  rw [hk] at he
  have small : 11 ≤ E := by
    have eq : E + 2 + 4*(334519*k+167259) = 4*(2691137428*(p+q+1)) := by
      linarith only [he]
    exact least_excess hpos bad2 six bad10 eq
  exact three_blocks lo lt hi small big

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 75 ≤ p)
    (hd : Nat.Deficient (5382609375 * p)) : 16091 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  have h : 16090 ≤ p := by omega
  by_contra bad
  have hi : p ≤ 16090 := by omega
  have eq : p = 16090 := by omega
  subst p
  norm_num at hp

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 16091 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 5382609375 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (5382609375 * p ^ a * q ^ b) := by
  have high : 16091 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 16091 ≤ x → i ≤ k → 16091 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 5382609375 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 5382609375 * 16091 ^ 2 * 16091 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 5382609375 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 5382609375 * 16091 ^ 1 * 16091 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt bound

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 5382609375)
    (ineq : 2 * (5382609375 * r) * (r + 1) ≤ 10764549712 * (1 + r + r^2)) :
    ¬ Nat.Deficient (5382609375 * r) := by
  intro hd
  have small := small_sum hd
  have full := sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 5382609375 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient73

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,1,true),(5,6,true),(11,2,true),(13,1,true),(73,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 75) ∧ ys.length = 2 →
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
  have he1 : 6 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 11 := h2.2.1.symm
  have he2 : 2 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 13 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 73 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_nil_left_iff.mp s5 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 11^e2 * 13^e3 * 73^e4 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 5382609375 * p * q ∣ 3^e0 * 5^e1 * 11^e2 * 13^e3 * 73^e4 * p^a * q^b := by
    rw [show 5382609375 = 3 * 5^6 * 11^2 * 13 * 73 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 13 he3)) (pow_dvd_pow 73 he4)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (5382609375 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 5382609375 * p by positivity)
  have strong := Deficient73.cutoff hp lo hd
  have one : e4 = 1 := by
    by_contra bad
    have hv : 5382609375 * 73 ∣ 3^e0 * 5^e1 * 11^e2 * 13^e3 * 73^e4 * p^a * q^b := by
      rw [show 5382609375 * 73 = 3 * 5^6 * 11^2 * 13 * 73^2 by decide]
      exact dvd_trans (dvd_trans
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 11 he2))
          (pow_dvd_pow 13 he3)) (pow_dvd_pow 73 (show 2 ≤ e4 by omega)))
        (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 5382609375 * 73 < 5382609375 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 5382609375 strong) (show 16091 ≤ q by omega)
      omega
    exact Deficient73.no_extra (r := 73) (m := 73734375) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 6 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 2 := (h2.2.2.2 rfl).symm
  have one3 : e3 = 1 := (h3.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one] at hlt hw
  exact Deficient73.tail hp hq strong (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact close_case
