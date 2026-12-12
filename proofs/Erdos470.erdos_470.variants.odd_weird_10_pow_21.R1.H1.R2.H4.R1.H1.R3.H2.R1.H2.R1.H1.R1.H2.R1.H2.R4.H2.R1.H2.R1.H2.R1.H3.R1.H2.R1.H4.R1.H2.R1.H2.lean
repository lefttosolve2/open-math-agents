import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my interval argument in PR 272036. Deficiency at 31
-- and 59 cuts down the exponent patterns. A shifted factor gives
-- a lower bound on the larger prime for the exceptional excess.

namespace Deficient191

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

namespace V5921

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 176261792402085 := by
  rw [show 176261792402085 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 191^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191^2) := by
    apply Nat.Coprime.pow_right
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 176261792402085, d) = 352393145395200 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h191 : (∑ d ∈ ((191 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (191 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 176261792402085 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 191^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59) (191^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    h191]
  norm_num [Finset.sum_range_succ]

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (176261792402085 * p)) : 2702 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V5921

namespace V1829

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 54447359956665 := by
  rw [show 54447359956665 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59^2 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 54447359956665, d) = 108882207866880 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 54447359956665 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59^2 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59^2) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    h59,
    sigma_prime (show Nat.Prime 191 by norm_num)]
  norm_num [Finset.sum_range_succ]

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (54447359956665 * p)) : 8703 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1829

namespace V1

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 29768922885 := by
  rw [show 29768922885 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 29768922885, d) = 59454259200 := by
  rw [show 29768922885 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 191 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 29768922885 ∧ x ≤ m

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
    (div : d ∣ 29768922885) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 29768922885 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 9922974295 29627748527 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 218595, 439491, 880555, 1746695, 3255213,
    3369431, 3887805, 3996365, 4387461, 4541407, 4924553, 5027685, 5240085, 5311137,
    5425355, 6637441, 6776445, 7312435, 7762431, 8034797, 8203065, 8350329, 8851895,
    10108293, 10390549, 11989095, 12937385, 13624221, 13917215, 14773659, 16276065, 16847155,
    19912323, 21937305, 22707035, 24104391, 24622765, 26555685, 31171647, 33187205, 33637201,
    38812155, 40173985, 41751645, 50541465, 51952745, 64019189, 68121105, 73868295, 86286733,
    99561615, 100911603, 104452361, 120521955, 152661143, 155858235, 168186005, 192057567, 258860199,
    313357083, 320095945, 431433665, 457983429, 504558015, 522261805, 763305715, 960287835, 1294300995,
    1566785415, 1984594859, 2289917145, 5953784577, 9922974295] seed (by decide)

namespace Lucas235889

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 235889) (b : Bool) : ZMod 235889 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 235889) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 235889) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 235889) ^ ((235889 - 1 : ℕ) / 1) = 1 := by
  rw [show (235889 - 1 : ℕ) / 1 =
        [true, true, true, false, false, true, true, false, false, true, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 235889) ^ ((235889 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (235889 - 1 : ℕ) / 2 =
        [true, true, true, false, false, true, true, false, false, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 235889) ^ ((235889 - 1 : ℕ) / 23) ≠ 1 := by
  rw [show (235889 - 1 : ℕ) / 23 =
        [true, false, true, false, false, false, false, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 235889) ^ ((235889 - 1 : ℕ) / 641) ≠ 1 := by
  rw [show (235889 - 1 : ℕ) / 641 =
        [true, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 235889 := by
  apply lucas_primality 235889 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 235889 - 1 = (2^4 * 23 * 641 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 23 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 641 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas235889

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 712 ≤ p) (ord : p ≤ q) (_hi : q ≤ 47179885)
    (he : 30 + 83586570 * (p * q) = 59454259200 * (p + q + 1)) : False := by
  have h1 : 1981808640 ≤ 2786219 * p := by linarith only [lo]
  have h2 : 1981808640 ≤ 2786219 * q := by linarith only [lo, ord]
  have eqn : (2786219 * p - 1981808640) * (2786219 * q - 1981808640) =
      235889 * 16673466072869 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2786219*p - 1981808640 + 1981808640) * (2786219*q - 1981808640 + 1981808640) =
        2786219*p*(2786219*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 235889 ∣ (2786219 * p - 1981808640) * (2786219 * q - 1981808640) :=
    ⟨16673466072869, eqn⟩
  have none : ∀ x : ℕ, 712 ≤ x → x < 122530 → ¬ 235889 ∣ 2786219 * x - 1981808640 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 1981808640 ≤ 2786219 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 235889 * (1136828*x) = 235889 * (96247*k + 808613950) + 122530 := by
      linarith only [heq]
    have le : 1136828*x ≤ 96247*k + 808613950 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 235889 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 235889 le
    linarith only [hle, eq, b]
  have qlo : 122530 ≤ q := by
    by_contra! bad
    rcases Lucas235889.check.dvd_mul.mp hd with h | h
    · exact none p lo (lt_of_le_of_lt ord bad) h
    · exact none q (lo.trans ord) bad h
  have top : p ≤ 715 := by
    by_contra! bad
    have h3 : 13124164 ≤ 2786219 * p - 1981808640 := by
      exact Nat.le_sub_of_add_le (by linarith only [show 716 ≤ p by omega])
    have h4 : 339413605430 ≤ 2786219 * q - 1981808640 := by
      exact Nat.le_sub_of_add_le (by linarith only [qlo])
    have hx := Nat.mul_le_mul h3 h4
    rw [eqn] at hx
    exact (by decide : ¬ 13124164 * 339413605430 ≤ 235889 * 16673466072869) hx
  have finalCheck (z : ℕ) (l : 712 ≤ z) (u : z ≤ 715) :
      ¬ 2786219 * z - 1981808640 ∣ 235889 * 16673466072869 := by
    interval_cases z <;> decide
  exact finalCheck p lo top ⟨2786219 * q - 1981808640, eqn.symm⟩

lemma pieces {p E : ℕ} (lo : 712 ≤ p) (hi : p ≤ 47179885)
    (small : 31 ≤ E) (big : E ≤ 29627748527 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 29768922885) ∧ (∀ i ∈ b, i ∣ 29768922885) := by
  by_cases h : E ≤ 29627748527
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
  have uk : k ≤ 29627748527 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 29627748528 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 712 ≤ p) (lt : p < q) (hi : q ≤ 47179885)
    (small : 31 ≤ E) (big : E ≤ 29768922885 * p + 29627748527 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 29768922885) ∧ (∀ i ∈ b, i ∣ 29768922885) ∧ (∀ i ∈ c, i ∣ 29768922885) := by
  by_cases low : E ≤ 29627748527 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 29768922885 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 29768922885 * p by omega) (by omega)
    refine ⟨a, {29768922885}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 14884461442 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 14884461442 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 29768922885) : p * i ∈ (29768922885 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 29768922885 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 712 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (29768922885 * p * q).properDivisors, d) = 29768922885 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 29768922885) ∧ (∀ i ∈ b, i ∣ 29768922885) ∧ (∀ i ∈ c, i ∣ 29768922885)) :
    Nat.Pseudoperfect (29768922885 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (29768922885 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 29768922885 < 29768922885 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 29768922885 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (29768922885 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 712 ≤ p) (lt : p < q)
    (bound : 29768922885 * p * q < 10 ^ 21) : ¬ Nat.Weird (29768922885 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (29768922885 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (29768922885 * p * q).divisors, d) = 59454259200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 29768922885 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 29768922885 * p * q < ∑ d ∈ (29768922885 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 83586570 * (p * q) = 59454259200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 712 * p + 712 * q ≤ p * q + 712 * 712 := by
    nlinarith only [lo, show 712 ≤ q from lo.trans lt.le]
  have hi : q ≤ 47179885 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 29768922885 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 29768922885 * p + 29627748527 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2786219*(p*q)) (v := 1981808640*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (29768922885 * p)) : 712 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V59

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 1756366450215 := by
  rw [show 1756366450215 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1756366450215, d) = 3508792197120 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1756366450215 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^2) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^2) by decide).sum_divisors_mul,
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
    h59,
    sigma_prime (show Nat.Prime 191 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1756366450215 ∧ x ≤ m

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
    (div : d ∣ 1756366450215) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 1756366450215 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 585455483405 1750061368100 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 226265, 451763, 880555, 1770379, 3369431,
    6776445, 13624221, 26654017, 51952745, 104452361, 120521955, 129649845, 133270085, 141471321,
    152661143, 155858235, 161326945, 164223137, 168186005, 189488235, 192057567, 198796429, 229380495,
    235785535, 258860199, 267943013, 290548627, 296633415, 309165015, 313357083, 320095945, 391609019,
    399810255, 431433665, 457983429, 474053023, 483980835, 492669411, 504558015, 522261805, 596389287,
    613042391, 707356605, 763305715, 803829039, 821115685, 871645881, 960287835, 993982145, 1174827057,
    1294300995, 1339715065, 1422159069, 1452743135, 1566785415, 1839127173, 1958045095, 1984594859, 2289917145,
    2370265115, 2463347055, 2981946435, 3065211955, 3777132151, 4019145195, 4358229405, 5090917247, 5874135285,
    5953784577, 6162689299, 7110795345, 9007007437, 9195635865, 9922974295, 11331396453, 15272751741, 18488067897,
    18885660755, 25454586235, 27021022311, 29768922885, 30813446495, 45035037185, 56656982265, 76363758705, 92440339485,
    117091096681, 135105111555, 351273290043, 585455483405] seed (by decide)

namespace Lucas1275121

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1275121) (b : Bool) : ZMod 1275121 :=
  if b then a * a * 19 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (19 : ZMod 1275121) ^ (l.foldl digit n) =
      l.foldl squareBit ((19 : ZMod 1275121) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 1) = 1 := by
  rw [show (1275121 - 1 : ℕ) / 1 =
        [true, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 2 =
        [true, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 3 =
        [true, true, false, false, true, true, true, true, true, false, false, false, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 5 =
        [true, true, true, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 7 =
        [true, false, true, true, false, false, false, true, true, true, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 11 =
        [true, true, true, false, false, false, true, false, false, true, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (19 : ZMod 1275121) ^ ((1275121 - 1 : ℕ) / 23) ≠ 1 := by
  rw [show (1275121 - 1 : ℕ) / 23 =
        [true, true, false, true, true, false, false, false, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1275121 := by
  apply lucas_primality 1275121 19
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1275121 - 1 = (2^4 * 3^2 * 5 * 7 * 11 * 23 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 23 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas1275121

namespace Lucas58655567

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 58655567) (b : Bool) : ZMod 58655567 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 58655567) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 58655567) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 58655567) ^ ((58655567 - 1 : ℕ) / 1) = 1 := by
  rw [show (58655567 - 1 : ℕ) / 1 =
        [true, true, false, true, true, true, true, true, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 58655567) ^ ((58655567 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (58655567 - 1 : ℕ) / 2 =
        [true, true, false, true, true, true, true, true, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 58655567) ^ ((58655567 - 1 : ℕ) / 23) ≠ 1 := by
  rw [show (58655567 - 1 : ℕ) / 23 =
        [true, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 58655567) ^ ((58655567 - 1 : ℕ) / 1275121) ≠ 1 := by
  rw [show (58655567 - 1 : ℕ) / 1275121 =
        [true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 58655567 := by
  apply lucas_primality 58655567 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 58655567 - 1 = (2 * 23 * 1275121 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 23 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 1275121 := (Nat.prime_dvd_prime_iff_eq hr Lucas1275121.check).mp h
    subst r
    exact powerCase3

end Lucas58655567

namespace Lucas5279001031

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 5279001031) (b : Bool) : ZMod 5279001031 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 5279001031) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 5279001031) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 5279001031) ^ ((5279001031 - 1 : ℕ) / 1) = 1 := by
  rw [show (5279001031 - 1 : ℕ) / 1 =
        [true, false, false, true, true, true, false, true, false, true, false, true, false, false, true, true, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 5279001031) ^ ((5279001031 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (5279001031 - 1 : ℕ) / 2 =
        [true, false, false, true, true, true, false, true, false, true, false, true, false, false, true, true, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 5279001031) ^ ((5279001031 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (5279001031 - 1 : ℕ) / 3 =
        [true, true, false, true, false, false, false, true, true, true, false, false, false, true, false, false, true, true, false, false, false, true, true, false, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 5279001031) ^ ((5279001031 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (5279001031 - 1 : ℕ) / 5 =
        [true, true, true, true, true, false, true, true, true, false, true, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 5279001031) ^ ((5279001031 - 1 : ℕ) / 58655567) ≠ 1 := by
  rw [show (5279001031 - 1 : ℕ) / 58655567 =
        [true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 5279001031 := by
  apply lucas_primality 5279001031 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 5279001031 - 1 = (2 * 3^2 * 5 * 58655567 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 58655567 := (Nat.prime_dvd_prime_iff_eq hr Lucas58655567.check).mp h
    subst r
    exact powerCase4

end Lucas5279001031

namespace Lucas1046762556434929

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1046762556434929) (b : Bool) : ZMod 1046762556434929 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 1046762556434929) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 1046762556434929) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (7 : ZMod 1046762556434929) ^ ((1046762556434929 - 1 : ℕ) / 1) = 1 := by
  rw [show (1046762556434929 - 1 : ℕ) / 1 =
        [true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (7 : ZMod 1046762556434929) ^ ((1046762556434929 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1046762556434929 - 1 : ℕ) / 2 =
        [true, true, true, false, true, true, true, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (7 : ZMod 1046762556434929) ^ ((1046762556434929 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1046762556434929 - 1 : ℕ) / 3 =
        [true, false, false, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false, false, true, false, false, true, true, false, false, false, true, true, false, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (7 : ZMod 1046762556434929) ^ ((1046762556434929 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (1046762556434929 - 1 : ℕ) / 17 =
        [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (7 : ZMod 1046762556434929) ^ ((1046762556434929 - 1 : ℕ) / 5279001031) ≠ 1 := by
  rw [show (1046762556434929 - 1 : ℕ) / 5279001031 =
        [true, true, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1046762556434929 := by
  apply lucas_primality 1046762556434929 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1046762556434929 - 1 = (2^4 * 3^6 * 17 * 5279001031 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 5279001031 := (Nat.prime_dvd_prime_iff_eq hr Lucas5279001031.check).mp h
    subst r
    exact powerCase4

end Lucas1046762556434929

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 891 ≤ p) (ord : p ≤ q) (hi : q ≤ 639009)
    (he : 30 + 3940703310 * (p * q) = 3508792197120 * (p + q + 1)) : False := by
  have h1 : 116959739904 ≤ 131356777 * p := by linarith only [lo]
  have h2 : 116959739904 ≤ 131356777 * q := by linarith only [lo, ord]
  have eqn : (131356777 * p - 116959739904) * (131356777 * q - 116959739904) =
      1046762556434929 * 13083143 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (131356777*p - 116959739904 + 116959739904) * (131356777*q - 116959739904 + 116959739904) =
        131356777*p*(131356777*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 1046762556434929 ∣ (131356777 * p - 116959739904) * (131356777 * q - 116959739904) :=
    ⟨13083143, eqn⟩
  have none : ∀ x : ℕ, 891 ≤ x → x ≤ 639009 → ¬ 1046762556434929 ∣ 131356777 * x - 116959739904 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 131356777 * x - 116959739904 < 1046762556434929 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas1046762556434929.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 891 ≤ p) (hi : p ≤ 639009)
    (small : 31 ≤ E) (big : E ≤ 1750061368100 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1756366450215) ∧ (∀ i ∈ b, i ∣ 1756366450215) := by
  by_cases h : E ≤ 1750061368100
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
  have uk : k ≤ 1750061368100 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1750061368101 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 891 ≤ p) (lt : p < q) (hi : q ≤ 639009)
    (small : 31 ≤ E) (big : E ≤ 1756366450215 * p + 1750061368100 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1756366450215) ∧ (∀ i ∈ b, i ∣ 1756366450215) ∧ (∀ i ∈ c, i ∣ 1756366450215) := by
  by_cases low : E ≤ 1750061368100 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1756366450215 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1756366450215 * p by omega) (by omega)
    refine ⟨a, {1756366450215}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 878183225107 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 878183225107 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1756366450215) : p * i ∈ (1756366450215 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1756366450215 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 891 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1756366450215 * p * q).properDivisors, d) = 1756366450215 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1756366450215) ∧ (∀ i ∈ b, i ∣ 1756366450215) ∧ (∀ i ∈ c, i ∣ 1756366450215)) :
    Nat.Pseudoperfect (1756366450215 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1756366450215 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1756366450215 < 1756366450215 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1756366450215 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1756366450215 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 891 ≤ p) (lt : p < q)
    (bound : 1756366450215 * p * q < 10 ^ 21) : ¬ Nat.Weird (1756366450215 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1756366450215 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1756366450215 * p * q).divisors, d) = 3508792197120 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1756366450215 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1756366450215 * p * q < ∑ d ∈ (1756366450215 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 3940703310 * (p * q) = 3508792197120 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 891 * p + 891 * q ≤ p * q + 891 * 891 := by
    nlinarith only [lo, show 891 ≤ q from lo.trans lt.le]
  have hi : q ≤ 639009 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1756366450215 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1756366450215 * p + 1750061368100 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 131356777*(p*q)) (v := 116959739904*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (1756366450215 * p)) : 891 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V59

namespace V3481

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 103625620562685 := by
  rw [show 103625620562685 = 3 * 5 * 13 * 19 * 23 * 31 * 59^3 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59^3) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 103625620562685, d) = 207019730534400 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 103625620562685 = 3 * 5 * 13 * 19 * 23 * 31 * 59^3 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^3) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^3) by decide).sum_divisors_mul,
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
    h59,
    sigma_prime (show Nat.Prime 191 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 103625620562685 ∧ x ≤ m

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
    (div : d ∣ 103625620562685) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 103625620562685 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 34541873520895 103213644247461 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 226265, 451763, 880555, 1770379, 3369431,
    6776445, 13624221, 26654017, 51952745, 104452361, 198796429, 399810255, 803829039, 1572587003,
    3065211955, 6162689299, 9195635865, 9518289755, 9689165083, 9922974295, 11179805865, 11331396453, 11728989311,
    13533449205, 13911346565, 15272751741, 15808637767, 17142368993, 17501371485, 18240735885, 18488067897, 18885660755,
    23104932121, 23588805045, 25454586235, 27021022311, 27969128357, 28554869265, 29067495249, 29768922885, 30813446495,
    35186967933, 36169501069, 41734039695, 45035037185, 47425913301, 48445825415, 51427106979, 56656982265, 58644946555,
    69314796363, 76363758705, 79043188835, 83907385071, 85711844965, 92440339485, 108508503207, 115524660605, 117091096681,
    135105111555, 139845641785, 145337476245, 175934839665, 180847505345, 222850796909, 237129566505, 257135534895, 300364117573,
    346573981815, 351273290043, 363598668641, 419536925355, 531413438783, 542542516035, 585455483405, 668552390727, 901092352719,
    1090796005923, 1114253984545, 1501820587865, 1594240316349, 1756366450215, 1817993343205, 2657067193915, 3342761953635, 4505461763595,
    5453980029615, 6908374704179, 7971201581745, 20725124112537, 34541873520895] seed (by decide)

namespace Lucas424869293

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 424869293) (b : Bool) : ZMod 424869293 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 424869293) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 424869293) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 424869293) ^ ((424869293 - 1 : ℕ) / 1) = 1 := by
  rw [show (424869293 - 1 : ℕ) / 1 =
        [true, true, false, false, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, false, true, true, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 424869293) ^ ((424869293 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (424869293 - 1 : ℕ) / 2 =
        [true, true, false, false, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, false, true, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 424869293) ^ ((424869293 - 1 : ℕ) / 2843) ≠ 1 := by
  rw [show (424869293 - 1 : ℕ) / 2843 =
        [true, false, false, true, false, false, false, true, true, true, true, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 424869293) ^ ((424869293 - 1 : ℕ) / 37361) ≠ 1 := by
  rw [show (424869293 - 1 : ℕ) / 37361 =
        [true, false, true, true, false, false, false, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 424869293 := by
  apply lucas_primality 424869293 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 424869293 - 1 = (2^2 * 2843 * 37361 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 2843 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 37361 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas424869293

namespace Lucas47672328989660055402422221

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 47672328989660055402422221) (b : Bool) : ZMod 47672328989660055402422221 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 47672328989660055402422221) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 47672328989660055402422221) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 1) = 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 1 =
        [true, false, false, true, true, true, false, true, true, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 2 =
        [true, false, false, true, true, true, false, true, true, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, true, true, false, true, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false, true, true, true, false, true, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 3 =
        [true, true, false, true, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 5 =
        [true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, false, false, false, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, true, true, false, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, true, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 13 =
        [true, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false, false, false, false, false, true, true, true, true, false, true, false, true, false, true, true, true, true, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 211) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 211 =
        [true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, false, false, false, true, true, false, true, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 271) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 271 =
        [true, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, true, true, false, true, true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, false, false, true, false, true, true, false, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 10723) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 10723 =
        [true, true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true, true, true, true, true, false, false, false, true, true, true, true, false, false, true, true, false, true, false, true, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase8 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 18047) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 18047 =
        [true, false, false, false, true, true, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, false, false, true, false, true, true, false, true, true, true, false, false, false, true, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, false, true, true, true, false, true, true, false, false, true, false, false, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase9 :
    (2 : ZMod 47672328989660055402422221) ^ ((47672328989660055402422221 - 1 : ℕ) / 424869293) ≠ 1 := by
  rw [show (47672328989660055402422221 - 1 : ℕ) / 424869293 =
        [true, true, false, false, false, true, true, true, false, true, false, true, false, false, false, false, true, true, false, false, true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 47672328989660055402422221 := by
  apply lucas_primality 47672328989660055402422221 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 47672328989660055402422221 - 1 = (2^2 * 3 * 5 * 13^2 * 211 * 271 * 10723 * 18047 * 424869293 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase4
  · have eq : r = 211 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 271 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 10723 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase7
  · have eq : r = 18047 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase8
  · have eq : r = 424869293 := (Nat.prime_dvd_prime_iff_eq hr Lucas424869293.check).mp h
    subst r
    exact powerCase9

end Lucas47672328989660055402422221

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 895 ≤ p) (ord : p ≤ q) (hi : q ≤ 10782)
    (he : 30 + 231510590970 * (p * q) = 207019730534400 * (p + q + 1)) : False := by
  have h1 : 6900657684480 ≤ 7717019699 * p := by linarith only [lo]
  have h2 : 6900657684480 ≤ 7717019699 * q := by linarith only [lo, ord]
  have eqn : (7717019699 * p - 6900657684480) * (7717019699 * q - 6900657684480) =
      47672328989660055402422221 * 1 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (7717019699*p - 6900657684480 + 6900657684480) * (7717019699*q - 6900657684480 + 6900657684480) =
        7717019699*p*(7717019699*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 47672328989660055402422221 ∣ (7717019699 * p - 6900657684480) * (7717019699 * q - 6900657684480) :=
    ⟨1, eqn⟩
  have none : ∀ x : ℕ, 895 ≤ x → x ≤ 10782 → ¬ 47672328989660055402422221 ∣ 7717019699 * x - 6900657684480 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 7717019699 * x - 6900657684480 < 47672328989660055402422221 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas47672328989660055402422221.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 895 ≤ p) (hi : p ≤ 10782)
    (small : 31 ≤ E) (big : E ≤ 103213644247461 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 103625620562685) ∧ (∀ i ∈ b, i ∣ 103625620562685) := by
  by_cases h : E ≤ 103213644247461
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
  have uk : k ≤ 103213644247461 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 103213644247462 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 895 ≤ p) (lt : p < q) (hi : q ≤ 10782)
    (small : 31 ≤ E) (big : E ≤ 103625620562685 * p + 103213644247461 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 103625620562685) ∧ (∀ i ∈ b, i ∣ 103625620562685) ∧ (∀ i ∈ c, i ∣ 103625620562685) := by
  by_cases low : E ≤ 103213644247461 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 103625620562685 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 103625620562685 * p by omega) (by omega)
    refine ⟨a, {103625620562685}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 51812810281342 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 51812810281342 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 103625620562685) : p * i ∈ (103625620562685 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 103625620562685 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 895 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (103625620562685 * p * q).properDivisors, d) = 103625620562685 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 103625620562685) ∧ (∀ i ∈ b, i ∣ 103625620562685) ∧ (∀ i ∈ c, i ∣ 103625620562685)) :
    Nat.Pseudoperfect (103625620562685 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (103625620562685 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 103625620562685 < 103625620562685 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 103625620562685 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (103625620562685 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 895 ≤ p) (lt : p < q)
    (bound : 103625620562685 * p * q < 10 ^ 21) : ¬ Nat.Weird (103625620562685 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (103625620562685 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (103625620562685 * p * q).divisors, d) = 207019730534400 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 103625620562685 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 103625620562685 * p * q < ∑ d ∈ (103625620562685 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 231510590970 * (p * q) = 207019730534400 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 895 * p + 895 * q ≤ p * q + 895 * 895 := by
    nlinarith only [lo, show 895 ≤ q from lo.trans lt.le]
  have hi : q ≤ 10782 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 103625620562685 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 103625620562685 * p + 103213644247461 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 7717019699*(p*q)) (v := 6900657684480*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (103625620562685 * p)) : 895 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V3481

namespace V191

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 5685864271035 := by
  rw [show 5685864271035 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191^2) := by
    apply Nat.Coprime.pow_right
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5685864271035, d) = 11356073164800 := by
  have h191 : (∑ d ∈ ((191 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (191 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5685864271035 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (191^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 59 by norm_num),
    h191]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5685864271035 ∧ x ≤ m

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
    (div : d ∣ 5685864271035) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5685864271035 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 1895288090345 5660704121034 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 218595, 439491, 880555, 1746695, 3465695,
    6776445, 13624221, 27032421, 51952745, 104452361, 207248561, 390164295, 522261805, 531637613,
    613428015, 621745683, 643561321, 742570755, 763305715, 838005051, 867408737, 940589623, 960287835,
    1000856235, 1014427167, 1036242805, 1267751231, 1294300995, 1396675085, 1482624321, 1534646227, 1566785415,
    1594912839, 1690711945, 1930683963, 1984594859, 2289917145, 2471040535, 2602226211, 2658188065, 2821768869,
    3108728415, 3217806605, 3803253693, 4190025255, 4337043685, 4603938681, 4702948115, 5072135835, 5953784577,
    6338756155, 6424705391, 7413121605, 7673231135, 7974564195, 9653419815, 9922974295, 12227665099, 13011131055,
    14108844345, 16480766003, 19016268465, 19274116173, 19950400951, 23019693405, 29158278313, 29768922885, 32123526955,
    36682995297, 49442298009, 59851202853, 61138325495, 82403830015, 87474834939, 96370580865, 99752004755, 145791391565,
    183414976485, 247211490045, 299256014265, 379057618069, 437374174695, 1137172854207, 1895288090345] seed (by decide)

lemma pieces {p E : ℕ} (lo : 726 ≤ p) (hi : p ≤ 242251)
    (small : 31 ≤ E) (big : E ≤ 5660704121034 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5685864271035) ∧ (∀ i ∈ b, i ∣ 5685864271035) := by
  by_cases h : E ≤ 5660704121034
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
  have uk : k ≤ 5660704121034 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5660704121035 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 726 ≤ p) (lt : p < q) (hi : q ≤ 242251)
    (small : 31 ≤ E) (big : E ≤ 5685864271035 * p + 5660704121034 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5685864271035) ∧ (∀ i ∈ b, i ∣ 5685864271035) ∧ (∀ i ∈ c, i ∣ 5685864271035) := by
  by_cases low : E ≤ 5660704121034 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5685864271035 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 5685864271035 * p by omega) (by omega)
    refine ⟨a, {5685864271035}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2842932135517 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 2842932135517 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 5685864271035) : p * i ∈ (5685864271035 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5685864271035 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 726 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5685864271035 * p * q).properDivisors, d) = 5685864271035 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5685864271035) ∧ (∀ i ∈ b, i ∣ 5685864271035) ∧ (∀ i ∈ c, i ∣ 5685864271035)) :
    Nat.Pseudoperfect (5685864271035 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5685864271035 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5685864271035 < 5685864271035 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5685864271035 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5685864271035 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 726 ≤ p) (lt : p < q)
    (bound : 5685864271035 * p * q < 10 ^ 21) : ¬ Nat.Weird (5685864271035 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5685864271035 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5685864271035 * p * q).divisors, d) = 11356073164800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5685864271035 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5685864271035 * p * q < ∑ d ∈ (5685864271035 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 15655377270 * (p * q) = 11356073164800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 726 * p + 726 * q ≤ p * q + 726 * 726 := by
    nlinarith only [lo, show 726 ≤ q from lo.trans lt.le]
  have hi : q ≤ 242251 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5685864271035 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5685864271035 * p + 5660704121034 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 12090*u = 12090*v) : 31 ≤ e := by omega
    exact div (u := 1294903*(p*q)) (v := 939294720*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (5685864271035 * p)) : 726 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V191

namespace V36481

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 1086000075767685 := by
  rw [show 1086000075767685 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191^3 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191^3) := by
    apply Nat.Coprime.pow_right
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1086000075767685, d) = 2169010284134400 := by
  have h191 : (∑ d ∈ ((191 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (191 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1086000075767685 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191^3 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59) (191^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 59 by norm_num),
    h191]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1086000075767685 ∧ x ≤ m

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
    (div : d ∣ 1086000075767685) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 1086000075767685 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 362000025255895 1081419681161860 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 218595, 439491, 880555, 1746695, 3465695,
    6967871, 13917215, 27032421, 54539095, 107436545, 216004001, 431433665, 838005051, 1690711945,
    3240060015, 6424705391, 13011131055, 25815962055, 49442298009, 87474834939, 94393748437, 96370580865, 99752004755,
    101542784083, 117164750865, 118753425453, 122920212311, 141831014205, 145791391565, 160058964741, 165675068767, 179652617993,
    183414976485, 191163540885, 193755588897, 197922375755, 242140485121, 247211490045, 266764941235, 283181245311, 293117429357,
    299256014265, 304628352249, 322925981495, 368760636933, 379057618069, 437374174695, 471968742185, 497025206301, 507713920415,
    538957853979, 593767127265, 614601061555, 726421455363, 800294823705, 828375343835, 879352288071, 898263089965, 968777944485,
    1137172854207, 1210702425605, 1227118729681, 1415906226555, 1465587146785, 1523141761245, 1843803184665, 1895288090345, 2335484033909,
    2485126031505, 2694789269895, 3147826306573, 3632107276815, 3681356189043, 3810526581641, 4396761440355, 5569231157783, 5685864271035,
    6135593648405, 7006452101727, 9443478919719, 11431579744923, 11677420169545, 15739131532865, 16707693473349, 18406780945215, 19052632908205,
    27846155788915, 35032260508635, 47217394598595, 57157898724615, 72400005051179, 83538467366745, 217200015153537, 362000025255895] seed (by decide)

namespace Lucas5396617

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 5396617) (b : Bool) : ZMod 5396617 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 5396617) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 5396617) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 5396617) ^ ((5396617 - 1 : ℕ) / 1) = 1 := by
  rw [show (5396617 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 5396617) ^ ((5396617 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (5396617 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 5396617) ^ ((5396617 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (5396617 - 1 : ℕ) / 3 =
        [true, true, false, true, true, false, true, true, true, false, false, true, false, true, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 5396617) ^ ((5396617 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (5396617 - 1 : ℕ) / 17 =
        [true, false, false, true, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 5396617) ^ ((5396617 - 1 : ℕ) / 4409) ≠ 1 := by
  rw [show (5396617 - 1 : ℕ) / 4409 =
        [true, false, false, true, true, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 5396617 := by
  apply lucas_primality 5396617 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 5396617 - 1 = (2^3 * 3^2 * 17 * 4409 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 4409 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas5396617

namespace Lucas452290777

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 452290777) (b : Bool) : ZMod 452290777 :=
  if b then a * a * 10 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (10 : ZMod 452290777) ^ (l.foldl digit n) =
      l.foldl squareBit ((10 : ZMod 452290777) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 1) = 1 := by
  rw [show (452290777 - 1 : ℕ) / 1 =
        [true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (452290777 - 1 : ℕ) / 2 =
        [true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (452290777 - 1 : ℕ) / 3 =
        [true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, true, true, false, false, false, false, true, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (452290777 - 1 : ℕ) / 7 =
        [true, true, true, true, false, true, true, false, false, true, true, true, true, false, true, false, true, false, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 47) ≠ 1 := by
  rw [show (452290777 - 1 : ℕ) / 47 =
        [true, false, false, true, false, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (10 : ZMod 452290777) ^ ((452290777 - 1 : ℕ) / 167) ≠ 1 := by
  rw [show (452290777 - 1 : ℕ) / 167 =
        [true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 452290777 := by
  apply lucas_primality 452290777 10
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 452290777 - 1 = (2^3 * 3 * 7^4 * 47 * 167 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 47 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 167 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas452290777

namespace Lucas322190892685385989

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 322190892685385989) (b : Bool) : ZMod 322190892685385989 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 322190892685385989) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 322190892685385989) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 1) = 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 1 =
        [true, false, false, false, true, true, true, true, false, false, false, true, false, true, false, false, true, true, false, true, true, true, false, true, false, false, false, true, true, true, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 2 =
        [true, false, false, false, true, true, true, true, false, false, false, true, false, true, false, false, true, true, false, true, true, true, false, true, false, false, false, true, true, true, false, true, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 3 =
        [true, false, true, true, true, true, true, false, true, true, false, false, false, true, true, false, false, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, false, false, true, false, true, false, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 11 =
        [true, true, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, true, false, true, true, false, false, false, true, true, true, false, false, true, false, true, false, false, true, false, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 5396617) ≠ 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 5396617 =
        [true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, true, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 322190892685385989) ^ ((322190892685385989 - 1 : ℕ) / 452290777) ≠ 1 := by
  rw [show (322190892685385989 - 1 : ℕ) / 452290777 =
        [true, false, true, false, true, false, false, true, true, true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 322190892685385989 := by
  apply lucas_primality 322190892685385989 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 322190892685385989 - 1 = (2^2 * 3 * 11 * 5396617 * 452290777 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 5396617 := (Nat.prime_dvd_prime_iff_eq hr Lucas5396617.check).mp h
    subst r
    exact powerCase4
  · have eq : r = 452290777 := (Nat.prime_dvd_prime_iff_eq hr Lucas452290777.check).mp h
    subst r
    exact powerCase5

end Lucas322190892685385989

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 726 ≤ p) (ord : p ≤ q) (hi : q ≤ 1268)
    (he : 30 + 2989867400970 * (p * q) = 2169010284134400 * (p + q + 1)) : False := by
  have h1 : 72300342804480 ≤ 99662246699 * p := by linarith only [lo]
  have h2 : 72300342804480 ≤ 99662246699 * q := by linarith only [lo, ord]
  have eqn : (99662246699 * p - 72300342804480) * (99662246699 * q - 72300342804480) =
      322190892685385989 * 16246719889 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (99662246699*p - 72300342804480 + 72300342804480) * (99662246699*q - 72300342804480 + 72300342804480) =
        99662246699*p*(99662246699*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 322190892685385989 ∣ (99662246699 * p - 72300342804480) * (99662246699 * q - 72300342804480) :=
    ⟨16246719889, eqn⟩
  have none : ∀ x : ℕ, 726 ≤ x → x ≤ 1268 → ¬ 322190892685385989 ∣ 99662246699 * x - 72300342804480 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 99662246699 * x - 72300342804480 < 322190892685385989 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas322190892685385989.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 726 ≤ p) (hi : p ≤ 1268)
    (small : 31 ≤ E) (big : E ≤ 1081419681161860 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1086000075767685) ∧ (∀ i ∈ b, i ∣ 1086000075767685) := by
  by_cases h : E ≤ 1081419681161860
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
  have uk : k ≤ 1081419681161860 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1081419681161861 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 726 ≤ p) (lt : p < q) (hi : q ≤ 1268)
    (small : 31 ≤ E) (big : E ≤ 1086000075767685 * p + 1081419681161860 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1086000075767685) ∧ (∀ i ∈ b, i ∣ 1086000075767685) ∧ (∀ i ∈ c, i ∣ 1086000075767685) := by
  by_cases low : E ≤ 1081419681161860 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1086000075767685 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1086000075767685 * p by omega) (by omega)
    refine ⟨a, {1086000075767685}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 543000037883842 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 543000037883842 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1086000075767685) : p * i ∈ (1086000075767685 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1086000075767685 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 726 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1086000075767685 * p * q).properDivisors, d) = 1086000075767685 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1086000075767685) ∧ (∀ i ∈ b, i ∣ 1086000075767685) ∧ (∀ i ∈ c, i ∣ 1086000075767685)) :
    Nat.Pseudoperfect (1086000075767685 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1086000075767685 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1086000075767685 < 1086000075767685 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1086000075767685 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1086000075767685 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 726 ≤ p) (lt : p < q)
    (bound : 1086000075767685 * p * q < 10 ^ 21) : ¬ Nat.Weird (1086000075767685 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1086000075767685 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1086000075767685 * p * q).divisors, d) = 2169010284134400 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1086000075767685 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1086000075767685 * p * q < ∑ d ∈ (1086000075767685 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 2989867400970 * (p * q) = 2169010284134400 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 726 * p + 726 * q ≤ p * q + 726 * 726 := by
    nlinarith only [lo, show 726 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1268 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1086000075767685 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1086000075767685 * p + 1081419681161860 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 99662246699*(p*q)) (v := 72300342804480*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (1086000075767685 * p)) : 726 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V36481

namespace V11269

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 335465991991065 := by
  rw [show 335465991991065 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 191^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c6 : p.Coprime (59^2) := by
    apply Nat.Coprime.pow_right
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191^2) := by
    apply Nat.Coprime.pow_right
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 335465991991065, d) = 670197584609280 := by
  have h59 : (∑ d ∈ ((59 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (59 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h191 : (∑ d ∈ ((191 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (191 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 335465991991065 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 191^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 59^2) (191^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (59^2) by decide).sum_divisors_mul,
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
    h59,
    h191]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 335465991991065 ∧ x ≤ m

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
    (div : d ∣ 335465991991065) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 335465991991065 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 111821997330355 334435515574686 :=
  follow [
    39, 69, 115, 247, 465, 955, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 226265, 451763, 880555, 1770379, 3465695,
    7014215, 13917215, 27032421, 54539095, 107436545, 207248561, 419713905, 838005051, 1650874693,
    3217806605, 6424705391, 12227665099, 13011131055, 14108844345, 14603891515, 15272751741, 16480766003, 18488067897,
    18885660755, 19016268465, 19274116173, 19683505955, 19950400951, 23019693405, 24763120395, 25454586235, 27021022311,
    29158278313, 29768922885, 30813446495, 31366619167, 32123526955, 36192252885, 36682995297, 37970117939, 43811674545,
    45035037185, 49442298009, 51177115483, 55494787757, 56656982265, 59050517865, 59851202853, 61138325495, 74797322629,
    76363758705, 82403830015, 87474834939, 90544127393, 92440339485, 94099857501, 96370580865, 99752004755, 113910353817,
    117091096681, 135105111555, 145791391565, 153531346449, 156833095835, 166484363271, 183414976485, 189850589695, 224391967887,
    247211490045, 255885577415, 271632382179, 277473938785, 299256014265, 351273290043, 373986613145, 379057618069, 437374174695,
    452720636965, 470499287505, 569551769085, 585455483405, 721432240841, 767656732245, 832421816355, 972365194177, 1121959839435,
    1137172854207, 1177073656109, 1358161910895, 1720338420467, 1756366450215, 1895288090345, 2164296722523, 2917095582531, 3531220968327,
    3607161204205, 4861825970885, 5161015261401, 5685864271035, 5885368280545, 8601692102335, 10821483612615, 14585477912655, 17656104841635,
    22364399466071, 25805076307005, 67093198398213, 111821997330355] seed (by decide)

lemma pieces {p E : ℕ} (lo : 913 ≤ p) (hi : p ≤ 3264)
    (small : 31 ≤ E) (big : E ≤ 334435515574686 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 335465991991065) ∧ (∀ i ∈ b, i ∣ 335465991991065) := by
  by_cases h : E ≤ 334435515574686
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
  have uk : k ≤ 334435515574686 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 334435515574687 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 913 ≤ p) (lt : p < q) (hi : q ≤ 3264)
    (small : 31 ≤ E) (big : E ≤ 335465991991065 * p + 334435515574686 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 335465991991065) ∧ (∀ i ∈ b, i ∣ 335465991991065) ∧ (∀ i ∈ c, i ∣ 335465991991065) := by
  by_cases low : E ≤ 334435515574686 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 335465991991065 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 335465991991065 * p by omega) (by omega)
    refine ⟨a, {335465991991065}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 167732995995532 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 167732995995532 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 335465991991065) : p * i ∈ (335465991991065 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 335465991991065 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 913 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (335465991991065 * p * q).properDivisors, d) = 335465991991065 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 335465991991065) ∧ (∀ i ∈ b, i ∣ 335465991991065) ∧ (∀ i ∈ c, i ∣ 335465991991065)) :
    Nat.Pseudoperfect (335465991991065 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (335465991991065 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 335465991991065 < 335465991991065 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 335465991991065 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (335465991991065 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 913 ≤ p) (lt : p < q)
    (bound : 335465991991065 * p * q < 10 ^ 21) : ¬ Nat.Weird (335465991991065 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (335465991991065 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (335465991991065 * p * q).divisors, d) = 670197584609280 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 335465991991065 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 335465991991065 * p * q < ∑ d ∈ (335465991991065 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 734399372850 * (p * q) = 670197584609280 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 913 * p + 913 * q ≤ p * q + 913 * 913 := by
    nlinarith only [lo, show 913 ≤ q from lo.trans lt.le]
  have hi : q ≤ 3264 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 335465991991065 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 335465991991065 * p + 334435515574686 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 12090*u = 12090*v) : 31 ≤ e := by omega
    exact div (u := 60744365*(p*q)) (v := 55434043392*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (335465991991065 * p)) : 913 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V11269

namespace V31

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 922836609435 := by
  rw [show 922836609435 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 922836609435, d) = 1844939980800 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 922836609435 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 59) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 191 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 922836609435 ∧ x ≤ m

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
    (div : d ∣ 922836609435) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 922836609435 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 307612203145 921489796844 :=
  follow [
    39, 69, 115, 247, 465, 961, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 218595, 439491, 880555, 1746695, 3487469,
    6776445, 13624221, 24622765, 24777463, 26555685, 27297205, 31171647, 32488527, 33187205,
    33637201, 35792445, 38812155, 40173985, 41751645, 42013959, 45337097, 50541465, 50859003,
    51952745, 52312035, 54147545, 54881749, 63325095, 64019189, 68121105, 70023265, 73868295,
    74332389, 80211787, 81891615, 84765005, 86286733, 99561615, 100911603, 104452361, 120521955,
    123887315, 136011291, 140783617, 152661143, 155858235, 162442635, 164645247, 168186005, 192057567,
    205760671, 210069795, 226685485, 240635361, 249078707, 254295015, 258860199, 274408745, 313357083,
    320095945, 322107019, 371661945, 401058935, 422350851, 431433665, 457983429, 504558015, 522261805,
    617282013, 680056455, 703918085, 747236121, 763305715, 823226235, 960287835, 966321057, 1028803355,
    1042753231, 1203176805, 1245393535, 1294300995, 1566785415, 1610535095, 1984594859, 2111754255, 2289917145,
    2674888723, 3086410065, 3128259693, 3238023191, 3736180605, 4732495433, 4831605285, 5213766155, 5953784577,
    8024666169, 9714069573, 9922974295, 13374443615, 14197486299, 15641298465, 16190115955, 23662477165, 29768922885,
    40123330845, 48570347865, 61522440629, 70987431495, 184567321887, 307612203145] seed (by decide)

namespace Lucas10098857

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 10098857) (b : Bool) : ZMod 10098857 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 10098857) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 10098857) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 10098857) ^ ((10098857 - 1 : ℕ) / 1) = 1 := by
  rw [show (10098857 - 1 : ℕ) / 1 =
        [true, false, false, true, true, false, true, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 10098857) ^ ((10098857 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (10098857 - 1 : ℕ) / 2 =
        [true, false, false, true, true, false, true, false, false, false, false, true, true, false, false, false, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 10098857) ^ ((10098857 - 1 : ℕ) / 743) ≠ 1 := by
  rw [show (10098857 - 1 : ℕ) / 743 =
        [true, true, false, true, false, true, false, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 10098857) ^ ((10098857 - 1 : ℕ) / 1699) ≠ 1 := by
  rw [show (10098857 - 1 : ℕ) / 1699 =
        [true, false, true, true, true, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 10098857 := by
  apply lucas_primality 10098857 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 10098857 - 1 = (2^3 * 743 * 1699 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 743 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 1699 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas10098857

namespace Lucas14988804350257

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 14988804350257) (b : Bool) : ZMod 14988804350257 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 14988804350257) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 14988804350257) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 1) = 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 1 =
        [true, true, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, true, true, true, true, false, false, false, false, true, false, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 2 =
        [true, true, false, true, true, false, true, false, false, false, false, true, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, true, true, true, true, false, false, false, false, true, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 3 =
        [true, false, false, true, false, false, false, true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 11 =
        [true, false, false, true, true, true, true, false, true, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, true, false, true, true, true, false, false, false, true, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 937) ≠ 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 937 =
        [true, true, true, false, true, true, true, false, false, true, false, true, true, true, true, false, false, false, true, false, false, true, false, true, false, true, true, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (5 : ZMod 14988804350257) ^ ((14988804350257 - 1 : ℕ) / 10098857) ≠ 1 := by
  rw [show (14988804350257 - 1 : ℕ) / 10098857 =
        [true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 14988804350257 := by
  apply lucas_primality 14988804350257 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 14988804350257 - 1 = (2^4 * 3^2 * 11 * 937 * 10098857 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 937 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 10098857 := (Nat.prime_dvd_prime_iff_eq hr Lucas10098857.check).mp h
    subst r
    exact powerCase5

end Lucas14988804350257

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 2517 ≤ p) (ord : p ≤ q) (hi : q ≤ 430518)
    (he : 30 + 733238070 * (p * q) = 1844939980800 * (p + q + 1)) : False := by
  have h1 : 61497999360 ≤ 24441269 * p := by linarith only [lo]
  have h2 : 61497999360 ≤ 24441269 * q := by linarith only [lo, ord]
  have eqn : (24441269 * p - 61497999360) * (24441269 * q - 61497999360) =
      14988804350257 * 252422203 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (24441269*p - 61497999360 + 61497999360) * (24441269*q - 61497999360 + 61497999360) =
        24441269*p*(24441269*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 14988804350257 ∣ (24441269 * p - 61497999360) * (24441269 * q - 61497999360) :=
    ⟨252422203, eqn⟩
  have none : ∀ x : ℕ, 2517 ≤ x → x ≤ 430518 → ¬ 14988804350257 ∣ 24441269 * x - 61497999360 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 24441269 * x - 61497999360 < 14988804350257 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas14988804350257.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 2517 ≤ p) (hi : p ≤ 430518)
    (small : 31 ≤ E) (big : E ≤ 921489796844 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 922836609435) ∧ (∀ i ∈ b, i ∣ 922836609435) := by
  by_cases h : E ≤ 921489796844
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
  have uk : k ≤ 921489796844 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 921489796845 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2517 ≤ p) (lt : p < q) (hi : q ≤ 430518)
    (small : 31 ≤ E) (big : E ≤ 922836609435 * p + 921489796844 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 922836609435) ∧ (∀ i ∈ b, i ∣ 922836609435) ∧ (∀ i ∈ c, i ∣ 922836609435) := by
  by_cases low : E ≤ 921489796844 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 922836609435 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 922836609435 * p by omega) (by omega)
    refine ⟨a, {922836609435}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 461418304717 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 461418304717 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 922836609435) : p * i ∈ (922836609435 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 922836609435 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2517 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (922836609435 * p * q).properDivisors, d) = 922836609435 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 922836609435) ∧ (∀ i ∈ b, i ∣ 922836609435) ∧ (∀ i ∈ c, i ∣ 922836609435)) :
    Nat.Pseudoperfect (922836609435 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (922836609435 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 922836609435 < 922836609435 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 922836609435 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (922836609435 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2517 ≤ p) (lt : p < q)
    (bound : 922836609435 * p * q < 10 ^ 21) : ¬ Nat.Weird (922836609435 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (922836609435 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (922836609435 * p * q).divisors, d) = 1844939980800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 922836609435 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 922836609435 * p * q < ∑ d ∈ (922836609435 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 733238070 * (p * q) = 1844939980800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2517 * p + 2517 * q ≤ p * q + 2517 * 2517 := by
    nlinarith only [lo, show 2517 ≤ q from lo.trans lt.le]
  have hi : q ≤ 430518 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 922836609435 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 922836609435 * p + 921489796844 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 24441269*(p*q)) (v := 61497999360*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (922836609435 * p)) : 2517 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V31

namespace V961

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p) :
    p.Coprime 28607934892485 := by
  rw [show 28607934892485 = 3 * 5 * 13 * 19 * 23 * 31^3 * 59 * 191 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 191 → p.Coprime k := by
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
  have c5 : p.Coprime (31^3) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (59) := by
    exact h 59 (by decide) (by decide)
  have c7 : p.Coprime (191) := by
    exact h 191 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 28607934892485, d) = 57194997350400 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 28607934892485 = 3 * 5 * 13 * 19 * 23 * 31^3 * 59 * 191 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^3 * 59) (191) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^3) (59) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 59 by norm_num),
    sigma_prime (show Nat.Prime 191 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 28607934892485 ∧ x ≤ m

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
    (div : d ∣ 28607934892485) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 28607934892485 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 9535978297495 28571153144956 :=
  follow [
    39, 69, 115, 247, 465, 961, 1829, 3705, 7449,
    14573, 28405, 57109, 114855, 218595, 446865, 880555, 1770379, 3487469,
    6776445, 13624221, 27297205, 54147545, 108111539, 210069795, 422350851, 606395805, 617282013,
    654359315, 680056455, 703918085, 747236121, 763305715, 768101353, 823226235, 846213355, 960287835,
    966321057, 1007144337, 1028803355, 1042753231, 1109565795, 1203176805, 1245393535, 1294300995, 1302432729,
    1405450007, 1566785415, 1576629093, 1610535095, 1621673085, 1678573895, 1701334219, 1963077945, 1984594859,
    2111754255, 2170721215, 2289917145, 2304304059, 2486565397, 2538640065, 2627715155, 2674888723, 3086410065,
    3128259693, 3238023191, 3736180605, 3840506765, 4216350021, 4364292127, 4732495433, 4831605285, 5035721685,
    5104002657, 5213766155, 5953784577, 6378580801, 6512163645, 7027250035, 7459696191, 7721439917, 7883145465,
    8024666169, 8506671095, 9714069573, 9922974295, 9985317589, 11521520295, 12432826985, 13092876381, 13374443615,
    14197486299, 15641298465, 16190115955, 19135742403, 21081750105, 21821460635, 23164319751, 23662477165, 25520013285,
    29768922885, 29955952767, 31892904005, 32325350161, 37298480955, 38607199585, 40123330845, 48570347865, 49926587945,
    61522440629, 65464381905, 70987431495, 82921550413, 95678712015, 96976050483, 100378718921, 115821598755, 146707358423,
    149779763835, 161626750805, 184567321887, 248764651239, 301136156763, 307612203145, 414607752065, 440122075269, 484880252415,
    501893594605, 733536792115, 922836609435, 1243823256195, 1505680783815, 1907195659499, 2200610376345, 5721586978497, 9535978297495] seed (by decide)

lemma pieces {p E : ℕ} (lo : 2741 ≤ p) (hi : p ≤ 12752)
    (small : 31 ≤ E) (big : E ≤ 28571153144956 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 28607934892485) ∧ (∀ i ∈ b, i ∣ 28607934892485) := by
  by_cases h : E ≤ 28571153144956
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
  have uk : k ≤ 28571153144956 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 28571153144957 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2741 ≤ p) (lt : p < q) (hi : q ≤ 12752)
    (small : 31 ≤ E) (big : E ≤ 28607934892485 * p + 28571153144956 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 28607934892485) ∧ (∀ i ∈ b, i ∣ 28607934892485) ∧ (∀ i ∈ c, i ∣ 28607934892485) := by
  by_cases low : E ≤ 28571153144956 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 28607934892485 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 28607934892485 * p by omega) (by omega)
    refine ⟨a, {28607934892485}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 14303967446242 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 14303967446242 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 28607934892485) : p * i ∈ (28607934892485 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 28607934892485 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2741 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (28607934892485 * p * q).properDivisors, d) = 28607934892485 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 28607934892485) ∧ (∀ i ∈ b, i ∣ 28607934892485) ∧ (∀ i ∈ c, i ∣ 28607934892485)) :
    Nat.Pseudoperfect (28607934892485 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (28607934892485 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 28607934892485 < 28607934892485 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 28607934892485 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (28607934892485 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2741 ≤ p) (lt : p < q)
    (bound : 28607934892485 * p * q < 10 ^ 21) : ¬ Nat.Weird (28607934892485 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (28607934892485 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (28607934892485 * p * q).divisors, d) = 57194997350400 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 28607934892485 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 28607934892485 * p * q < ∑ d ∈ (28607934892485 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 20872434570 * (p * q) = 57194997350400 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2741 * p + 2741 * q ≤ p * q + 2741 * 2741 := by
    nlinarith only [lo, show 2741 ≤ q from lo.trans lt.le]
  have hi : q ≤ 12752 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 28607934892485 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 28607934892485 * p + 28571153144956 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 390*u = 390*v) : 31 ≤ e := by omega
    exact div (u := 53519063*(p*q)) (v := 146653839360*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 193 ≤ p)
    (hd : Nat.Deficient (28607934892485 * p)) : 2741 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V961

-- A repeated tail factor r satisfies 712 ≤ r ≤ 6868.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 59454259200 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*29768922885*r^2 - num r ∣ num r - 30)

def testRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testRange a n && test (a+n)

lemma checked {a r n : ℕ} (ok : testRange a n = true) (lo : a ≤ r)
    (hi : r < a+n) : test r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRange, Bool.and_eq_true] at ok
    by_cases h : r = a+n
    · rw [h]
      exact ok.2
    exact ih ok.1 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
lemma remainder {r : ℕ} (lo : 712 ≤ r) (hi : r ≤ 6868) : test r = true := by
  by_cases h0 : r < 962
  · exact checked (a := 712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1212
  · exact checked (a := 962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 1462
  · exact checked (a := 1212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 1712
  · exact checked (a := 1462) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 1962
  · exact checked (a := 1712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2212
  · exact checked (a := 1962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 2462
  · exact checked (a := 2212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 2712
  · exact checked (a := 2462) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 2962
  · exact checked (a := 2712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3212
  · exact checked (a := 2962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 3462
  · exact checked (a := 3212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 3712
  · exact checked (a := 3462) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 3962
  · exact checked (a := 3712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4212
  · exact checked (a := 3962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h14 : r < 4462
  · exact checked (a := 4212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h15 : r < 4712
  · exact checked (a := 4462) (n := 250) (by decide) (by omega) (by omega)
  by_cases h16 : r < 4962
  · exact checked (a := 4712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h17 : r < 5212
  · exact checked (a := 4962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h18 : r < 5462
  · exact checked (a := 5212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h19 : r < 5712
  · exact checked (a := 5462) (n := 250) (by decide) (by omega) (by omega)
  by_cases h20 : r < 5962
  · exact checked (a := 5712) (n := 250) (by decide) (by omega) (by omega)
  by_cases h21 : r < 6212
  · exact checked (a := 5962) (n := 250) (by decide) (by omega) (by omega)
  by_cases h22 : r < 6462
  · exact checked (a := 6212) (n := 250) (by decide) (by omega) (by omega)
  by_cases h23 : r < 6712
  · exact checked (a := 6462) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 6712) (n := 157) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 712 ≤ r)
    (hex : (∑ d ∈ (29768922885 * r^2 * s).properDivisors, d) = 29768922885 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 29768922885) ∧ (∀ i ∈ b, i ∣ 29768922885)) :
    Nat.Pseudoperfect (29768922885 * r^2 * s) := by
  have pp := hr.pos
  have pq := hs.pos
  obtain ⟨a, b, hsum, da, db⟩ := ha
  let u := b.image (fun i => r^2 * i)
  have np := hr.coprime_iff_not_dvd.mp (V1.base_coprime hr (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0))
      (dvd_mul_right _ _)) (da _ hi))
  have sub : a ∪ u ⊆ (29768922885 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 29768922885 * r^2 := by
      rcases Finset.mem_union.mp hi with ha | hu
      · exact dvd_trans (da _ ha) (dvd_mul_right _ _)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      rw [mul_comm (r^2) j]
      exact Nat.mul_dvd_mul (db _ hj) (dvd_refl _)
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_trans dvd (dvd_mul_right _ _), lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hs.one_lt)⟩
  have tot : (∑ i ∈ a ∪ u, i) = E := by
    rw [Finset.sum_union du]
    unfold u
    rw [Finset.sum_image, ← Finset.mul_sum]
    · exact hsum
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r^2) eq
  refine ⟨by positivity, (29768922885 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 712 ≤ r) (ls : 712 ≤ s)
    (cap : 29768922885 * r^2 * s < 10^21)
    (hw : Nat.Weird (29768922885 * r^2 * s))
    (proper : ∀ d ∈ (29768922885 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 712^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 47179885 := by
    have h := Nat.mul_le_mul_left (29768922885 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 6868 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 6869 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 66263 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 29768922885 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (29768922885 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 29768922885 * r^2 * s = 29768922885 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 29768922885 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (29768922885 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 29768922885 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 29768922885 * r^2 * s < ∑ d ∈ (29768922885 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*29768922885*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*29768922885*r^2 := by
      by_contra! le
      linarith only [he, eq, big, Nat.mul_le_mul_right s le, show 30 < num r by
        unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]]
    refine ⟨s, ?_⟩
    have h1 := Nat.sub_add_cancel big
    have h3 := congrArg (fun x : ℕ => x * s) (Nat.sub_add_cancel hh.le)
    dsimp at h3
    linarith only [he, eq, h1, h3]
  unfold num at he
  have hmin : 31 ≤ E := by
    have aux {e x y : ℕ} (p : 0 < e) (n : e ≠ 30) (h : e + 30*x = 30*y) : 31 ≤ e := by omega
    exact aux (x := 1984594859 * r^2*s) (y := 1981808640 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 29627748527 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 29768922885)
    (ineq : 2 * (29768922885 * r) * (r + 1) ≤ 59454259200 * (1 + r + r^2)) :
    ¬ Nat.Deficient (29768922885 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 29768922885 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient191

set_option maxHeartbeats 18000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (59, 1, false), (191, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 193) ∧ ys.length = 2 →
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
  have hx6 : x6 = 59 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 191 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 29768922885 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
    rw [show 29768922885 = 3 * 5 * 13 * 19 * 23 * 31 * 59 * 191 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 191 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (29768922885 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 29768922885 * p by positivity)
  have strong := Deficient191.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 29768922885 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
      rw [show 29768922885 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 59 * 191 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 191 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 29768922885 * 19 < 29768922885 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 29768922885 strong) (show 712 ≤ q by omega)
      omega
    exact Deficient191.no_extra (r := 19) (m := 1566785415) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 29768922885 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
      rw [show 29768922885 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 59 * 191 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 he6)) (pow_dvd_pow 191 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 29768922885 * 23 < 29768922885 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 29768922885 strong) (show 712 ≤ q by omega)
      omega
    exact Deficient191.no_extra (r := 23) (m := 1294300995) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut5 : 2 ≤ e5 → 2517 ≤ p := by
    intro h
    have hv : 922836609435 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
      rw [show 922836609435 = 3 * 5 * 13 * 19 * 23 * 31^2 * 59 * 191 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 59 he6)) (pow_dvd_pow 191 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient191.V31.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 922836609435 * p by positivity)
  have cut6 : 2 ≤ e6 → 891 ≤ p := by
    intro h
    have hv : 1756366450215 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 59^e6 * 191^e7 * p^a * q^b := by
      rw [show 1756366450215 = 3 * 5 * 13 * 19 * 23 * 31 * 59^2 * 191 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 59 (show 2 ≤ e6 by omega))) (pow_dvd_pow 191 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient191.V59.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1756366450215 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, pow_one, pow_one, pow_one, pow_one,
    pow_one] at hlt hw hproper
  have pq : p < q := by omega
  have bad11131 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 3).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11122 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11113 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 3).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21121 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21112 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12121 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 891 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12112 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 891 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11221 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 2).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11212 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 2).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad11411 : ¬ (1 ≤ e5 ∧ 1 ≤ e6 ∧ 4 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 712 ≤ p := strong
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad12311 : ¬ (1 ≤ e5 ∧ 2 ≤ e6 ∧ 3 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 891 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad13211 : ¬ (1 ≤ e5 ∧ 3 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 891 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad14111 : ¬ (1 ≤ e5 ∧ 4 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 891 ≤ p := cut6 (le_trans (by decide) v)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad21311 : ¬ (2 ≤ e5 ∧ 1 ≤ e6 ∧ 3 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad22211 : ¬ (2 ≤ e5 ∧ 2 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad23111 : ¬ (2 ≤ e5 ∧ 3 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad31211 : ¬ (3 ≤ e5 ∧ 1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad32111 : ¬ (3 ≤ e5 ∧ 2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad41111 : ¬ (4 ≤ e5 ∧ 1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 1 ≤ b) := by
    rintro ⟨u, v, w, y, z⟩
    have low : 2517 ≤ p := cut5 (le_trans (by decide) u)
    have dp' := (Nat.pow_le_pow_left low 1).trans (Nat.pow_le_pow_right posp y)
    have dq' := (Nat.pow_le_pow_left (low.trans pq.le) 1).trans (Nat.pow_le_pow_right posq z)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23) (Nat.pow_le_pow_right (by decide : 0 < 31) u))
      (Nat.pow_le_pow_right (by decide : 0 < 59) v))
      (Nat.pow_le_pow_right (by decide : 0 < 191) w)) dp') dq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have high : 712 ≤ q := strong.trans pq.le
  have suffix : (a = 1 ∧ b = 1) ∨
      (e5 = 1 ∧ e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    rcases Nat.eq_or_lt_of_le ha with ea | la2
    · rcases Nat.eq_or_lt_of_le hb with eb | lb2
      · exact Or.inl ⟨ea.symm, eb.symm⟩
      rcases Nat.eq_or_lt_of_le lb2 with eb | lb3
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
        · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
          · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
            · exact Or.inr ⟨ee5.symm, ee6.symm, ee7.symm, Or.inr ⟨ea.symm, eb.symm⟩⟩
            exact False.elim (bad11212 ⟨he5, he6, le72, ha, lb2⟩)
          exact False.elim (bad12112 ⟨he5, le62, he7, ha, lb2⟩)
        exact False.elim (bad21112 ⟨le52, he6, he7, ha, lb2⟩)
      exact False.elim (bad11113 ⟨he5, he6, he7, ha, lb3⟩)
    rcases Nat.eq_or_lt_of_le la2 with ea | la3
    · rcases Nat.eq_or_lt_of_le hb with eb | lb2
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
        · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
          · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
            · exact Or.inr ⟨ee5.symm, ee6.symm, ee7.symm, Or.inl ⟨ea.symm, eb.symm⟩⟩
            exact False.elim (bad11221 ⟨he5, he6, le72, la2, hb⟩)
          exact False.elim (bad12121 ⟨he5, le62, he7, la2, hb⟩)
        exact False.elim (bad21121 ⟨le52, he6, he7, la2, hb⟩)
      exact False.elim (bad11122 ⟨he5, he6, he7, la2, lb2⟩)
    exact False.elim (bad11131 ⟨he5, he6, he7, la3, hb⟩)
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw hproper
    have cases : (e5 = 1 ∧ e6 = 1 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 2 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 3 ∧ e7 = 1) ∨
        (e5 = 1 ∧ e6 = 1 ∧ e7 = 2) ∨
        (e5 = 1 ∧ e6 = 1 ∧ e7 = 3) ∨
        (e5 = 1 ∧ e6 = 2 ∧ e7 = 2) ∨
        (e5 = 2 ∧ e6 = 1 ∧ e7 = 1) ∨
        (e5 = 2 ∧ e6 = 1 ∧ e7 = 2) ∨
        (e5 = 2 ∧ e6 = 2 ∧ e7 = 1) ∨
        (e5 = 3 ∧ e6 = 1 ∧ e7 = 1) := by
      rcases Nat.eq_or_lt_of_le he5 with ee5 | le52
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))
          rcases Nat.eq_or_lt_of_le le73 with ee7 | le74
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))
          exact False.elim (bad11411 ⟨he5, he6, le74, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le62 with ee6 | le63
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))))
          exact False.elim (bad12311 ⟨he5, le62, le73, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le63 with ee6 | le64
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))
          exact False.elim (bad13211 ⟨he5, le63, le72, ha, hb⟩)
        exact False.elim (bad14111 ⟨he5, le64, he7, ha, hb⟩)
      rcases Nat.eq_or_lt_of_le le52 with ee5 | le53
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))))
          rcases Nat.eq_or_lt_of_le le72 with ee7 | le73
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩)))))))
          exact False.elim (bad21311 ⟨le52, he6, le73, ha, hb⟩)
        rcases Nat.eq_or_lt_of_le le62 with ee6 | le63
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee5.symm, ee6.symm, ee7.symm⟩))))))))
          exact False.elim (bad22211 ⟨le52, le62, le72, ha, hb⟩)
        exact False.elim (bad23111 ⟨le52, le63, he7, ha, hb⟩)
      rcases Nat.eq_or_lt_of_le le53 with ee5 | le54
      · rcases Nat.eq_or_lt_of_le he6 with ee6 | le62
        · rcases Nat.eq_or_lt_of_le he7 with ee7 | le72
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ee5.symm, ee6.symm, ee7.symm⟩)))))))))
          exact False.elim (bad31211 ⟨le53, he6, le72, ha, hb⟩)
        exact False.elim (bad32111 ⟨le53, le62, he7, ha, hb⟩)
      exact False.elim (bad41111 ⟨le54, he6, he7, ha, hb⟩)
    rcases cases with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · have cut : 712 ≤ p := by
        apply Deficient191.V1.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (29768922885 * p) q,
          lt_mul_of_one_lt_right (show 0 < 29768922885 * p by positivity) hq.one_lt⟩
      exact Deficient191.V1.two_primes hp hq cut pq hlt hw
    · have cut : 891 ≤ p := by
        apply Deficient191.V59.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (1756366450215 * p) q,
          lt_mul_of_one_lt_right (show 0 < 1756366450215 * p by positivity) hq.one_lt⟩
      exact Deficient191.V59.two_primes hp hq cut pq hlt hw
    · have cut : 895 ≤ p := by
        apply Deficient191.V3481.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (103625620562685 * p) q,
          lt_mul_of_one_lt_right (show 0 < 103625620562685 * p by positivity) hq.one_lt⟩
      exact Deficient191.V3481.two_primes hp hq cut pq hlt hw
    · have cut : 726 ≤ p := by
        apply Deficient191.V191.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5685864271035 * p) q,
          lt_mul_of_one_lt_right (show 0 < 5685864271035 * p by positivity) hq.one_lt⟩
      exact Deficient191.V191.two_primes hp hq cut pq hlt hw
    · have cut : 726 ≤ p := by
        apply Deficient191.V36481.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (1086000075767685 * p) q,
          lt_mul_of_one_lt_right (show 0 < 1086000075767685 * p by positivity) hq.one_lt⟩
      exact Deficient191.V36481.two_primes hp hq cut pq hlt hw
    · have cut : 913 ≤ p := by
        apply Deficient191.V11269.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (335465991991065 * p) q,
          lt_mul_of_one_lt_right (show 0 < 335465991991065 * p by positivity) hq.one_lt⟩
      exact Deficient191.V11269.two_primes hp hq cut pq hlt hw
    · have cut : 2517 ≤ p := by
        apply Deficient191.V31.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (922836609435 * p) q,
          lt_mul_of_one_lt_right (show 0 < 922836609435 * p by positivity) hq.one_lt⟩
      exact Deficient191.V31.two_primes hp hq cut pq hlt hw
    · have cut : 2702 ≤ p := by
        apply Deficient191.V5921.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (176261792402085 * p) q,
          lt_mul_of_one_lt_right (show 0 < 176261792402085 * p by positivity) hq.one_lt⟩
      have hq' : 2702 ≤ q := cut.trans pq.le
      have lower := Nat.mul_le_mul (Nat.mul_le_mul_left 176261792402085 cut) hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    · have cut : 8703 ≤ p := by
        apply Deficient191.V1829.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (54447359956665 * p) q,
          lt_mul_of_one_lt_right (show 0 < 54447359956665 * p by positivity) hq.one_lt⟩
      have hq' : 8703 ≤ q := cut.trans pq.le
      have lower := Nat.mul_le_mul (Nat.mul_le_mul_left 54447359956665 cut) hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    · have cut : 2741 ≤ p := by
        apply Deficient191.V961.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (28607934892485 * p) q,
          lt_mul_of_one_lt_right (show 0 < 28607934892485 * p by positivity) hq.one_lt⟩
      exact Deficient191.V961.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient191.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient191.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  exact close_case
