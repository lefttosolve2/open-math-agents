import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my proof in PR 272036. Account for the six possible
-- exponent pairs at 67 and 127 separately. An exact remainder
-- certificate treats the possible repeated final prime.

namespace Deficient127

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

namespace V1

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 22477927485 := by
  rw [show 22477927485 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67) := by
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127) := by
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 22477927485, d) = 44920995840 := by
  rw [show 22477927485 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67) (127) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 67 by norm_num),
    sigma_prime (show Nat.Prime 127 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 22477927485 ∧ x ≤ m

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
    (div : d ∣ 22477927485) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 22477927485 ∧ d+30 ≤ total) &&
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
lemma block : covers 7492642495 22430925443 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 100165, 203205, 405015, 591945, 621023, 716565,
    721487, 767715, 791337, 808355, 832485, 880555, 907649, 972439, 978535,
    1122045, 1141881, 1177163, 1318895, 1358265, 1539057, 1659255, 1720469, 1863069,
    1903135, 2101723, 2164461, 2425065, 2544191, 2565095, 2641665, 2722947, 2917317,
    2935605, 3105115, 3429127, 3531489, 3607435, 3718433, 3956685, 4538245, 4862195,
    5011801, 5161407, 5709405, 5885815, 6066917, 6305169, 7632573, 7695285, 8602345,
    9315345, 10287381, 10508615, 10822305, 11155299, 11799437, 12720955, 13614735, 14586585,
    15035403, 17145635, 17657445, 18200751, 18592165, 22366097, 25059005, 25807035, 30334585,
    31525845, 35398311, 38162865, 48339629, 51436905, 55776495, 58997185, 65153413, 67098291,
    75177015, 78869921, 91003755, 111830485, 115271423, 145018887, 176991555, 195460239, 236609763,
    241698145, 325767065, 335491455, 345814269, 394349605, 576357115, 725094435, 977301195, 1183048815,
    1498528499, 1729071345, 4495585497, 7492642495] seed (by decide)

namespace Lucas2804057

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2804057) (b : Bool) : ZMod 2804057 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 2804057) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 2804057) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 2804057) ^ ((2804057 - 1 : ℕ) / 1) = 1 := by
  rw [show (2804057 - 1 : ℕ) / 1 =
        [true, false, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 2804057) ^ ((2804057 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2804057 - 1 : ℕ) / 2 =
        [true, false, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 2804057) ^ ((2804057 - 1 : ℕ) / 269) ≠ 1 := by
  rw [show (2804057 - 1 : ℕ) / 269 =
        [true, false, true, false, false, false, true, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 2804057) ^ ((2804057 - 1 : ℕ) / 1303) ≠ 1 := by
  rw [show (2804057 - 1 : ℕ) / 1303 =
        [true, false, false, false, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2804057 := by
  apply lucas_primality 2804057 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2804057 - 1 = (2^3 * 269 * 1303 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 269 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 1303 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas2804057

namespace Lucas16824343

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 16824343) (b : Bool) : ZMod 16824343 :=
  if b then a * a * 33 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (33 : ZMod 16824343) ^ (l.foldl digit n) =
      l.foldl squareBit ((33 : ZMod 16824343) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (33 : ZMod 16824343) ^ ((16824343 - 1 : ℕ) / 1) = 1 := by
  rw [show (16824343 - 1 : ℕ) / 1 =
        [true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (33 : ZMod 16824343) ^ ((16824343 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (16824343 - 1 : ℕ) / 2 =
        [true, false, false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (33 : ZMod 16824343) ^ ((16824343 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (16824343 - 1 : ℕ) / 3 =
        [true, false, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (33 : ZMod 16824343) ^ ((16824343 - 1 : ℕ) / 2804057) ≠ 1 := by
  rw [show (16824343 - 1 : ℕ) / 2804057 =
        [true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 16824343 := by
  apply lucas_primality 16824343 33
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 16824343 - 1 = (2 * 3 * 2804057 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 2804057 := (Nat.prime_dvd_prime_iff_eq hr Lucas2804057.check).mp h
    subst r
    exact powerCase3

end Lucas16824343

namespace Lucas2243846415655519501

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2243846415655519501) (b : Bool) : ZMod 2243846415655519501 :=
  if b then a * a * 30 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (30 : ZMod 2243846415655519501) ^ (l.foldl digit n) =
      l.foldl squareBit ((30 : ZMod 2243846415655519501) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 1) = 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 1 =
        [true, true, true, true, true, false, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 2 =
        [true, true, true, true, true, false, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 3 =
        [true, false, true, false, false, true, true, false, false, false, false, true, false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, true, false, true, false, false, false, false, true, false, true, true, true, false, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 5 =
        [true, true, false, false, false, true, true, true, false, true, false, false, true, false, true, true, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 7 =
        [true, false, false, false, true, true, true, false, false, true, false, true, true, false, true, false, false, true, false, false, false, false, false, true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, true, true, true, false, true, false, true, true, true, false, true, true, true, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 43) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 43 =
        [true, false, true, true, true, false, false, true, false, true, true, false, false, false, true, true, true, false, true, false, true, true, true, true, false, false, true, true, false, false, false, false, true, true, true, false, true, true, false, false, false, false, true, true, true, true, false, true, false, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 89) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 89 =
        [true, false, true, true, false, false, true, true, false, false, true, false, false, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, false, false, false, true, false, true, true, false, true, true, true, false, false, true, false, true, false, true, true, true, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 3319) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 3319 =
        [true, false, false, true, true, false, false, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase8 :
    (30 : ZMod 2243846415655519501) ^ ((2243846415655519501 - 1 : ℕ) / 16824343) ≠ 1 := by
  rw [show (2243846415655519501 - 1 : ℕ) / 16824343 =
        [true, true, true, true, true, false, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2243846415655519501 := by
  apply lucas_primality 2243846415655519501 30
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2243846415655519501 - 1 = (2^2 * 3 * 5^3 * 7 * 43 * 89 * 3319 * 16824343 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((((h | h) | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 43 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 89 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 3319 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase7
  · have eq : r = 16824343 := (Nat.prime_dvd_prime_iff_eq hr Lucas16824343.check).mp h
    subst r
    exact powerCase8

end Lucas2243846415655519501

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1289 ≤ p) (ord : p ≤ q) (hi : q ≤ 34513644)
    (he : 30 + 34859130 * (p * q) = 44920995840 * (p + q + 1)) : False := by
  have h1 : 1497366528 ≤ 1161971 * p := by linarith only [lo]
  have h2 : 1497366528 ≤ 1161971 * q := by linarith only [lo, ord]
  have eqn : (1161971 * p - 1497366528) * (1161971 * q - 1497366528) =
      2243846415655519501 * 1 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (1161971*p - 1497366528 + 1497366528) * (1161971*q - 1497366528 + 1497366528) =
        1161971*p*(1161971*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 2243846415655519501 ∣ (1161971 * p - 1497366528) * (1161971 * q - 1497366528) :=
    ⟨1, eqn⟩
  have none : ∀ x : ℕ, 1289 ≤ x → x ≤ 34513644 → ¬ 2243846415655519501 ∣ 1161971 * x - 1497366528 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 1161971 * x - 1497366528 < 2243846415655519501 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas2243846415655519501.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1289 ≤ p) (hi : p ≤ 34513644)
    (small : 31 ≤ E) (big : E ≤ 22430925443 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 22477927485) ∧ (∀ i ∈ b, i ∣ 22477927485) := by
  by_cases h : E ≤ 22430925443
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
  have uk : k ≤ 22430925443 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 22430925444 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1289 ≤ p) (lt : p < q) (hi : q ≤ 34513644)
    (small : 31 ≤ E) (big : E ≤ 22477927485 * p + 22430925443 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 22477927485) ∧ (∀ i ∈ b, i ∣ 22477927485) ∧ (∀ i ∈ c, i ∣ 22477927485) := by
  by_cases low : E ≤ 22430925443 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 22477927485 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 22477927485 * p by omega) (by omega)
    refine ⟨a, {22477927485}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 11238963742 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 11238963742 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 22477927485) : p * i ∈ (22477927485 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 22477927485 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1289 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (22477927485 * p * q).properDivisors, d) = 22477927485 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 22477927485) ∧ (∀ i ∈ b, i ∣ 22477927485) ∧ (∀ i ∈ c, i ∣ 22477927485)) :
    Nat.Pseudoperfect (22477927485 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (22477927485 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 22477927485 < 22477927485 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 22477927485 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (22477927485 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1289 ≤ p) (lt : p < q)
    (bound : 22477927485 * p * q < 10 ^ 21) : ¬ Nat.Weird (22477927485 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (22477927485 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (22477927485 * p * q).divisors, d) = 44920995840 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 22477927485 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 22477927485 * p * q < ∑ d ∈ (22477927485 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 34859130 * (p * q) = 44920995840 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1289 * p + 1289 * q ≤ p * q + 1289 * 1289 := by
    nlinarith only [lo, show 1289 ≤ q from lo.trans lt.le]
  have hi : q ≤ 34513644 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 22477927485 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 22477927485 * p + 22430925443 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 1161971*(p*q)) (v := 1497366528*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (22477927485 * p)) : 1289 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V67

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 1506021141495 := by
  rw [show 1506021141495 = 3 * 5 * 13 * 19 * 23 * 31 * 67^2 * 127 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67^2) := by
    apply Nat.Coprime.pow_right
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127) := by
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1506021141495, d) = 3010367324160 := by
  have h67 : (∑ d ∈ ((67 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (67 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1506021141495 = 3 * 5 * 13 * 19 * 23 * 31 * 67^2 * 127 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67^2) (127) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67^2) by decide).sum_divisors_mul,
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
    h67,
    sigma_prime (show Nat.Prime 127 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1506021141495 ∧ x ≤ m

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
    (div : d ∣ 1506021141495) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1506021141495 ∧ d+30 ≤ total) &&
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
lemma block : covers 502007047165 1503190957592 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 103247, 203205, 405015, 808355, 1548705, 3105115,
    6066917, 11799437, 22366097, 41608541, 53019579, 54159785, 55776495, 58997185, 60812483,
    65153413, 65561845, 67098291, 75177015, 76506027, 78869921, 88365965, 91003755, 103116819,
    111170085, 111830485, 115271423, 124825623, 127510045, 140815441, 145018887, 162479355, 170460797,
    171861365, 176991555, 182437449, 195460239, 196685535, 208042705, 229751509, 236609763, 241698145,
    249135011, 265097895, 304062415, 325767065, 335491455, 335790667, 345814269, 382530135, 394349605,
    406483439, 422446323, 511382391, 515584095, 576357115, 624128115, 689254527, 704077205, 725094435,
    747405033, 790562279, 852303985, 912187245, 977301195, 1007372001, 1148757545, 1183048815, 1219450317,
    1245675055, 1498528499, 1678953335, 1729071345, 2032417195, 2112231615, 2371686837, 2556911955, 3238755143,
    3446272635, 3737025165, 3952811395, 4365278671, 4495585497, 5036860005, 5284284707, 6097251585, 7492642495,
    7723185341, 9716265429, 11858434185, 13095836013, 15852854121, 16193775715, 21826393355, 22477927485, 23169556023,
    26421423535, 38615926705, 48581327145, 65479180065, 79264270605, 100401409433, 115847780115, 301204228299, 502007047165] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1798 ≤ p) (hi : p ≤ 369299)
    (small : 31 ≤ E) (big : E ≤ 1503190957592 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1506021141495) ∧ (∀ i ∈ b, i ∣ 1506021141495) := by
  by_cases h : E ≤ 1503190957592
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
  have uk : k ≤ 1503190957592 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1503190957593 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1798 ≤ p) (lt : p < q) (hi : q ≤ 369299)
    (small : 31 ≤ E) (big : E ≤ 1506021141495 * p + 1503190957592 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1506021141495) ∧ (∀ i ∈ b, i ∣ 1506021141495) ∧ (∀ i ∈ c, i ∣ 1506021141495) := by
  by_cases low : E ≤ 1503190957592 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1506021141495 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1506021141495 * p by omega) (by omega)
    refine ⟨a, {1506021141495}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 753010570747 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 753010570747 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1506021141495) : p * i ∈ (1506021141495 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1506021141495 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1798 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1506021141495 * p * q).properDivisors, d) = 1506021141495 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1506021141495) ∧ (∀ i ∈ b, i ∣ 1506021141495) ∧ (∀ i ∈ c, i ∣ 1506021141495)) :
    Nat.Pseudoperfect (1506021141495 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1506021141495 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1506021141495 < 1506021141495 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1506021141495 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1506021141495 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1798 ≤ p) (lt : p < q)
    (bound : 1506021141495 * p * q < 10 ^ 21) : ¬ Nat.Weird (1506021141495 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1506021141495 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1506021141495 * p * q).divisors, d) = 3010367324160 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1506021141495 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1506021141495 * p * q < ∑ d ∈ (1506021141495 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 1674958830 * (p * q) = 3010367324160 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1798 * p + 1798 * q ≤ p * q + 1798 * 1798 := by
    nlinarith only [lo, show 1798 ≤ q from lo.trans lt.le]
  have hi : q ≤ 369299 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1506021141495 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1506021141495 * p + 1503190957592 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 930*u = 930*v) : 31 ≤ e := by omega
    exact div (u := 1801031*(p*q)) (v := 3236954112*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (1506021141495 * p)) : 1798 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V67

namespace V127

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 2854696790595 := by
  rw [show 2854696790595 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67) := by
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127^2) := by
    apply Nat.Coprime.pow_right
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 2854696790595, d) = 5705317416960 := by
  have h127 : (∑ d ∈ ((127 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (127 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 2854696790595 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67) (127^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 67 by norm_num),
    h127]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 2854696790595 ∧ x ≤ m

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
    (div : d ∣ 2854696790595) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 2854696790595 ∧ d+30 ≤ total) &&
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
lemma block : covers 951565596865 2849368922488 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 100165, 203205, 405015, 808355, 1539057, 3145155,
    6305169, 11951589, 24112855, 48339629, 59757945, 61596651, 65153413, 67098291, 70241795,
    72338565, 74564367, 75177015, 78869921, 91003755, 91628849, 97499805, 100499799, 102661085,
    105725595, 111830485, 115271423, 123499753, 124273945, 142499715, 145018887, 149499701, 167499665,
    172499655, 176991555, 195460239, 210725385, 218499563, 236609763, 241698145, 266918821, 274886547,
    307983255, 323112257, 325767065, 335491455, 345814269, 370499259, 372821835, 394349605, 435499129,
    448499103, 458144245, 472240991, 502498995, 576357115, 617498765, 636498727, 655498689, 725094435,
    747498505, 770498459, 800756463, 969336771, 977301195, 1092497815, 1183048815, 1306497387, 1334594105,
    1374432735, 1416722973, 1498528499, 1615561285, 1729071345, 1852496295, 1909496181, 2177495645, 2242495515,
    2311495377, 2361204955, 2840494319, 3182493635, 3277493445, 3852492295, 4003782315, 4495585497, 4846683855,
    6139132883, 6532486935, 7083614865, 7492642495, 8274483451, 8521482957, 9547480905, 10016479967, 11557476885,
    14202471595, 14639470721, 18417398649, 22477927485, 24823450353, 30049439901, 30695664415, 41372417255, 42607414785,
    43918412163, 50082399835, 73197353605, 92086993245, 124117251765, 150247199505, 190313119373, 219592060815, 570939358119,
    951565596865] seed (by decide)

namespace Lucas370120767617

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 370120767617) (b : Bool) : ZMod 370120767617 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 370120767617) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 370120767617) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 370120767617) ^ ((370120767617 - 1 : ℕ) / 1) = 1 := by
  rw [show (370120767617 - 1 : ℕ) / 1 =
        [true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, true, true, true, false, true, false, true, false, true, false, true, true, true, false, false, false, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 370120767617) ^ ((370120767617 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (370120767617 - 1 : ℕ) / 2 =
        [true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, true, true, true, false, true, false, true, false, true, false, true, true, true, false, false, false, true, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 370120767617) ^ ((370120767617 - 1 : ℕ) / 43) ≠ 1 := by
  rw [show (370120767617 - 1 : ℕ) / 43 =
        [true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 370120767617) ^ ((370120767617 - 1 : ℕ) / 3821) ≠ 1 := by
  rw [show (370120767617 - 1 : ℕ) / 3821 =
        [true, false, true, true, true, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 370120767617) ^ ((370120767617 - 1 : ℕ) / 17599) ≠ 1 := by
  rw [show (370120767617 - 1 : ℕ) / 17599 =
        [true, false, true, false, false, false, false, false, false, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 370120767617 := by
  apply lucas_primality 370120767617 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 370120767617 - 1 = (2^7 * 43 * 3821 * 17599 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 43 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 3821 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 17599 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas370120767617

namespace Lucas863861871618079

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 863861871618079) (b : Bool) : ZMod 863861871618079 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 863861871618079) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 863861871618079) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 863861871618079) ^ ((863861871618079 - 1 : ℕ) / 1) = 1 := by
  rw [show (863861871618079 - 1 : ℕ) / 1 =
        [true, true, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 863861871618079) ^ ((863861871618079 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (863861871618079 - 1 : ℕ) / 2 =
        [true, true, false, false, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 863861871618079) ^ ((863861871618079 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (863861871618079 - 1 : ℕ) / 3 =
        [true, false, false, false, false, false, true, false, true, true, true, true, false, false, true, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 863861871618079) ^ ((863861871618079 - 1 : ℕ) / 389) ≠ 1 := by
  rw [show (863861871618079 - 1 : ℕ) / 389 =
        [true, false, false, false, false, false, false, true, false, true, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 863861871618079) ^ ((863861871618079 - 1 : ℕ) / 370120767617) ≠ 1 := by
  rw [show (863861871618079 - 1 : ℕ) / 370120767617 =
        [true, false, false, true, false, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 863861871618079 := by
  apply lucas_primality 863861871618079 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 863861871618079 - 1 = (2 * 3 * 389 * 370120767617 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 389 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 370120767617 := (Nat.prime_dvd_prime_iff_eq hr Lucas370120767617.check).mp h
    subst r
    exact powerCase4

end Lucas863861871618079

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1400 ≤ p) (ord : p ≤ q) (hi : q ≤ 250214)
    (he : 30 + 4076164230 * (p * q) = 5705317416960 * (p + q + 1)) : False := by
  have h1 : 190177247232 ≤ 135872141 * p := by linarith only [lo]
  have h2 : 190177247232 ≤ 135872141 * q := by linarith only [lo, ord]
  have eqn : (135872141 * p - 190177247232) * (135872141 * q - 190177247232) =
      863861871618079 * 41897005 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (135872141*p - 190177247232 + 190177247232) * (135872141*q - 190177247232 + 190177247232) =
        135872141*p*(135872141*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 863861871618079 ∣ (135872141 * p - 190177247232) * (135872141 * q - 190177247232) :=
    ⟨41897005, eqn⟩
  have none : ∀ x : ℕ, 1400 ≤ x → x ≤ 250214 → ¬ 863861871618079 ∣ 135872141 * x - 190177247232 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 135872141 * x - 190177247232 < 863861871618079 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas863861871618079.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1400 ≤ p) (hi : p ≤ 250214)
    (small : 31 ≤ E) (big : E ≤ 2849368922488 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 2854696790595) ∧ (∀ i ∈ b, i ∣ 2854696790595) := by
  by_cases h : E ≤ 2849368922488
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
  have uk : k ≤ 2849368922488 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 2849368922489 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1400 ≤ p) (lt : p < q) (hi : q ≤ 250214)
    (small : 31 ≤ E) (big : E ≤ 2854696790595 * p + 2849368922488 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 2854696790595) ∧ (∀ i ∈ b, i ∣ 2854696790595) ∧ (∀ i ∈ c, i ∣ 2854696790595) := by
  by_cases low : E ≤ 2849368922488 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 2854696790595 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 2854696790595 * p by omega) (by omega)
    refine ⟨a, {2854696790595}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 1427348395297 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 1427348395297 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 2854696790595) : p * i ∈ (2854696790595 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 2854696790595 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1400 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (2854696790595 * p * q).properDivisors, d) = 2854696790595 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 2854696790595) ∧ (∀ i ∈ b, i ∣ 2854696790595) ∧ (∀ i ∈ c, i ∣ 2854696790595)) :
    Nat.Pseudoperfect (2854696790595 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (2854696790595 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 2854696790595 < 2854696790595 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 2854696790595 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (2854696790595 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1400 ≤ p) (lt : p < q)
    (bound : 2854696790595 * p * q < 10 ^ 21) : ¬ Nat.Weird (2854696790595 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (2854696790595 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (2854696790595 * p * q).divisors, d) = 5705317416960 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 2854696790595 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 2854696790595 * p * q < ∑ d ∈ (2854696790595 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 4076164230 * (p * q) = 5705317416960 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1400 * p + 1400 * q ≤ p * q + 1400 * 1400 := by
    nlinarith only [lo, show 1400 ≤ q from lo.trans lt.le]
  have hi : q ≤ 250214 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2854696790595 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 2854696790595 * p + 2849368922488 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 135872141*(p*q)) (v := 190177247232*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (2854696790595 * p)) : 1400 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V127

namespace V4489

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 100903416480165 := by
  rw [show 100903416480165 = 3 * 5 * 13 * 19 * 23 * 31 * 67^3 * 127 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67^3) := by
    apply Nat.Coprime.pow_right
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127) := by
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 100903416480165, d) = 201695271321600 := by
  have h67 : (∑ d ∈ ((67 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (67 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 100903416480165 = 3 * 5 * 13 * 19 * 23 * 31 * 67^3 * 127 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67^3) (127) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67^3) by decide).sum_divisors_mul,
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
    h67,
    sigma_prime (show Nat.Prime 127 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 100903416480165 ∧ x ≤ m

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
    (div : d ∣ 100903416480165) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 100903416480165 ∧ d+30 ≤ total) &&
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
lemma block : covers 33634472160055 100783823494886 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 103247, 203205, 405015, 808355, 1548705, 3105115,
    6066917, 11799437, 22366097, 41608541, 85717455, 171861365, 325767065, 335491455, 335790667,
    345814269, 363622467, 371442305, 382530135, 394300293, 394349605, 406483439, 422446323, 449640685,
    496559713, 511382391, 515584095, 531448221, 572953515, 576357115, 606037445, 624128115, 643332057,
    657167155, 689254527, 704077205, 725094435, 725741119, 747405033, 790562279, 852303985, 878528723,
    885747035, 912187245, 977301195, 1007372001, 1072220095, 1114326915, 1148757545, 1183048815, 1184103931,
    1219450317, 1245675055, 1348922055, 1489679139, 1498528499, 1678953335, 1708634603, 1729071345, 1818112335,
    1971501465, 2032417195, 2112231615, 2177223357, 2302942291, 2371686837, 2482798565, 2556911955, 2635586169,
    2657241105, 2787772247, 3216660285, 3238755143, 3446272635, 3552311793, 3628705595, 3737025165, 3952811395,
    4074436361, 4365278671, 4392643615, 4495585497, 5036860005, 5125903809, 5284284707, 5920519655, 6097251585,
    6908826873, 7448395695, 7492642495, 7723185341, 8363316741, 8543173015, 9434634547, 9716265429, 10886116785,
    11420873399, 11514711455, 11858434185, 12223309083, 13095836013, 13177930845, 13938861235, 15393351103, 15852854121,
    16193775715, 16692045737, 17761558965, 20372181805, 21826393355, 22477927485, 22497974689, 23169556023, 25629519045,
    26421423535, 27234390413, 28303903641, 34262620197, 34544134365, 38615926705, 41816583705, 46180053309, 47173172735,
    48581327145, 50076137211, 52967672693, 57104366995, 61116545415, 65479180065, 67493924067, 76966755515, 79264270605,
    81703171239, 83460228685, 100401409433, 112489873445, 115847780115, 136171952065, 141519518205, 158903018079, 171313100985,
    216996594581, 230900266545, 250380686055, 264838363465, 292473670957, 301204228299, 337469620335, 354047075369, 408515856195,
    502007047165, 517453417847, 650989783743, 794515090395, 877421012871, 1062141226107, 1084982972905, 1462368354785, 1506021141495,
    1552360253541, 1770235376845, 2587267089235, 3254948918715, 4387105064355, 5310706130535, 6726894432011, 7761801267705, 20180683296033,
    33634472160055] seed (by decide)

namespace Lucas348417053

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 348417053) (b : Bool) : ZMod 348417053 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 348417053) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 348417053) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 348417053) ^ ((348417053 - 1 : ℕ) / 1) = 1 := by
  rw [show (348417053 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, true, false, false, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 348417053) ^ ((348417053 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (348417053 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, true, false, false, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 348417053) ^ ((348417053 - 1 : ℕ) / 4703) ≠ 1 := by
  rw [show (348417053 - 1 : ℕ) / 4703 =
        [true, false, false, true, false, false, false, false, true, false, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 348417053) ^ ((348417053 - 1 : ℕ) / 18521) ≠ 1 := by
  rw [show (348417053 - 1 : ℕ) / 18521 =
        [true, false, false, true, false, false, true, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 348417053 := by
  apply lucas_primality 348417053 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 348417053 - 1 = (2^2 * 4703 * 18521 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 4703 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 18521 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas348417053

namespace Lucas24172150322754656293499

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 24172150322754656293499) (b : Bool) : ZMod 24172150322754656293499 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 24172150322754656293499) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 24172150322754656293499) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 1) = 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 1 =
        [true, false, true, false, false, false, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 2 =
        [true, false, true, false, false, false, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 7 =
        [true, false, true, true, true, false, true, true, false, false, true, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 5189) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 5189 =
        [true, false, false, false, false, false, false, true, false, true, false, false, true, false, true, true, true, false, false, false, false, true, true, true, true, false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, true, false, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 7901) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 7901 =
        [true, false, true, false, true, false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, false, true, true, true, false, true, true, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 120871) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 120871 =
        [true, false, true, true, false, false, false, true, true, false, false, true, true, true, true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, false, false, true, true, false, true, true, true, true, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 24172150322754656293499) ^ ((24172150322754656293499 - 1 : ℕ) / 348417053) ≠ 1 := by
  rw [show (24172150322754656293499 - 1 : ℕ) / 348417053 =
        [true, true, true, true, true, true, false, false, false, true, true, false, false, true, false, false, false, true, true, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, false, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 24172150322754656293499 := by
  apply lucas_primality 24172150322754656293499 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 24172150322754656293499 - 1 = (2 * 7 * 5189 * 7901 * 120871 * 348417053 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5189 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 7901 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 120871 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 348417053 := (Nat.prime_dvd_prime_iff_eq hr Lucas348417053.check).mp h
    subst r
    exact powerCase6

end Lucas24172150322754656293499

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1808 ≤ p) (ord : p ≤ q) (hi : q ≤ 5481)
    (he : 30 + 111561638730 * (p * q) = 201695271321600 * (p + q + 1)) : False := by
  have h1 : 6723175710720 ≤ 3718721291 * p := by linarith only [lo]
  have h2 : 6723175710720 ≤ 3718721291 * q := by linarith only [lo, ord]
  have eqn : (3718721291 * p - 6723175710720) * (3718721291 * q - 6723175710720) =
      24172150322754656293499 * 1871 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (3718721291*p - 6723175710720 + 6723175710720) * (3718721291*q - 6723175710720 + 6723175710720) =
        3718721291*p*(3718721291*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 24172150322754656293499 ∣ (3718721291 * p - 6723175710720) * (3718721291 * q - 6723175710720) :=
    ⟨1871, eqn⟩
  have none : ∀ x : ℕ, 1808 ≤ x → x ≤ 5481 → ¬ 24172150322754656293499 ∣ 3718721291 * x - 6723175710720 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 3718721291 * x - 6723175710720 < 24172150322754656293499 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas24172150322754656293499.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1808 ≤ p) (hi : p ≤ 5481)
    (small : 31 ≤ E) (big : E ≤ 100783823494886 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 100903416480165) ∧ (∀ i ∈ b, i ∣ 100903416480165) := by
  by_cases h : E ≤ 100783823494886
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
  have uk : k ≤ 100783823494886 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 100783823494887 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1808 ≤ p) (lt : p < q) (hi : q ≤ 5481)
    (small : 31 ≤ E) (big : E ≤ 100903416480165 * p + 100783823494886 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 100903416480165) ∧ (∀ i ∈ b, i ∣ 100903416480165) ∧ (∀ i ∈ c, i ∣ 100903416480165) := by
  by_cases low : E ≤ 100783823494886 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 100903416480165 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 100903416480165 * p by omega) (by omega)
    refine ⟨a, {100903416480165}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 50451708240082 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 50451708240082 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 100903416480165) : p * i ∈ (100903416480165 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 100903416480165 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1808 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (100903416480165 * p * q).properDivisors, d) = 100903416480165 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 100903416480165) ∧ (∀ i ∈ b, i ∣ 100903416480165) ∧ (∀ i ∈ c, i ∣ 100903416480165)) :
    Nat.Pseudoperfect (100903416480165 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (100903416480165 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 100903416480165 < 100903416480165 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 100903416480165 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (100903416480165 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1808 ≤ p) (lt : p < q)
    (bound : 100903416480165 * p * q < 10 ^ 21) : ¬ Nat.Weird (100903416480165 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (100903416480165 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (100903416480165 * p * q).divisors, d) = 201695271321600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 100903416480165 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 100903416480165 * p * q < ∑ d ∈ (100903416480165 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 111561638730 * (p * q) = 201695271321600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1808 * p + 1808 * q ≤ p * q + 1808 * 1808 := by
    nlinarith only [lo, show 1808 ≤ q from lo.trans lt.le]
  have hi : q ≤ 5481 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 100903416480165 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 100903416480165 * p + 100783823494886 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 3718721291*(p*q)) (v := 6723175710720*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (100903416480165 * p)) : 1808 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V4489

namespace V8509

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 191264684969865 := by
  rw [show 191264684969865 = 3 * 5 * 13 * 19 * 23 * 31 * 67^2 * 127^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67^2) := by
    apply Nat.Coprime.pow_right
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127^2) := by
    apply Nat.Coprime.pow_right
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 191264684969865, d) = 382340168663040 := by
  have h67 : (∑ d ∈ ((67 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (67 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h127 : (∑ d ∈ ((127 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (127 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 191264684969865 = 3 * 5 * 13 * 19 * 23 * 31 * 67^2 * 127^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67^2) (127^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67^2) by decide).sum_divisors_mul,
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
    h67,
    h127]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 191264684969865 ∧ x ≤ m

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
    (div : d ∣ 191264684969865) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 191264684969865 ∧ d+30 ≤ total) &&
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
lemma block : covers 63754894989955 191040000212747 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 103247, 203205, 405015, 808355, 1548705, 3145155,
    6305169, 11951589, 24112855, 48339629, 91628849, 182437449, 370499259, 725094435, 1219450317,
    1245675055, 1306497387, 1334594105, 1374432735, 1375658539, 1416722973, 1498528499, 1615561285, 1665270863,
    1678953335, 1729071345, 1852496295, 1909496181, 2032417195, 2112231615, 2177495645, 2242495515, 2244495511,
    2311495377, 2361204955, 2371686837, 2556911955, 2823720159, 2840494319, 3182493635, 3238755143, 3277493445,
    3446272635, 3737025165, 3852492295, 3952811395, 4003782315, 4126975617, 4365278671, 4495585497, 4706200265,
    4846683855, 4995812589, 5036860005, 5284284707, 6097251585, 6139132883, 6532486935, 6733486533, 6878292695,
    7083614865, 7492642495, 7723185341, 8274483451, 8326354315, 8521482957, 9547480905, 9716265429, 10016479967,
    11222477555, 11557476885, 11858434185, 13095836013, 14118600795, 14202471595, 14639470721, 15852854121, 16193775715,
    17883561007, 18417398649, 20634878085, 21648521219, 21826393355, 22477927485, 23169556023, 24823450353, 24979062945,
    26421423535, 29178441643, 30049439901, 30695664415, 31640146397, 33667432665, 38615926705, 41372417255, 42607414785,
    42645414709, 43918412163, 48581327145, 50082399835, 51623396753, 53650683021, 64945563657, 65479180065, 73197353605,
    79264270605, 87535324929, 89417805035, 92086993245, 94920439191, 100401409433, 108242606095, 115847780115, 124117251765,
    127936244127, 145892208215, 150247199505, 154870190259, 158200731985, 190313119373, 213227073545, 219592060815, 258116983765,
    268253415105, 301204228299, 324727818285, 411321903161, 437676624645, 474602195955, 502007047165, 554390391217, 570939358119,
    639681220635, 671104157789, 774350951295, 951565596865, 980844538307, 1233965709483, 1506021141495, 1663171173651, 2013312473367,
    2056609515805, 2771951956085, 2854696790595, 2942533614921, 3355520788945, 4904222691535, 6169828547415, 8315855868255, 10066562366835,
    12750978997991, 14712668074605, 38252936993973, 63754894989955] seed (by decide)

lemma pieces {p E : ℕ} (lo : 2021 ≤ p) (hi : p ≤ 2587)
    (small : 31 ≤ E) (big : E ≤ 191040000212747 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 191264684969865) ∧ (∀ i ∈ b, i ∣ 191264684969865) := by
  by_cases h : E ≤ 191040000212747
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
  have uk : k ≤ 191040000212747 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 191040000212748 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2021 ≤ p) (lt : p < q) (hi : q ≤ 2587)
    (small : 31 ≤ E) (big : E ≤ 191264684969865 * p + 191040000212747 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 191264684969865) ∧ (∀ i ∈ b, i ∣ 191264684969865) ∧ (∀ i ∈ c, i ∣ 191264684969865) := by
  by_cases low : E ≤ 191040000212747 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 191264684969865 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 191264684969865 * p by omega) (by omega)
    refine ⟨a, {191264684969865}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 95632342484932 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 95632342484932 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 191264684969865) : p * i ∈ (191264684969865 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 191264684969865 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2021 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (191264684969865 * p * q).properDivisors, d) = 191264684969865 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 191264684969865) ∧ (∀ i ∈ b, i ∣ 191264684969865) ∧ (∀ i ∈ c, i ∣ 191264684969865)) :
    Nat.Pseudoperfect (191264684969865 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (191264684969865 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 191264684969865 < 191264684969865 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 191264684969865 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (191264684969865 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2021 ≤ p) (lt : p < q)
    (bound : 191264684969865 * p * q < 10 ^ 21) : ¬ Nat.Weird (191264684969865 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (191264684969865 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (191264684969865 * p * q).divisors, d) = 382340168663040 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 191264684969865 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 191264684969865 * p * q < ∑ d ∈ (191264684969865 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 189201276690 * (p * q) = 382340168663040 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2021 * p + 2021 * q ≤ p * q + 2021 * 2021 := by
    nlinarith only [lo, show 2021 ≤ q from lo.trans lt.le]
  have hi : q ≤ 2587 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 191264684969865 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 191264684969865 * p + 191040000212747 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 930*u = 930*v) : 31 ≤ e := by omega
    exact div (u := 203442233*(p*q)) (v := 411118460928*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (191264684969865 * p)) : 2021 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V8509

namespace V16129

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) :
    p.Coprime 362546492405565 := by
  rw [show 362546492405565 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127^3 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 127 → p.Coprime k := by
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
  have c6 : p.Coprime (67) := by
    exact h 67 (by decide) (by decide)
  have c7 : p.Coprime (127^3) := by
    apply Nat.Coprime.pow_right
    exact h 127 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 362546492405565, d) = 724575662899200 := by
  have h127 : (∑ d ∈ ((127 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (127 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 362546492405565 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127^3 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 67) (127^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (67) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 67 by norm_num),
    h127]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 362546492405565 ∧ x ≤ m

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
    (div : d ∣ 362546492405565) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 362546492405565 ∧ d+30 ≤ total) &&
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
lemma block : covers 120848830801855 361844718362408 :=
  follow [
    39, 69, 127, 247, 465, 897, 1767, 3565, 6555,
    13547, 27001, 51181, 100165, 203205, 405015, 808355, 1539057, 3145155,
    6305169, 11951589, 24112855, 48339629, 91628849, 176991555, 345814269, 706692135, 1416722973,
    2685430113, 5352424779, 8521482957, 8920707965, 9186997755, 9469674609, 9547480905, 10016479967, 11557476885,
    11636863823, 12382475235, 12763474473, 13037957795, 13427150565, 14202471595, 14639470721, 15684468631, 15782791015,
    18097463805, 18417398649, 18986462027, 21272457455, 21907456185, 22477927485, 24823450353, 26762123895, 27749444501,
    30049439901, 30695664415, 33898690267, 34910591469, 39113873385, 41035256639, 41372417255, 42607414785, 43918412163,
    47053405893, 47348373045, 50082399835, 55308389383, 56959386081, 58184319115, 59974605857, 63817372365, 73197353605,
    78422343155, 80835338329, 83248333503, 92086993245, 94932310135, 97853304293, 101696070801, 123105769917, 124117251765,
    138747222505, 150247199505, 165925168149, 169493451335, 174552957345, 179923817571, 190313119373, 205176283195, 219592060815,
    235267029465, 242506014987, 276541946915, 284796930405, 293559912879, 299873029285, 360742778513, 404176691645, 416241667515,
    489266521465, 508480354005, 570939358119, 615528849585, 779669876141, 829625840745, 899619087855, 951565596865, 1050859398277,
    1082228335539, 1212530074935, 1272092955809, 1467799564395, 1803713892565, 1859212781567, 2339009628423, 2854696790595, 3152578194831,
    3816278867427, 3898349380705, 5254296991385, 5411141677695, 5577638344701, 6360464779045, 9296063907835, 11695048142115, 15762890974155,
    19081394337135, 24169766160371, 27888191723505, 72509298481113, 120848830801855] seed (by decide)

namespace Lucas662771251

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 662771251) (b : Bool) : ZMod 662771251 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 662771251) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 662771251) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 662771251) ^ ((662771251 - 1 : ℕ) / 1) = 1 := by
  rw [show (662771251 - 1 : ℕ) / 1 =
        [true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 662771251) ^ ((662771251 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (662771251 - 1 : ℕ) / 2 =
        [true, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 662771251) ^ ((662771251 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (662771251 - 1 : ℕ) / 3 =
        [true, true, false, true, false, false, true, false, true, false, true, true, false, false, false, false, false, true, true, true, false, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 662771251) ^ ((662771251 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (662771251 - 1 : ℕ) / 5 =
        [true, true, true, true, true, true, false, false, true, true, false, true, false, false, true, true, true, true, false, false, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 662771251) ^ ((662771251 - 1 : ℕ) / 58913) ≠ 1 := by
  rw [show (662771251 - 1 : ℕ) / 58913 =
        [true, false, true, false, true, true, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 662771251 := by
  apply lucas_primality 662771251 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 662771251 - 1 = (2 * 3^2 * 5^4 * 58913 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 58913 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas662771251

namespace Lucas169974019208814286159

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 169974019208814286159) (b : Bool) : ZMod 169974019208814286159 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 169974019208814286159) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 169974019208814286159) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 1) = 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 1 =
        [true, false, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 2 =
        [true, false, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 3 =
        [true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, true, false, true, false, true, true, false, false, true, false, true, false, false, false, true, false, true, true, true, true, false, false, false, false, true, true, true, false, true, true, true, false, true, true, false, false, false, true, true, true, false, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 7 =
        [true, false, true, false, true, false, false, false, false, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 11 =
        [true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, true, false, false, true, false, true, true, true, true, false, false, false, true, false, true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 61) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 61 =
        [true, false, false, true, true, false, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 317) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 317 =
        [true, true, true, false, true, true, true, false, false, false, false, true, true, true, true, false, false, true, true, false, false, false, true, true, false, false, false, true, true, true, true, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, true, true, false, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 1367) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 1367 =
        [true, true, false, true, true, true, false, false, true, true, false, true, true, true, true, true, true, false, true, true, false, false, true, false, true, false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase8 :
    (3 : ZMod 169974019208814286159) ^ ((169974019208814286159 - 1 : ℕ) / 662771251) ≠ 1 := by
  rw [show (169974019208814286159 - 1 : ℕ) / 662771251 =
        [true, true, true, false, true, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, true, false, false, false, true, true, true, false, true, true, false, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 169974019208814286159 := by
  apply lucas_primality 169974019208814286159 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 169974019208814286159 - 1 = (2 * 3^2 * 7^2 * 11 * 61 * 317 * 1367 * 662771251 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((((h | h) | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 61 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 317 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 1367 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase7
  · have eq : r = 662771251 := (Nat.prime_dvd_prime_iff_eq hr Lucas662771251.check).mp h
    subst r
    exact powerCase8

end Lucas169974019208814286159

namespace Lucas2039688230505771433909

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2039688230505771433909) (b : Bool) : ZMod 2039688230505771433909 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2039688230505771433909) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2039688230505771433909) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2039688230505771433909) ^ ((2039688230505771433909 - 1 : ℕ) / 1) = 1 := by
  rw [show (2039688230505771433909 - 1 : ℕ) / 1 =
        [true, true, false, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, false, false, true, true, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2039688230505771433909) ^ ((2039688230505771433909 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2039688230505771433909 - 1 : ℕ) / 2 =
        [true, true, false, true, true, true, false, true, false, false, true, false, false, true, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false, false, false, false, true, true, false, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2039688230505771433909) ^ ((2039688230505771433909 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (2039688230505771433909 - 1 : ℕ) / 3 =
        [true, false, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, true, false, true, true, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2039688230505771433909) ^ ((2039688230505771433909 - 1 : ℕ) / 169974019208814286159) ≠ 1 := by
  rw [show (2039688230505771433909 - 1 : ℕ) / 169974019208814286159 =
        [true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2039688230505771433909 := by
  apply lucas_primality 2039688230505771433909 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2039688230505771433909 - 1 = (2^2 * 3 * 169974019208814286159 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 169974019208814286159 := (Nat.prime_dvd_prime_iff_eq hr Lucas169974019208814286159.check).mp h
    subst r
    exact powerCase3

end Lucas2039688230505771433909

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1401 ≤ p) (ord : p ≤ q) (hi : q ≤ 1968)
    (he : 30 + 517321911930 * (p * q) = 724575662899200 * (p + q + 1)) : False := by
  have h1 : 24152522096640 ≤ 17244063731 * p := by linarith only [lo]
  have h2 : 24152522096640 ≤ 17244063731 * q := by linarith only [lo, ord]
  have eqn : (17244063731 * p - 24152522096640) * (17244063731 * q - 24152522096640) =
      2039688230505771433909 * 286201 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (17244063731*p - 24152522096640 + 24152522096640) * (17244063731*q - 24152522096640 + 24152522096640) =
        17244063731*p*(17244063731*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 2039688230505771433909 ∣ (17244063731 * p - 24152522096640) * (17244063731 * q - 24152522096640) :=
    ⟨286201, eqn⟩
  have none : ∀ x : ℕ, 1401 ≤ x → x ≤ 1968 → ¬ 2039688230505771433909 ∣ 17244063731 * x - 24152522096640 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 17244063731 * x - 24152522096640 < 2039688230505771433909 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas2039688230505771433909.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1401 ≤ p) (hi : p ≤ 1968)
    (small : 31 ≤ E) (big : E ≤ 361844718362408 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 362546492405565) ∧ (∀ i ∈ b, i ∣ 362546492405565) := by
  by_cases h : E ≤ 361844718362408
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
  have uk : k ≤ 361844718362408 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 361844718362409 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1401 ≤ p) (lt : p < q) (hi : q ≤ 1968)
    (small : 31 ≤ E) (big : E ≤ 362546492405565 * p + 361844718362408 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 362546492405565) ∧ (∀ i ∈ b, i ∣ 362546492405565) ∧ (∀ i ∈ c, i ∣ 362546492405565) := by
  by_cases low : E ≤ 361844718362408 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 362546492405565 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 362546492405565 * p by omega) (by omega)
    refine ⟨a, {362546492405565}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 181273246202782 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 181273246202782 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 362546492405565) : p * i ∈ (362546492405565 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 362546492405565 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1401 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (362546492405565 * p * q).properDivisors, d) = 362546492405565 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 362546492405565) ∧ (∀ i ∈ b, i ∣ 362546492405565) ∧ (∀ i ∈ c, i ∣ 362546492405565)) :
    Nat.Pseudoperfect (362546492405565 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (362546492405565 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 362546492405565 < 362546492405565 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 362546492405565 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (362546492405565 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1401 ≤ p) (lt : p < q)
    (bound : 362546492405565 * p * q < 10 ^ 21) : ¬ Nat.Weird (362546492405565 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (362546492405565 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (362546492405565 * p * q).divisors, d) = 724575662899200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 362546492405565 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 362546492405565 * p * q < ∑ d ∈ (362546492405565 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 517321911930 * (p * q) = 724575662899200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1401 * p + 1401 * q ≤ p * q + 1401 * 1401 := by
    nlinarith only [lo, show 1401 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1968 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 362546492405565 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 362546492405565 * p + 361844718362408 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 17244063731*(p*q)) (v := 24152522096640*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p)
    (hd : Nat.Deficient (362546492405565 * p)) : 1401 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V16129

-- A repeated tail factor r satisfies 1289 ≤ r ≤ 5874.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 44920995840 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*22477927485*r^2 - num r ∣ num r - 30)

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
lemma remainder {r : ℕ} (lo : 1289 ≤ r) (hi : r ≤ 5874) : test r = true := by
  by_cases h0 : r < 1539
  · exact checked (a := 1289) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1789
  · exact checked (a := 1539) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 2039
  · exact checked (a := 1789) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 2289
  · exact checked (a := 2039) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 2539
  · exact checked (a := 2289) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2789
  · exact checked (a := 2539) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 3039
  · exact checked (a := 2789) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 3289
  · exact checked (a := 3039) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 3539
  · exact checked (a := 3289) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3789
  · exact checked (a := 3539) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 4039
  · exact checked (a := 3789) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 4289
  · exact checked (a := 4039) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 4539
  · exact checked (a := 4289) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4789
  · exact checked (a := 4539) (n := 250) (by decide) (by omega) (by omega)
  by_cases h14 : r < 5039
  · exact checked (a := 4789) (n := 250) (by decide) (by omega) (by omega)
  by_cases h15 : r < 5289
  · exact checked (a := 5039) (n := 250) (by decide) (by omega) (by omega)
  by_cases h16 : r < 5539
  · exact checked (a := 5289) (n := 250) (by decide) (by omega) (by omega)
  by_cases h17 : r < 5789
  · exact checked (a := 5539) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 5789) (n := 86) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1289 ≤ r)
    (hex : (∑ d ∈ (22477927485 * r^2 * s).properDivisors, d) = 22477927485 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 22477927485) ∧ (∀ i ∈ b, i ∣ 22477927485)) :
    Nat.Pseudoperfect (22477927485 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (22477927485 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 22477927485 * r^2 := by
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
  refine ⟨by positivity, (22477927485 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1289 ≤ r) (ls : 1289 ≤ s)
    (cap : 22477927485 * r^2 * s < 10^21)
    (hw : Nat.Weird (22477927485 * r^2 * s))
    (proper : ∀ d ∈ (22477927485 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1289^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 34513644 := by
    have h := Nat.mul_le_mul_left (22477927485 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 5874 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 5875 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 26775 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 22477927485 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (22477927485 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 22477927485 * r^2 * s = 22477927485 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 22477927485 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (22477927485 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 22477927485 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 22477927485 * r^2 * s < ∑ d ∈ (22477927485 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*22477927485*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*22477927485*r^2 := by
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
    exact aux (x := 1498528499 * r^2*s) (y := 1497366528 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 22430925443 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 22477927485)
    (ineq : 2 * (22477927485 * r) * (r + 1) ≤ 44920995840 * (1 + r + r^2)) :
    ¬ Nat.Deficient (22477927485 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 22477927485 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient127

set_option maxHeartbeats 14000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (67, 1, false), (127, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 129) ∧ ys.length = 2 →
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
  have hx6 : x6 = 67 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 127 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 22477927485 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
    rw [show 22477927485 = 3 * 5 * 13 * 19 * 23 * 31 * 67 * 127 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 67 he6)) (pow_dvd_pow 127 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (22477927485 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 22477927485 * p by positivity)
  have strong := Deficient127.V1.cutoff hp lo hd
  have one2 : e2 = 1 := by
    by_contra bad
    have hv : 22477927485 * 13 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
      rw [show 22477927485 * 13 = 3 * 5 * 13^2 * 19 * 23 * 31 * 67 * 127 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 (show 2 ≤ e2 by omega))) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 67 he6)) (pow_dvd_pow 127 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 22477927485 * 13 < 22477927485 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 22477927485 strong) (show 1289 ≤ q by omega)
      omega
    exact Deficient127.no_extra (r := 13) (m := 1729071345) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 22477927485 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
      rw [show 22477927485 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 67 * 127 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 67 he6)) (pow_dvd_pow 127 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 22477927485 * 19 < 22477927485 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 22477927485 strong) (show 1289 ≤ q by omega)
      omega
    exact Deficient127.no_extra (r := 19) (m := 1183048815) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 22477927485 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
      rw [show 22477927485 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 67 * 127 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 67 he6)) (pow_dvd_pow 127 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 22477927485 * 23 < 22477927485 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 22477927485 strong) (show 1289 ≤ q by omega)
      omega
    exact Deficient127.no_extra (r := 23) (m := 977301195) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 22477927485 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 67^e6 * 127^e7 * p^a * q^b := by
      rw [show 22477927485 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 67 * 127 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 67 he6)) (pow_dvd_pow 127 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 22477927485 * 31 < 22477927485 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 22477927485 strong) (show 1289 ≤ q by omega)
      omega
    exact Deficient127.no_extra (r := 31) (m := 725094435) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one] at hlt hw hproper
  have high : 1289 ≤ q := by omega
  have suffix : (a = 1 ∧ b = 1) ∨
      (e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    have bad1131 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 3).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1122 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1113 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2121 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2112 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1221 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1212 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) u))
        (Nat.pow_le_pow_right (by decide : 0 < 127) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    omega
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw hproper
    have bad41 : ¬ (4 ≤ e6 ∧ 1 ≤ e7) := by
      rintro ⟨j, k⟩
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) j))
        (Nat.pow_le_pow_right (by decide : 0 < 127) k)) strong) high
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad32 : ¬ (3 ≤ e6 ∧ 2 ≤ e7) := by
      rintro ⟨j, k⟩
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) j))
        (Nat.pow_le_pow_right (by decide : 0 < 127) k)) strong) high
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad23 : ¬ (2 ≤ e6 ∧ 3 ≤ e7) := by
      rintro ⟨j, k⟩
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) j))
        (Nat.pow_le_pow_right (by decide : 0 < 127) k)) strong) high
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad14 : ¬ (1 ≤ e6 ∧ 4 ≤ e7) := by
      rintro ⟨j, k⟩
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 67) j))
        (Nat.pow_le_pow_right (by decide : 0 < 127) k)) strong) high
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have cases : (e6 = 1 ∧ e7 = 1) ∨
        (e6 = 1 ∧ e7 = 2) ∨
        (e6 = 1 ∧ e7 = 3) ∨
        (e6 = 2 ∧ e7 = 1) ∨
        (e6 = 2 ∧ e7 = 2) ∨
        (e6 = 3 ∧ e7 = 1) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have cut : 1289 ≤ p := by
        apply Deficient127.V1.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (22477927485 * p) q,
          lt_mul_of_one_lt_right (show 0 < 22477927485 * p by positivity) hq.one_lt⟩
      exact Deficient127.V1.two_primes hp hq cut (by omega) hlt hw
    · have cut : 1400 ≤ p := by
        apply Deficient127.V127.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (2854696790595 * p) q,
          lt_mul_of_one_lt_right (show 0 < 2854696790595 * p by positivity) hq.one_lt⟩
      exact Deficient127.V127.two_primes hp hq cut (by omega) hlt hw
    · have cut : 1401 ≤ p := by
        apply Deficient127.V16129.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (362546492405565 * p) q,
          lt_mul_of_one_lt_right (show 0 < 362546492405565 * p by positivity) hq.one_lt⟩
      exact Deficient127.V16129.two_primes hp hq cut (by omega) hlt hw
    · have cut : 1798 ≤ p := by
        apply Deficient127.V67.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (1506021141495 * p) q,
          lt_mul_of_one_lt_right (show 0 < 1506021141495 * p by positivity) hq.one_lt⟩
      exact Deficient127.V67.two_primes hp hq cut (by omega) hlt hw
    · have cut : 2021 ≤ p := by
        apply Deficient127.V8509.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (191264684969865 * p) q,
          lt_mul_of_one_lt_right (show 0 < 191264684969865 * p by positivity) hq.one_lt⟩
      exact Deficient127.V8509.two_primes hp hq cut (by omega) hlt hw
    · have cut : 1808 ≤ p := by
        apply Deficient127.V4489.cutoff hp lo
        apply hproper
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (100903416480165 * p) q,
          lt_mul_of_one_lt_right (show 0 < 100903416480165 * p by positivity) hq.one_lt⟩
      exact Deficient127.V4489.two_primes hp hq cut (by omega) hlt hw
  · rw [pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient127.square_tail hp hq (by omega) strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient127.square_tail hq hp (by omega) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  exact close_case
