import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Adapted from my three-block certificate in PR 266767.
-- The fixed prefix B is 1933419537. Write the excess as a sum of
-- divisors, then remove them from the proper divisors.
-- The slot unpacking follows @bdolan02's approach in PR 231544.
-- The interval certificate, excess estimate and factor test are for this branch.

namespace OddWeird34513

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 16 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1933419537 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 19 40 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{7, 9}, by decide, by decide⟩
  · exact ⟨{1, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 17}, by decide, by decide⟩
  · exact ⟨{3, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 19}, by decide, by decide⟩
  · exact ⟨{7, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 17}, by decide, by decide⟩
  · exact ⟨{9, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 17}, by decide, by decide⟩
  · exact ⟨{3, 9, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 17}, by decide, by decide⟩
  · exact ⟨{3, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 19}, by decide, by decide⟩
  · exact ⟨{7, 9, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 9, 17}, by decide, by decide⟩
  · exact ⟨{7, 9, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 9, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 17, 19}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 1933419537) (gap : d + 15 ≤ k) : covers d (k + d) := by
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

set_option maxHeartbeats 3000000 in
lemma block : covers 644473179 1925242183 := by
  have c0 := seed
  have c1 := grow c0 (d := 23) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 27) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 69) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 133) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 243) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 513) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 969) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 1863) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 3591) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 7429) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 13851) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 27531) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 54621) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 106191) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 210681) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 418761) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 549423) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 601749) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 632043) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 665091) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 706401) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 743337) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 855117) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 884051) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 955719) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 1037799) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 1136637) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 1256283) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 1334313) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 1404081) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 1474767) (by decide) (by decide) (by decide)
  have c32 := grow c31 (d := 1615221) (by decide) (by decide) (by decide)
  have c33 := grow c32 (d := 1648269) (by decide) (by decide) (by decide)
  have c34 := grow c33 (d := 1805247) (by decide) (by decide) (by decide)
  have c35 := grow c34 (d := 1995273) (by decide) (by decide) (by decide)
  have c36 := grow c35 (d := 2230011) (by decide) (by decide) (by decide)
  have c37 := grow c36 (d := 2652153) (by decide) (by decide) (by decide)
  have c38 := grow c37 (d := 3113397) (by decide) (by decide) (by decide)
  have c39 := grow c38 (d := 3409911) (by decide) (by decide) (by decide)
  have c40 := grow c39 (d := 3768849) (by decide) (by decide) (by decide)
  have c41 := grow c40 (d := 4002939) (by decide) (by decide) (by decide)
  have c42 := grow c41 (d := 4212243) (by decide) (by decide) (by decide)
  have c43 := grow c42 (d := 4424301) (by decide) (by decide) (by decide)
  have c44 := grow c43 (d := 4845663) (by decide) (by decide) (by decide)
  have c45 := grow c44 (d := 4944807) (by decide) (by decide) (by decide)
  have c46 := grow c45 (d := 5415741) (by decide) (by decide) (by decide)
  have c47 := grow c46 (d := 5985819) (by decide) (by decide) (by decide)
  have c48 := grow c47 (d := 6690033) (by decide) (by decide) (by decide)
  have c49 := grow c48 (d := 7956459) (by decide) (by decide) (by decide)
  have c50 := grow c49 (d := 9340191) (by decide) (by decide) (by decide)
  have c51 := grow c50 (d := 10229733) (by decide) (by decide) (by decide)
  have c52 := grow c51 (d := 11306547) (by decide) (by decide) (by decide)
  have c53 := grow c52 (d := 12008817) (by decide) (by decide) (by decide)
  have c54 := grow c53 (d := 12636729) (by decide) (by decide) (by decide)
  have c55 := grow c54 (d := 14536989) (by decide) (by decide) (by decide)
  have c56 := grow c55 (d := 16247223) (by decide) (by decide) (by decide)
  have c57 := grow c56 (d := 23869377) (by decide) (by decide) (by decide)
  have c58 := grow c57 (d := 28020573) (by decide) (by decide) (by decide)
  have c59 := grow c58 (d := 30689199) (by decide) (by decide) (by decide)
  have c60 := grow c59 (d := 33919641) (by decide) (by decide) (by decide)
  have c61 := grow c60 (d := 37910187) (by decide) (by decide) (by decide)
  have c62 := grow c61 (d := 71608131) (by decide) (by decide) (by decide)
  have c63 := grow c62 (d := 84061719) (by decide) (by decide) (by decide)
  have c64 := grow c63 (d := 92067597) (by decide) (by decide) (by decide)
  have c65 := grow c64 (d := 101758923) (by decide) (by decide) (by decide)
  have c66 := grow c65 (d := 113730561) (by decide) (by decide) (by decide)
  have c67 := grow c66 (d := 214824393) (by decide) (by decide) (by decide)
  have c68 := grow c67 (d := 276202791) (by decide) (by decide) (by decide)
  have c69 := grow c68 (d := 644473179) (by decide) (by decide) (by decide)
  exact c69

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 34513 ≤ p) :
    p.Coprime 1933419537 := by
  rw [show 1933419537 = 3^7 * 7 * 17^2 * 19 * 23 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 23 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have h3 : p.Coprime (3^7) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h17 : p.Coprime (17^2) := by
    apply Nat.Coprime.pow_right
    exact h 17 (by decide) (by decide)
  have h19 := h 19 (by decide) (by decide)
  exact (((h3.mul_right h7).mul_right h17).mul_right h19).mul_right
    (h 23 (by decide) (by decide))

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

set_option maxHeartbeats 1000000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1933419537, d) = 3866726400 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^7).divisors, d) = ∑ i ∈ Finset.range (7+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h17 : (∑ d ∈ ((17 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (17 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1933419537 = 3^7 * 7 * 17^2 * 19 * 23 by decide,
    (show Nat.Coprime (3^7 * 7 * 17^2 * 19) 23 by decide).sum_divisors_mul,
    (show Nat.Coprime (3^7 * 7 * 17^2) 19 by decide).sum_divisors_mul,
    (show Nat.Coprime (3^7 * 7) (17^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^7) 7 by decide).sum_divisors_mul,
    h3, sigma_prime (show Nat.Prime 7 by norm_num), h17,
    sigma_prime (show Nat.Prime 19 by norm_num), sigma_prime (show Nat.Prime 23 by norm_num)]
  <;> norm_num [Finset.sum_range_succ]

-- Read the digits from the most significant end. Only the 42 short
-- modular squarings are evaluated, never the integer power.
def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 3934238042309) (b : Bool) : ZMod 3934238042309 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 3934238042309) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 3934238042309) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2000000 in
lemma powerCase0 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 1) = 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 1 =
        [true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, true, true, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase1 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 2 =
        [true, true, true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, true, true, true, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase2 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 7 =
        [true, false, false, false, false, false, true, false, true, true, false, true, true, false, true, true, true, true, false, true, false, true, true, false, false, true, false, true, true, false, false, false, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase3 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 131) ≠ 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 131 =
        [true, true, false, true, true, true, true, true, true, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, true, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase4 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 1297) ≠ 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 1297 =
        [true, false, true, true, false, true, false, false, true, true, false, false, true, true, false, true, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase5 :
    (2 : ZMod 3934238042309) ^ ((3934238042309 - 1 : ℕ) / 2411) ≠ 1 := by
  rw [show (3934238042309 - 1 : ℕ) / 2411 =
        [true, true, false, false, false, false, true, false, true, false, false, false, false, true, true, false, false, false, true, false, true, true, true, false, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

lemma large_prime : Nat.Prime 3934238042309 := by
  apply lucas_primality 3934238042309 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 3934238042309 - 1 = (2^2 * 7^4 * 131 * 1297 * 2411 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 131 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 1297 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 2411 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

set_option maxHeartbeats 1000000 in
lemma exclude6 {p q : ℕ} (lo : 34513 ≤ p) (ord : p ≤ q) (hi : q ≤ 6100000)
    (he : 6 + 112674 * (p * q) = 3866726400 * (p + q + 1)) : False := by
  have h1 : 644454400 < 18779 * p := by omega
  have h2 : 644454400 < 18779 * q := by omega
  have eqn : (18779 * p - 644454400) * (18779 * q - 644454400) =
      3934238042309 * 105569 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have upper : ∀ x : ℕ, x ≤ 6100000 → 18779 * x - 644454400 < 3934238042309 := by
    intro x hx
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_of_le_of_lt (Nat.mul_le_mul_left 18779 hx) (by decide))
  have hp := upper p (ord.trans hi)
  have hq := upper q hi
  have hd : 3934238042309 ∣ (18779 * p - 644454400) * (18779 * q - 644454400) :=
    ⟨105569, eqn⟩
  rcases large_prime.dvd_mul.mp hd with h | h
  · exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt h1) hp) h
  · exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt h2) hq) h

set_option maxHeartbeats 1000000 in
lemma pieces {p E : ℕ} (lo : 34513 ≤ p) (hi : p ≤ 6100000)
    (small : 16 ≤ E) (big : E ≤ 1925242183 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1933419537) ∧ (∀ i ∈ b, i ∣ 1933419537) := by
  by_cases h : E ≤ 1925242183
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 16) / p
  let r := (E - 16) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 16 := Nat.mod_add_div _ _
  have lk : 16 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 15 by omega)
    omega
  have uk : k ≤ 1925242183 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1925242184 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 16) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 34513 ≤ p) (lt : p < q) (hi : q ≤ 6100000)
    (small : 16 ≤ E) (big : E ≤ 3850000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1933419537) ∧ (∀ i ∈ b, i ∣ 1933419537) ∧ (∀ i ∈ c, i ∣ 1933419537) := by
  by_cases low : E ≤ 1925242183 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 1925000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 16 ≤ E - 1925000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1933419537) : p * i ∈ (1933419537 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1933419537 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 34513 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1933419537 * p * q).properDivisors, d) = 1933419537 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1933419537) ∧ (∀ i ∈ b, i ∣ 1933419537) ∧ (∀ i ∈ c, i ∣ 1933419537)) :
    Nat.Pseudoperfect (1933419537 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp lo)
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (lo.trans lt.le))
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
  have sub : (a ∪ u) ∪ v ⊆ (1933419537 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1933419537 < 1933419537 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1933419537 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1933419537 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 34513 ≤ p) (lt : p < q) : ¬ Nat.Weird (1933419537 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp lo).symm
  have hq' : (1933419537 * p).Coprime q :=
    ((base_coprime hq (lo.trans lt.le)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1933419537 * p * q).divisors, d) = 3866726400 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1933419537 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1933419537 * p * q < ∑ d ∈ (1933419537 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 112674 * (p * q) = 3866726400 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 34513 * p + 34513 * q ≤ p * q + 34513 * 34513 := by
    nlinarith [show 34513 ≤ q from lo.trans lt.le]
  have hi : q ≤ 6100000 := by omega
  have big : E ≤ 3850000000 * p := by omega
  have ne : E ≠ 6 := by
    intro eq
    exact exclude6 lo lt.le hi (by rw [eq] at he; exact he)
  apply hw.2
  apply remove_pieces hp hq lo lt hE
  by_cases tiny : E = 12
  · subst E
    exact ⟨{3, 9}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  have six : 6 ∣ E := by
    have hsub : E = 3866726400 * (p + q + 1) - 112674 * (p * q) := by omega
    rw [hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨k, hk⟩ := six
  exact three_blocks lo lt hi (by omega) big

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 34513 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 1933419537 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (1933419537 * p ^ a * q ^ b) := by
  have high : 34513 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 34513 ≤ x → i ≤ k → 34513 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 1933419537 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 1933419537 * 34513 ^ 2 * 34513 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 1933419537 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 1933419537 * 34513 ^ 1 * 34513 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one]
  exact two_primes hp hq lo lt

end OddWeird34513

set_option maxHeartbeats 2000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,7,true),(7,1,true),(17,2,true),(19,1,true),(23,1,true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 34513) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw _
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : e0 = 7 := (h0.2.2.2 rfl).symm
  subst x0
  subst e0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 7 := h1.2.1.symm
  have he1 : e1 = 1 := (h1.2.2.2 rfl).symm
  subst x1
  subst e1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 17 := h2.2.1.symm
  have he2 : e2 = 2 := (h2.2.2.2 rfl).symm
  subst x2
  subst e2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : e3 = 1 := (h3.2.2.2 rfl).symm
  subst x3
  subst e3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 23 := h4.2.1.symm
  have he4 : e4 = 1 := (h4.2.2.2 rfl).symm
  subst x4
  subst e4
  rcases List.forall₂_nil_left_iff.mp s5 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gap, _, hq, _, hb, _⟩ := htail
  have hn : n = 1933419537 * p ^ a * q ^ b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw
  exact OddWeird34513.tail hp hq lo (by omega) ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact close_case
