import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapts my divisor blocks in PR 272036 to two separated intervals.
-- The excess is a multiple of a divisor of twice the prefix. It
-- cannot fall in [307,317]. When a quotient falls in the gap,
-- move twelve units of that digit back to the remainder.

namespace Deficient359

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p) :
    p.Coprime 13224046815 := by
  rw [show 13224046815 = 3^2 * 5 * 7 * 337 * 347 * 359 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 359 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^2) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (7) := by
    exact h 7 (by decide) (by decide)
  have c3 : p.Coprime (337) := by
    exact h 337 (by decide) (by decide)
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 13224046815, d) = 26423055360 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 13224046815 = 3^2 * 5 * 7 * 337 * 347 * 359 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 347 by norm_num),
    sigma_prime (show Nat.Prime 359 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 13224046815 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 13224046815) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma early : covers 3 105 306 := by
  have seed : covers 3 7 13 := by
    intro r lo hi
    interval_cases r
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
  have c0 := grow seed (d := 9) (by decide) (by decide) (by decide)
  have c1 := grow c0 (d := 15) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 21) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 35) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 45) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 63) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 105) (by decide) (by decide) (by decide)
  exact c6

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 13224046815 ∧ 105 < x ∧ x ≤ 359)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 13224046815 ∧ x ≤ 359 := by
  obtain ⟨b, hb, db⟩ := early (r-u) (by omega) (by omega)
  have dis : Disjoint b s := by
    exact Finset.disjoint_left.mpr fun x hb hs => (not_le_of_gt (h x hs).2.1) (db x hb).2
  refine ⟨b ∪ s, ?_, ?_⟩
  · rw [Finset.sum_union dis, hb, total]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with hb | hs
  · exact ⟨(db x hb).1, (db x hb).2.trans (by decide)⟩
  exact ⟨(h x hs).1, (h x hs).2.2⟩

set_option maxHeartbeats 2000000 in
lemma seed : covers 318 359 1349 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1012
  · exact shift (u := 706) {347, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1327
  · exact shift (u := 1021) {315, 347, 359} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1043) {337, 347, 359} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 13224046815 ∧ d+318 ≤ total+1) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers 318 m k)
    (ok : chain m k u v ds = true) : covers 318 u v := by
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
lemma block : covers 318 4408015605 13199008227 :=
  follow [
    1011, 1041, 1077, 1685, 1735, 1795, 2359, 2429, 2513,
    3033, 3123, 3231, 5055, 5205, 5385, 7077, 7287, 7539,
    11795, 12145, 12565, 15165, 15615, 16155, 21231, 21861, 22617,
    35385, 36435, 37695, 106155, 109305, 113085, 116939, 120983, 124573,
    350817, 362949, 373719, 584695, 604915, 622865, 818573, 846881, 872011,
    1052451, 1088847, 1121157, 1754085, 1814745, 1868595, 2455719, 2540643, 2616033,
    4092865, 4234405, 4360055, 5262255, 5444235, 5605785, 7367157, 7621929, 7848099,
    12278595, 12703215, 13080165, 36835785, 38109645, 39240495, 41981101, 125943303, 209905505,
    293867707, 377829909, 629716515, 881603121, 1469338535, 1889149545, 2644809363, 4408015605] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1056 ≤ p) (hi : p ≤ 71609675)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13199008227 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13224046815) ∧ (∀ i ∈ b, i ∣ 13224046815) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 13199008227
  · obtain ⟨a, ha, da⟩ := block E highE h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 318) / p
  let r := (E - 318) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 318 := Nat.mod_add_div _ _
  have lk : 16 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 15 by omega)
    omega
  have uk : k ≤ 13199008227 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 13199008228 ≤ k by omega)
    omega
  by_cases low : k < 318
  · obtain ⟨a, ha, da⟩ := block (r + 318 + 12*p) (by omega) (by omega)
    obtain ⟨b, hb, db⟩ := early (k-12) (by omega) (by omega)
    refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
    rw [ha, hb]
    have tr := congrArg (fun x : ℕ => p*x) (Nat.sub_add_cancel (by omega : 12 ≤ k))
    rw [Nat.mul_add, mul_comm p 12] at tr
    omega
  have strong : 318 ≤ k := by omega
  obtain ⟨a, ha, da⟩ := block (r + 318) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k strong uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1056 ≤ p) (lt : p < q) (hi : q ≤ 71609675)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13224046815 * p + 13199008227 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13224046815) ∧ (∀ i ∈ b, i ∣ 13224046815) ∧ (∀ i ∈ c, i ∣ 13224046815) := by
  by_cases low : E ≤ 13199008227 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 13224046815 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 13224046815 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {13224046815}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 6612023407 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 6612023407 * p) (lo.trans lt.le) hi
    ⟨by omega, Or.inr (by omega)⟩ (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 13224046815) : p * i ∈ (13224046815 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 13224046815 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1056 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (13224046815 * p * q).properDivisors, d) = 13224046815 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13224046815) ∧ (∀ i ∈ b, i ∣ 13224046815) ∧ (∀ i ∈ c, i ∣ 13224046815)) :
    Nat.Pseudoperfect (13224046815 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (13224046815 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 13224046815 < 13224046815 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 13224046815 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (13224046815 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1056 ≤ p) (lt : p < q)
    (bound : 13224046815 * p * q < 10 ^ 21) : ¬ Nat.Weird (13224046815 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (13224046815 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (13224046815 * p * q).divisors, d) = 26423055360 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 13224046815 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13224046815 * p * q < ∑ d ∈ (13224046815 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 25038270 * (p * q) = 26423055360 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1056 * p + 1056 * q ≤ p * q + 1056 * 1056 := by
    nlinarith only [lo, show 1056 ≤ q from lo.trans lt.le]
  have hi : q ≤ 71609675 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 13224046815 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 13224046815 * p + 13199008227 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 90*u = 90*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 278203*(p*q)) (v := 293589504*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p)
    (hd : Nat.Deficient (13224046815 * p)) : 1056 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V337

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p) :
    p.Coprime 4456503776655 := by
  rw [show 4456503776655 = 3^2 * 5 * 7 * 337^2 * 347 * 359 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 359 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^2) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (7) := by
    exact h 7 (by decide) (by decide)
  have c3 : p.Coprime (337^2) := by
    apply Nat.Coprime.pow_right
    exact h 337 (by decide) (by decide)
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4456503776655, d) = 8904647831040 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h337 : (∑ d ∈ ((337 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (337 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4456503776655 = 3^2 * 5 * 7 * 337^2 * 347 * 359 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2 * 347) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    h337,
    sigma_prime (show Nat.Prime 347 by norm_num),
    sigma_prime (show Nat.Prime 359 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4456503776655 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4456503776655) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma early : covers 3 105 306 := by
  have seed : covers 3 7 13 := by
    intro r lo hi
    interval_cases r
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
  have c0 := grow seed (d := 9) (by decide) (by decide) (by decide)
  have c1 := grow c0 (d := 15) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 21) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 35) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 45) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 63) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 105) (by decide) (by decide) (by decide)
  exact c6

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4456503776655 ∧ 105 < x ∧ x ≤ 359)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4456503776655 ∧ x ≤ 359 := by
  obtain ⟨b, hb, db⟩ := early (r-u) (by omega) (by omega)
  have dis : Disjoint b s := by
    exact Finset.disjoint_left.mpr fun x hb hs => (not_le_of_gt (h x hs).2.1) (db x hb).2
  refine ⟨b ∪ s, ?_, ?_⟩
  · rw [Finset.sum_union dis, hb, total]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with hb | hs
  · exact ⟨(db x hb).1, (db x hb).2.trans (by decide)⟩
  exact ⟨(h x hs).1, (h x hs).2.2⟩

set_option maxHeartbeats 2000000 in
lemma seed : covers 318 359 1349 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1012
  · exact shift (u := 706) {347, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1327
  · exact shift (u := 1021) {315, 347, 359} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1043) {337, 347, 359} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4456503776655 ∧ d+318 ≤ total+1) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers 318 m k)
    (ok : chain m k u v ds = true) : covers 318 u v := by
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
lemma block : covers 318 1485501258885 4448144054067 :=
  follow [
    1011, 1041, 1077, 1685, 1735, 1795, 2359, 2429, 2513,
    3033, 3123, 3231, 5055, 5205, 5385, 7077, 7287, 7539,
    11795, 12145, 12565, 15165, 15615, 16155, 21231, 21861, 22617,
    35385, 36435, 37695, 106155, 109305, 113085, 113569, 116939, 120983,
    124573, 340707, 350817, 362949, 373719, 567845, 584695, 604915, 622865,
    794983, 818573, 846881, 872011, 1022121, 1052451, 1088847, 1121157, 1703535,
    1754085, 1814745, 1868595, 2384949, 2455719, 2540643, 2616033, 3974915, 4092865,
    4234405, 4360055, 5110605, 5262255, 5444235, 5605785, 7154847, 7367157, 7621929,
    7848099, 11924745, 12278595, 12703215, 13080165, 35774235, 36835785, 38109645, 39240495,
    39408443, 40771271, 41981101, 118225329, 122313813, 125943303, 197042215, 203856355, 209905505,
    275859101, 285398897, 293867707, 354675987, 366941439, 377829909, 591126645, 611569065, 629716515,
    827577303, 856196691, 881603121, 1379295505, 1426994485, 1469338535, 1773379935, 1834707195, 1889149545,
    2482731909, 2568590073, 2644809363, 4137886515, 4280983455, 4408015605, 12413659545, 12842950365, 13224046815,
    14147631037, 42442893111, 70738155185, 99033417259, 127328679333, 212214465555, 297100251777, 495167086295, 636643396665,
    891300755331, 1485501258885] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1066 ≤ p) (hi : p ≤ 210498)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4448144054067 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4456503776655) ∧ (∀ i ∈ b, i ∣ 4456503776655) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4448144054067
  · obtain ⟨a, ha, da⟩ := block E highE h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 318) / p
  let r := (E - 318) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 318 := Nat.mod_add_div _ _
  have lk : 16 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 15 by omega)
    omega
  have uk : k ≤ 4448144054067 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4448144054068 ≤ k by omega)
    omega
  by_cases low : k < 318
  · obtain ⟨a, ha, da⟩ := block (r + 318 + 12*p) (by omega) (by omega)
    obtain ⟨b, hb, db⟩ := early (k-12) (by omega) (by omega)
    refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
    rw [ha, hb]
    have tr := congrArg (fun x : ℕ => p*x) (Nat.sub_add_cancel (by omega : 12 ≤ k))
    rw [Nat.mul_add, mul_comm p 12] at tr
    omega
  have strong : 318 ≤ k := by omega
  obtain ⟨a, ha, da⟩ := block (r + 318) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k strong uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1066 ≤ p) (lt : p < q) (hi : q ≤ 210498)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4456503776655 * p + 4448144054067 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4456503776655) ∧ (∀ i ∈ b, i ∣ 4456503776655) ∧ (∀ i ∈ c, i ∣ 4456503776655) := by
  by_cases low : E ≤ 4448144054067 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4456503776655 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4456503776655 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4456503776655}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2228251888327 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2228251888327 * p) (lo.trans lt.le) hi
    ⟨by omega, Or.inr (by omega)⟩ (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 4456503776655) : p * i ∈ (4456503776655 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4456503776655 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1066 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4456503776655 * p * q).properDivisors, d) = 4456503776655 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4456503776655) ∧ (∀ i ∈ b, i ∣ 4456503776655) ∧ (∀ i ∈ c, i ∣ 4456503776655)) :
    Nat.Pseudoperfect (4456503776655 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4456503776655 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4456503776655 < 4456503776655 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4456503776655 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4456503776655 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1066 ≤ p) (lt : p < q)
    (bound : 4456503776655 * p * q < 10 ^ 21) : ¬ Nat.Weird (4456503776655 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4456503776655 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4456503776655 * p * q).divisors, d) = 8904647831040 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4456503776655 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4456503776655 * p * q < ∑ d ∈ (4456503776655 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8359722270 * (p * q) = 8904647831040 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1066 * p + 1066 * q ≤ p * q + 1066 * 1066 := by
    nlinarith only [lo, show 1066 ≤ q from lo.trans lt.le]
  have hi : q ≤ 210498 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4456503776655 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4456503776655 * p + 4448144054067 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 90*u = 90*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 92885803*(p*q)) (v := 98940531456*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p)
    (hd : Nat.Deficient (4456503776655 * p)) : 1066 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V337

namespace V347

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p) :
    p.Coprime 4588744244805 := by
  rw [show 4588744244805 = 3^2 * 5 * 7 * 337 * 347^2 * 359 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 359 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^2) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (7) := by
    exact h 7 (by decide) (by decide)
  have c3 : p.Coprime (337) := by
    exact h 337 (by decide) (by decide)
  have c4 : p.Coprime (347^2) := by
    apply Nat.Coprime.pow_right
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4588744244805, d) = 9168876138240 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h347 : (∑ d ∈ ((347 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (347 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4588744244805 = 3^2 * 5 * 7 * 337 * 347^2 * 359 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347^2) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    h347,
    sigma_prime (show Nat.Prime 359 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4588744244805 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4588744244805) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma early : covers 3 105 306 := by
  have seed : covers 3 7 13 := by
    intro r lo hi
    interval_cases r
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
  have c0 := grow seed (d := 9) (by decide) (by decide) (by decide)
  have c1 := grow c0 (d := 15) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 21) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 35) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 45) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 63) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 105) (by decide) (by decide) (by decide)
  exact c6

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4588744244805 ∧ 105 < x ∧ x ≤ 359)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4588744244805 ∧ x ≤ 359 := by
  obtain ⟨b, hb, db⟩ := early (r-u) (by omega) (by omega)
  have dis : Disjoint b s := by
    exact Finset.disjoint_left.mpr fun x hb hs => (not_le_of_gt (h x hs).2.1) (db x hb).2
  refine ⟨b ∪ s, ?_, ?_⟩
  · rw [Finset.sum_union dis, hb, total]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with hb | hs
  · exact ⟨(db x hb).1, (db x hb).2.trans (by decide)⟩
  exact ⟨(h x hs).1, (h x hs).2.2⟩

set_option maxHeartbeats 2000000 in
lemma seed : covers 318 359 1349 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1012
  · exact shift (u := 706) {347, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1327
  · exact shift (u := 1021) {315, 347, 359} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1043) {337, 347, 359} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4588744244805 ∧ d+318 ≤ total+1) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers 318 m k)
    (ok : chain m k u v ds = true) : covers 318 u v := by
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
lemma block : covers 318 1529581414935 4580131893117 :=
  follow [
    1011, 1041, 1077, 1685, 1735, 1795, 2359, 2429, 2513,
    3033, 3123, 3231, 5055, 5205, 5385, 7077, 7287, 7539,
    11795, 12145, 12565, 15165, 15615, 16155, 21231, 21861, 22617,
    35385, 36435, 37695, 106155, 109305, 113085, 116939, 120409, 120983,
    124573, 350817, 361227, 362949, 373719, 584695, 602045, 604915, 622865,
    818573, 842863, 846881, 872011, 1052451, 1083681, 1088847, 1121157, 1754085,
    1806135, 1814745, 1868595, 2455719, 2528589, 2540643, 2616033, 4092865, 4214315,
    4234405, 4360055, 5262255, 5418405, 5444235, 5605785, 7367157, 7585767, 7621929,
    7848099, 12278595, 12642945, 12703215, 13080165, 36835785, 37928835, 38109645, 39240495,
    40577833, 41981101, 43226831, 121733499, 125943303, 129680493, 202889165, 209905505, 216134155,
    284044831, 293867707, 302587817, 365200497, 377829909, 389041479, 608667495, 629716515, 648402465,
    852134493, 881603121, 907763451, 1420224155, 1469338535, 1512939085, 1826002485, 1889149545, 1945207395,
    2556403479, 2644809363, 2723290353, 4260672465, 4408015605, 4538817255, 12782017395, 13224046815, 13616451765,
    14567442047, 43702326141, 72837210235, 101972094329, 131106978423, 218511630705, 305916282987, 509860471645, 655534892115,
    917748848961, 1529581414935] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1065 ≤ p) (hi : p ≤ 204623)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4580131893117 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4588744244805) ∧ (∀ i ∈ b, i ∣ 4588744244805) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4580131893117
  · obtain ⟨a, ha, da⟩ := block E highE h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 318) / p
  let r := (E - 318) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 318 := Nat.mod_add_div _ _
  have lk : 16 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 15 by omega)
    omega
  have uk : k ≤ 4580131893117 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4580131893118 ≤ k by omega)
    omega
  by_cases low : k < 318
  · obtain ⟨a, ha, da⟩ := block (r + 318 + 12*p) (by omega) (by omega)
    obtain ⟨b, hb, db⟩ := early (k-12) (by omega) (by omega)
    refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
    rw [ha, hb]
    have tr := congrArg (fun x : ℕ => p*x) (Nat.sub_add_cancel (by omega : 12 ≤ k))
    rw [Nat.mul_add, mul_comm p 12] at tr
    omega
  have strong : 318 ≤ k := by omega
  obtain ⟨a, ha, da⟩ := block (r + 318) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k strong uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1065 ≤ p) (lt : p < q) (hi : q ≤ 204623)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4588744244805 * p + 4580131893117 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4588744244805) ∧ (∀ i ∈ b, i ∣ 4588744244805) ∧ (∀ i ∈ c, i ∣ 4588744244805) := by
  by_cases low : E ≤ 4580131893117 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4588744244805 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4588744244805 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4588744244805}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2294372122402 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2294372122402 * p) (lo.trans lt.le) hi
    ⟨by omega, Or.inr (by omega)⟩ (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 4588744244805) : p * i ∈ (4588744244805 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4588744244805 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1065 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4588744244805 * p * q).properDivisors, d) = 4588744244805 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4588744244805) ∧ (∀ i ∈ b, i ∣ 4588744244805) ∧ (∀ i ∈ c, i ∣ 4588744244805)) :
    Nat.Pseudoperfect (4588744244805 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4588744244805 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4588744244805 < 4588744244805 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4588744244805 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4588744244805 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1065 ≤ p) (lt : p < q)
    (bound : 4588744244805 * p * q < 10 ^ 21) : ¬ Nat.Weird (4588744244805 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4588744244805 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4588744244805 * p * q).divisors, d) = 9168876138240 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4588744244805 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4588744244805 * p * q < ∑ d ∈ (4588744244805 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8612351370 * (p * q) = 9168876138240 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1065 * p + 1065 * q ≤ p * q + 1065 * 1065 := by
    nlinarith only [lo, show 1065 ≤ q from lo.trans lt.le]
  have hi : q ≤ 204623 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4588744244805 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4588744244805 * p + 4580131893117 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 630*u = 630*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 13670399*(p*q)) (v := 14553771648*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p)
    (hd : Nat.Deficient (4588744244805 * p)) : 1065 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V347

namespace V359

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p) :
    p.Coprime 4747432806585 := by
  rw [show 4747432806585 = 3^2 * 5 * 7 * 337 * 347 * 359^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 359 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^2) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (7) := by
    exact h 7 (by decide) (by decide)
  have c3 : p.Coprime (337) := by
    exact h 337 (by decide) (by decide)
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (359^2) := by
    apply Nat.Coprime.pow_right
    exact h 359 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4747432806585, d) = 9485950271616 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h359 : (∑ d ∈ ((359 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (359 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4747432806585 = 3^2 * 5 * 7 * 337 * 347 * 359^2 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347) (359^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 347 by norm_num),
    h359]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4747432806585 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4747432806585) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma early : covers 3 105 306 := by
  have seed : covers 3 7 13 := by
    intro r lo hi
    interval_cases r
    · exact ⟨{3}, by decide, by decide⟩
    · exact ⟨{1, 3}, by decide, by decide⟩
    · exact ⟨{5}, by decide, by decide⟩
    · exact ⟨{1, 5}, by decide, by decide⟩
    · exact ⟨{7}, by decide, by decide⟩
    · exact ⟨{1, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by decide, by decide⟩
    · exact ⟨{3, 7}, by decide, by decide⟩
    · exact ⟨{1, 3, 7}, by decide, by decide⟩
    · exact ⟨{5, 7}, by decide, by decide⟩
    · exact ⟨{1, 5, 7}, by decide, by decide⟩
  have c0 := grow seed (d := 9) (by decide) (by decide) (by decide)
  have c1 := grow c0 (d := 15) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 21) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 35) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 45) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 63) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 105) (by decide) (by decide) (by decide)
  exact c6

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4747432806585 ∧ 105 < x ∧ x ≤ 359)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4747432806585 ∧ x ≤ 359 := by
  obtain ⟨b, hb, db⟩ := early (r-u) (by omega) (by omega)
  have dis : Disjoint b s := by
    exact Finset.disjoint_left.mpr fun x hb hs => (not_le_of_gt (h x hs).2.1) (db x hb).2
  refine ⟨b ∪ s, ?_, ?_⟩
  · rw [Finset.sum_union dis, hb, total]
    omega
  intro x hx
  rcases Finset.mem_union.mp hx with hb | hs
  · exact ⟨(db x hb).1, (db x hb).2.trans (by decide)⟩
  exact ⟨(h x hs).1, (h x hs).2.2⟩

set_option maxHeartbeats 2000000 in
lemma seed : covers 318 359 1349 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1012
  · exact shift (u := 706) {347, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1327
  · exact shift (u := 1021) {315, 347, 359} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1043) {337, 347, 359} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4747432806585 ∧ d+318 ≤ total+1) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers 318 m k)
    (ok : chain m k u v ds = true) : covers 318 u v := by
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
lemma block : covers 318 1582477602195 4738517464713 :=
  follow [
    1011, 1041, 1077, 1685, 1735, 1795, 2359, 2429, 2513,
    3033, 3123, 3231, 5055, 5205, 5385, 7077, 7287, 7539,
    11795, 12145, 12565, 15165, 15615, 16155, 21231, 21861, 22617,
    35385, 36435, 37695, 106155, 109305, 113085, 116939, 120983, 124573,
    128881, 350817, 362949, 373719, 386643, 584695, 604915, 622865, 644405,
    818573, 846881, 872011, 902167, 1052451, 1088847, 1121157, 1159929, 1754085,
    1814745, 1868595, 1933215, 2455719, 2540643, 2616033, 2706501, 4092865, 4234405,
    4360055, 4510835, 5262255, 5444235, 5605785, 5799645, 7367157, 7621929, 7848099,
    8119503, 12278595, 12703215, 13080165, 13532505, 36835785, 38109645, 39240495, 40597515,
    41981101, 43432897, 44721707, 125943303, 130298691, 134165121, 209905505, 217164485, 223608535,
    293867707, 304030279, 313051949, 377829909, 390896073, 402495363, 629716515, 651493455, 670825605,
    881603121, 912090837, 939155847, 1469338535, 1520151395, 1565259745, 1889149545, 1954480365, 2012476815,
    2644809363, 2736272511, 2817467541, 4408015605, 4560454185, 4695779235, 13224046815, 13681362555, 14087337705,
    15071215259, 45213645777, 75356076295, 105498506813, 135640937331, 226068228885, 316495520439, 527492534065, 678204686655,
    949486561317, 1582477602195] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1065 ≤ p) (hi : p ≤ 197784)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4738517464713 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4747432806585) ∧ (∀ i ∈ b, i ∣ 4747432806585) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4738517464713
  · obtain ⟨a, ha, da⟩ := block E highE h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 318) / p
  let r := (E - 318) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 318 := Nat.mod_add_div _ _
  have lk : 16 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 15 by omega)
    omega
  have uk : k ≤ 4738517464713 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4738517464714 ≤ k by omega)
    omega
  by_cases low : k < 318
  · obtain ⟨a, ha, da⟩ := block (r + 318 + 12*p) (by omega) (by omega)
    obtain ⟨b, hb, db⟩ := early (k-12) (by omega) (by omega)
    refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
    rw [ha, hb]
    have tr := congrArg (fun x : ℕ => p*x) (Nat.sub_add_cancel (by omega : 12 ≤ k))
    rw [Nat.mul_add, mul_comm p 12] at tr
    omega
  have strong : 318 ≤ k := by omega
  obtain ⟨a, ha, da⟩ := block (r + 318) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k strong uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1065 ≤ p) (lt : p < q) (hi : q ≤ 197784)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4747432806585 * p + 4738517464713 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4747432806585) ∧ (∀ i ∈ b, i ∣ 4747432806585) ∧ (∀ i ∈ c, i ∣ 4747432806585) := by
  by_cases low : E ≤ 4738517464713 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4747432806585 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4747432806585 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4747432806585}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2373716403292 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2373716403292 * p) (lo.trans lt.le) hi
    ⟨by omega, Or.inr (by omega)⟩ (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 4747432806585) : p * i ∈ (4747432806585 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4747432806585 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1065 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4747432806585 * p * q).properDivisors, d) = 4747432806585 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4747432806585) ∧ (∀ i ∈ b, i ∣ 4747432806585) ∧ (∀ i ∈ c, i ∣ 4747432806585)) :
    Nat.Pseudoperfect (4747432806585 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4747432806585 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4747432806585 < 4747432806585 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4747432806585 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4747432806585 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1065 ≤ p) (lt : p < q)
    (bound : 4747432806585 * p * q < 10 ^ 21) : ¬ Nat.Weird (4747432806585 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4747432806585 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4747432806585 * p * q).divisors, d) = 9485950271616 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4747432806585 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4747432806585 * p * q < ∑ d ∈ (4747432806585 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8915341554 * (p * q) = 9485950271616 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1065 * p + 1065 * q ≤ p * q + 1065 * 1065 := by
    nlinarith only [lo, show 1065 ≤ q from lo.trans lt.le]
  have hi : q ≤ 197784 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4747432806585 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4747432806585 * p + 4738517464713 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 126*u = 126*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 70756679*(p*q)) (v := 75285319616*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 361 ≤ p)
    (hd : Nat.Deficient (4747432806585 * p)) : 1065 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V359

def num (r : ℕ) := 26423055360 * (1+r+r^2)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1056 ≤ r)
    (hex : (∑ d ∈ (13224046815 * r^2 * s).properDivisors, d) = 13224046815 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13224046815) ∧ (∀ i ∈ b, i ∣ 13224046815)) :
    Nat.Pseudoperfect (13224046815 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (13224046815 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 13224046815 * r^2 := by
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
  refine ⟨by positivity, (13224046815 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1056 ≤ r) (ls : 1056 ≤ s)
    (cap : 13224046815 * r^2 * s < 10^21)
    (hw : Nat.Weird (13224046815 * r^2 * s))
    (proper : ∀ d ∈ (13224046815 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1056^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 71609675 := by
    have h := Nat.mul_le_mul_left (13224046815 * r^2) ls
    linarith only [h, cap]
  have high : s ≤ 67812 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 13224046815 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (13224046815 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 13224046815 * r^2 * s = 13224046815 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 13224046815 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (13224046815 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 13224046815 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13224046815 * r^2 * s < ∑ d ∈ (13224046815 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*13224046815*r^2*s = num r * (s+1) := by linarith only [sig]
  unfold num at he
  have hmin : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have aux {e x y : ℕ} (p : 0 < e) (h : e + 90*x = 90*y) :
        3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact aux (x := 293867707 * r^2*s) (y := 293589504 * (1+r+r^2)*(s+1))
      hpos (by linarith only [he])
  have hmax : E ≤ 13199008227 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

end Deficient359

set_option maxHeartbeats 5000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (347, 1, false), (359, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 361) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 2 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 7 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 337 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 347 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 359 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 7^e2 * 337^e3 * 347^e4 * 359^e5 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 13224046815 * p * q ∣ 3^e0 * 5^e1 * 7^e2 * 337^e3 * 347^e4 * 359^e5 * p^a * q^b := by
    rw [show 13224046815 = 3^2 * 5 * 7 * 337 * 347 * 359 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 7 he2)) (pow_dvd_pow 337 he3)) (pow_dvd_pow 347 he4)) (pow_dvd_pow 359 he5)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (13224046815 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 13224046815 * p by positivity)
  have pq : p < q := by omega
  have strong := Deficient359.V1.cutoff hp lo hd
  have high := strong.trans pq.le
  have one0 : e0 = 2 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, pow_one, pow_one] at hlt hw hproper
  have impossible (u v w y z : ℕ) (h3 : u ≤ e3) (h4 : v ≤ e4) (h5 : w ≤ e5)
      (h6 : y ≤ a) (h7 : z ≤ b)
      (large : 10^21 ≤ 3^2 * 5 * 7 * 337^u * 347^v * 359^w * 1056^y * 1056^z) : False := by
    have dp' := (Nat.pow_le_pow_left strong y).trans (Nat.pow_le_pow_right posp h6)
    have dq' := (Nat.pow_le_pow_left high z).trans (Nat.pow_le_pow_right posq h7)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3^2 * 5 * 7) (Nat.pow_le_pow_right (by decide : 0 < 337) h3))
      (Nat.pow_le_pow_right (by decide : 0 < 347) h4))
      (Nat.pow_le_pow_right (by decide : 0 < 359) h5)) dp') dq'
    exact not_lt_of_ge (le_trans large lower) hlt
  have cases :
      (e3 = 1 ∧ e4 = 1 ∧ e5 = 1 ∧ a = 1 ∧ b = 1) ∨
      (e3 = 2 ∧ e4 = 1 ∧ e5 = 1 ∧ a = 1 ∧ b = 1) ∨
      (e3 = 1 ∧ e4 = 2 ∧ e5 = 1 ∧ a = 1 ∧ b = 1) ∨
      (e3 = 1 ∧ e4 = 1 ∧ e5 = 2 ∧ a = 1 ∧ b = 1) ∨
      (e3 = 1 ∧ e4 = 1 ∧ e5 = 1 ∧ a = 2 ∧ b = 1) ∨
      (e3 = 1 ∧ e4 = 1 ∧ e5 = 1 ∧ a = 1 ∧ b = 2) := by
    rcases Nat.eq_or_lt_of_le he3 with ee3 | he3_2
    · rcases Nat.eq_or_lt_of_le he4 with ee4 | he4_2
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | he5_2
        · rcases Nat.eq_or_lt_of_le ha with ea | ha_2
          · rcases Nat.eq_or_lt_of_le hb with eb | hb_2
            · exact Or.inl ⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩
            rcases Nat.eq_or_lt_of_le hb_2 with eb | hb_3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩)))))
            exact False.elim (impossible 1 1 1 1 3 he3 he4 he5 ha hb_3 (by decide))
          rcases Nat.eq_or_lt_of_le ha_2 with ea | ha_3
          · rcases Nat.eq_or_lt_of_le hb with eb | hb_2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩))))
            exact False.elim (impossible 1 1 1 2 2 he3 he4 he5 ha_2 hb_2 (by decide))
          exact False.elim (impossible 1 1 1 3 1 he3 he4 he5 ha_3 hb (by decide))
        rcases Nat.eq_or_lt_of_le he5_2 with ee5 | he5_3
        · rcases Nat.eq_or_lt_of_le ha with ea | ha_2
          · rcases Nat.eq_or_lt_of_le hb with eb | hb_2
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩)))
            exact False.elim (impossible 1 1 2 1 2 he3 he4 he5_2 ha hb_2 (by decide))
          exact False.elim (impossible 1 1 2 2 1 he3 he4 he5_2 ha_2 hb (by decide))
        exact False.elim (impossible 1 1 3 1 1 he3 he4 he5_3 ha hb (by decide))
      rcases Nat.eq_or_lt_of_le he4_2 with ee4 | he4_3
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | he5_2
        · rcases Nat.eq_or_lt_of_le ha with ea | ha_2
          · rcases Nat.eq_or_lt_of_le hb with eb | hb_2
            · exact Or.inr (Or.inr (Or.inl ⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩))
            exact False.elim (impossible 1 2 1 1 2 he3 he4_2 he5 ha hb_2 (by decide))
          exact False.elim (impossible 1 2 1 2 1 he3 he4_2 he5 ha_2 hb (by decide))
        exact False.elim (impossible 1 2 2 1 1 he3 he4_2 he5_2 ha hb (by decide))
      exact False.elim (impossible 1 3 1 1 1 he3 he4_3 he5 ha hb (by decide))
    rcases Nat.eq_or_lt_of_le he3_2 with ee3 | he3_3
    · rcases Nat.eq_or_lt_of_le he4 with ee4 | he4_2
      · rcases Nat.eq_or_lt_of_le he5 with ee5 | he5_2
        · rcases Nat.eq_or_lt_of_le ha with ea | ha_2
          · rcases Nat.eq_or_lt_of_le hb with eb | hb_2
            · exact Or.inr (Or.inl ⟨ee3.symm, ee4.symm, ee5.symm, ea.symm, eb.symm⟩)
            exact False.elim (impossible 2 1 1 1 2 he3_2 he4 he5 ha hb_2 (by decide))
          exact False.elim (impossible 2 1 1 2 1 he3_2 he4 he5 ha_2 hb (by decide))
        exact False.elim (impossible 2 1 2 1 1 he3_2 he4 he5_2 ha hb (by decide))
      exact False.elim (impossible 2 2 1 1 1 he3_2 he4_2 he5 ha hb (by decide))
    exact False.elim (impossible 3 1 1 1 1 he3_3 he4 he5 ha hb (by decide))
  rcases cases with ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1056 ≤ p := by
      apply Deficient359.V1.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (13224046815 * p) q,
        lt_mul_of_one_lt_right (show 0 < 13224046815 * p by positivity) hq.one_lt⟩
    exact Deficient359.V1.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1066 ≤ p := by
      apply Deficient359.V337.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4456503776655 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4456503776655 * p by positivity) hq.one_lt⟩
    exact Deficient359.V337.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1065 ≤ p := by
      apply Deficient359.V347.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4588744244805 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4588744244805 * p by positivity) hq.one_lt⟩
    exact Deficient359.V347.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1065 ≤ p := by
      apply Deficient359.V359.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4747432806585 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4747432806585 * p by positivity) hq.one_lt⟩
    exact Deficient359.V359.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient359.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient359.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  exact close_case
