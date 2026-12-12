import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapts my divisor blocks in PR 272036 to two separated intervals.
-- The excess is a multiple of a divisor of twice the prefix. It
-- cannot fall in [307,317]. When a quotient falls in the gap,
-- move twelve units of that digit back to the remainder.

namespace Deficient353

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p) :
    p.Coprime 13077977535 := by
  rw [show 13077977535 = 3^2 * 5 * 7 * 337 * 349 * 353 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 353 → p.Coprime k := by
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
  have c4 : p.Coprime (349) := by
    exact h 349 (by decide) (by decide)
  have c5 : p.Coprime (353) := by
    exact h 353 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 13077977535, d) = 26131996800 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 13077977535 = 3^2 * 5 * 7 * 337 * 349 * 353 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349) (353) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 349 by norm_num),
    sigma_prime (show Nat.Prime 353 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 13077977535 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 13077977535) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 13077977535 ∧ 105 < x ∧ x ≤ 353)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 13077977535 ∧ x ≤ 353 := by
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
lemma seed : covers 318 353 1345 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 659
  · exact shift (u := 353) {353} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 974
  · exact shift (u := 668) {315, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 996
  · exact shift (u := 690) {337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1008
  · exact shift (u := 702) {349, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1311
  · exact shift (u := 1005) {315, 337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1323
  · exact shift (u := 1017) {315, 349, 353} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1039) {337, 349, 353} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 13077977535 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 4359325845 13054018947 :=
  follow [
    1011, 1047, 1059, 1685, 1745, 1765, 2359, 2443, 2471,
    3033, 3141, 3177, 5055, 5235, 5295, 7077, 7329, 7413,
    11795, 12215, 12355, 15165, 15705, 15885, 21231, 21987, 22239,
    35385, 36645, 37065, 106155, 109935, 111195, 117613, 118961, 123197,
    352839, 356883, 369591, 588065, 594805, 615985, 823291, 832727, 862379,
    1058517, 1070649, 1108773, 1764195, 1784415, 1847955, 2469873, 2498181, 2587137,
    4116455, 4163635, 4311895, 5292585, 5353245, 5543865, 7409619, 7494543, 7761411,
    12349365, 12490905, 12935685, 37048095, 37472715, 38807055, 41517389, 124552167, 207586945,
    290621723, 373656501, 622760835, 871865169, 1453108615, 1868282505, 2615595507, 4359325845] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1091 ≤ p) (hi : p ≤ 70086546)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13054018947 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13077977535) ∧ (∀ i ∈ b, i ∣ 13077977535) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 13054018947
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
  have uk : k ≤ 13054018947 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 13054018948 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 1091 ≤ p) (lt : p < q) (hi : q ≤ 70086546)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13077977535 * p + 13054018947 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13077977535) ∧ (∀ i ∈ b, i ∣ 13077977535) ∧ (∀ i ∈ c, i ∣ 13077977535) := by
  by_cases low : E ≤ 13054018947 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 13077977535 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 13077977535 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {13077977535}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 6538988767 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 6538988767 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 13077977535) : p * i ∈ (13077977535 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 13077977535 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1091 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (13077977535 * p * q).properDivisors, d) = 13077977535 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13077977535) ∧ (∀ i ∈ b, i ∣ 13077977535) ∧ (∀ i ∈ c, i ∣ 13077977535)) :
    Nat.Pseudoperfect (13077977535 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (13077977535 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 13077977535 < 13077977535 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 13077977535 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (13077977535 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1091 ≤ p) (lt : p < q)
    (bound : 13077977535 * p * q < 10 ^ 21) : ¬ Nat.Weird (13077977535 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (13077977535 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (13077977535 * p * q).divisors, d) = 26131996800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 13077977535 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13077977535 * p * q < ∑ d ∈ (13077977535 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 23958270 * (p * q) = 26131996800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1091 * p + 1091 * q ≤ p * q + 1091 * 1091 := by
    nlinarith only [lo, show 1091 ≤ q from lo.trans lt.le]
  have hi : q ≤ 70086546 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 13077977535 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 13077977535 * p + 13054018947 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 630*u = 630*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 38029*(p*q)) (v := 41479360*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p)
    (hd : Nat.Deficient (13077977535 * p)) : 1091 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V337

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p) :
    p.Coprime 4407278429295 := by
  rw [show 4407278429295 = 3^2 * 5 * 7 * 337^2 * 349 * 353 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 353 → p.Coprime k := by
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
  have c4 : p.Coprime (349) := by
    exact h 349 (by decide) (by decide)
  have c5 : p.Coprime (353) := by
    exact h 353 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4407278429295, d) = 8806560235200 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h337 : (∑ d ∈ ((337 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (337 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4407278429295 = 3^2 * 5 * 7 * 337^2 * 349 * 353 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2 * 349) (353) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    h337,
    sigma_prime (show Nat.Prime 349 by norm_num),
    sigma_prime (show Nat.Prime 353 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4407278429295 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4407278429295) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4407278429295 ∧ 105 < x ∧ x ≤ 353)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4407278429295 ∧ x ≤ 353 := by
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
lemma seed : covers 318 353 1345 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 659
  · exact shift (u := 353) {353} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 974
  · exact shift (u := 668) {315, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 996
  · exact shift (u := 690) {337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1008
  · exact shift (u := 702) {349, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1311
  · exact shift (u := 1005) {315, 337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1323
  · exact shift (u := 1017) {315, 349, 353} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1039) {337, 349, 353} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4407278429295 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1469092809765 4399281805587 :=
  follow [
    1011, 1047, 1059, 1685, 1745, 1765, 2359, 2443, 2471,
    3033, 3141, 3177, 5055, 5235, 5295, 7077, 7329, 7413,
    11795, 12215, 12355, 15165, 15705, 15885, 21231, 21987, 22239,
    35385, 36645, 37065, 106155, 109935, 111195, 113569, 117613, 118961,
    123197, 340707, 352839, 356883, 369591, 567845, 588065, 594805, 615985,
    794983, 823291, 832727, 862379, 1022121, 1058517, 1070649, 1108773, 1703535,
    1764195, 1784415, 1847955, 2384949, 2469873, 2498181, 2587137, 3974915, 4116455,
    4163635, 4311895, 5110605, 5292585, 5353245, 5543865, 7154847, 7409619, 7494543,
    7761411, 11924745, 12349365, 12490905, 12935685, 35774235, 37048095, 37472715, 38807055,
    39635581, 40089857, 41517389, 118906743, 120269571, 124552167, 198177905, 200449285, 207586945,
    277449067, 280628999, 290621723, 356720229, 360808713, 373656501, 594533715, 601347855, 622760835,
    832347201, 841886997, 871865169, 1387245335, 1403144995, 1453108615, 1783601145, 1804043565, 1868282505,
    2497041603, 2525660991, 2615595507, 4161736005, 4209434985, 4359325845, 12485208015, 12628304955, 13077977535,
    13991360093, 41974080279, 69956800465, 97939520651, 125922240837, 209870401395, 293818561953, 489697603255, 629611204185,
    881455685859, 1469092809765] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1102 ≤ p) (hi : p ≤ 205896)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4399281805587 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4407278429295) ∧ (∀ i ∈ b, i ∣ 4407278429295) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4399281805587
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
  have uk : k ≤ 4399281805587 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4399281805588 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 1102 ≤ p) (lt : p < q) (hi : q ≤ 205896)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4407278429295 * p + 4399281805587 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4407278429295) ∧ (∀ i ∈ b, i ∣ 4407278429295) ∧ (∀ i ∈ c, i ∣ 4407278429295) := by
  by_cases low : E ≤ 4399281805587 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4407278429295 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4407278429295 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4407278429295}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2203639214647 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2203639214647 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4407278429295) : p * i ∈ (4407278429295 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4407278429295 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1102 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4407278429295 * p * q).properDivisors, d) = 4407278429295 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4407278429295) ∧ (∀ i ∈ b, i ∣ 4407278429295) ∧ (∀ i ∈ c, i ∣ 4407278429295)) :
    Nat.Pseudoperfect (4407278429295 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4407278429295 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4407278429295 < 4407278429295 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4407278429295 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4407278429295 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1102 ≤ p) (lt : p < q)
    (bound : 4407278429295 * p * q < 10 ^ 21) : ¬ Nat.Weird (4407278429295 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4407278429295 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4407278429295 * p * q).divisors, d) = 8806560235200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4407278429295 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4407278429295 * p * q < ∑ d ∈ (4407278429295 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 7996623390 * (p * q) = 8806560235200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1102 * p + 1102 * q ≤ p * q + 1102 * 1102 := by
    nlinarith only [lo, show 1102 ≤ q from lo.trans lt.le]
  have hi : q ≤ 205896 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4407278429295 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4407278429295 * p + 4399281805587 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 630*u = 630*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 12693053*(p*q)) (v := 13978667040*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p)
    (hd : Nat.Deficient (4407278429295 * p)) : 1102 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V337

namespace V349

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p) :
    p.Coprime 4564214159715 := by
  rw [show 4564214159715 = 3^2 * 5 * 7 * 337 * 349^2 * 353 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 353 → p.Coprime k := by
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
  have c4 : p.Coprime (349^2) := by
    apply Nat.Coprime.pow_right
    exact h 349 (by decide) (by decide)
  have c5 : p.Coprime (353) := by
    exact h 353 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4564214159715, d) = 9120141546048 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h349 : (∑ d ∈ ((349 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (349 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4564214159715 = 3^2 * 5 * 7 * 337 * 349^2 * 353 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349^2) (353) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    h349,
    sigma_prime (show Nat.Prime 353 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4564214159715 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4564214159715) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4564214159715 ∧ 105 < x ∧ x ≤ 353)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4564214159715 ∧ x ≤ 353 := by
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
lemma seed : covers 318 353 1345 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 659
  · exact shift (u := 353) {353} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 974
  · exact shift (u := 668) {315, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 996
  · exact shift (u := 690) {337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1008
  · exact shift (u := 702) {349, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1311
  · exact shift (u := 1005) {315, 337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1323
  · exact shift (u := 1017) {315, 349, 353} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1039) {337, 349, 353} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4564214159715 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1521404719905 4555927386015 :=
  follow [
    1011, 1047, 1059, 1685, 1745, 1765, 2359, 2443, 2471,
    3033, 3141, 3177, 5055, 5235, 5295, 7077, 7329, 7413,
    11795, 12215, 12355, 15165, 15705, 15885, 21231, 21987, 22239,
    35385, 36645, 37065, 106155, 109935, 111195, 117613, 118961, 121801,
    123197, 352839, 356883, 365403, 369591, 588065, 594805, 609005, 615985,
    823291, 832727, 852607, 862379, 1058517, 1070649, 1096209, 1108773, 1764195,
    1784415, 1827015, 1847955, 2469873, 2498181, 2557821, 2587137, 4116455, 4163635,
    4263035, 4311895, 5292585, 5353245, 5481045, 5543865, 7409619, 7494543, 7673463,
    7761411, 12349365, 12490905, 12789105, 12935685, 37048095, 37472715, 38367315, 38807055,
    41046937, 41517389, 42995753, 123140811, 124552167, 128987259, 205234685, 207586945, 214978765,
    287328559, 290621723, 300970271, 369422433, 373656501, 386961777, 615704055, 622760835, 644936295,
    861985677, 871865169, 902910813, 1436642795, 1453108615, 1504851355, 1847112165, 1868282505, 1934808885,
    2585957031, 2615595507, 2708732439, 4309928385, 4359325845, 4514554065, 12929785155, 13077977535, 13543662195,
    14489568761, 43468706283, 72447843805, 101426981327, 130406118849, 217343531415, 304280943981, 507134906635, 652030594245,
    912842831943, 1521404719905] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1101 ≤ p) (hi : p ≤ 198997)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4555927386015 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4564214159715) ∧ (∀ i ∈ b, i ∣ 4564214159715) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4555927386015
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
  have uk : k ≤ 4555927386015 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4555927386016 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 1101 ≤ p) (lt : p < q) (hi : q ≤ 198997)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4564214159715 * p + 4555927386015 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4564214159715) ∧ (∀ i ∈ b, i ∣ 4564214159715) ∧ (∀ i ∈ c, i ∣ 4564214159715) := by
  by_cases low : E ≤ 4555927386015 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4564214159715 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4564214159715 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4564214159715}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2282107079857 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2282107079857 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4564214159715) : p * i ∈ (4564214159715 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4564214159715 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1101 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4564214159715 * p * q).properDivisors, d) = 4564214159715 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4564214159715) ∧ (∀ i ∈ b, i ∣ 4564214159715) ∧ (∀ i ∈ c, i ∣ 4564214159715)) :
    Nat.Pseudoperfect (4564214159715 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4564214159715 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4564214159715 < 4564214159715 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4564214159715 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4564214159715 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1101 ≤ p) (lt : p < q)
    (bound : 4564214159715 * p * q < 10 ^ 21) : ¬ Nat.Weird (4564214159715 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4564214159715 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4564214159715 * p * q).divisors, d) = 9120141546048 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4564214159715 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4564214159715 * p * q < ∑ d ∈ (4564214159715 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8286773382 * (p * q) = 9120141546048 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1101 * p + 1101 * q ≤ p * q + 1101 * 1101 := by
    nlinarith only [lo, show 1101 ≤ q from lo.trans lt.le]
  have hi : q ≤ 198997 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4564214159715 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4564214159715 * p + 4555927386015 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 18*u = 18*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 460376299*(p*q)) (v := 506674530336*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p)
    (hd : Nat.Deficient (4564214159715 * p)) : 1101 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V349

namespace V353

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p) :
    p.Coprime 4616526069855 := by
  rw [show 4616526069855 = 3^2 * 5 * 7 * 337 * 349 * 353^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 353 → p.Coprime k := by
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
  have c4 : p.Coprime (349) := by
    exact h 349 (by decide) (by decide)
  have c5 : p.Coprime (353^2) := by
    apply Nat.Coprime.pow_right
    exact h 353 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4616526069855, d) = 9224668689600 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h353 : (∑ d ∈ ((353 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (353 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4616526069855 = 3^2 * 5 * 7 * 337 * 349 * 353^2 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349) (353^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 349 by norm_num),
    h353]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4616526069855 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4616526069855) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4616526069855 ∧ 105 < x ∧ x ≤ 353)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4616526069855 ∧ x ≤ 353 := by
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
lemma seed : covers 318 353 1345 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 659
  · exact shift (u := 353) {353} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 974
  · exact shift (u := 668) {315, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 996
  · exact shift (u := 690) {337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1008
  · exact shift (u := 702) {349, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1311
  · exact shift (u := 1005) {315, 337, 353} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1323
  · exact shift (u := 1017) {315, 349, 353} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1039) {337, 349, 353} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4616526069855 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1538842023285 4608142619427 :=
  follow [
    1011, 1047, 1059, 1685, 1745, 1765, 2359, 2443, 2471,
    3033, 3141, 3177, 5055, 5235, 5295, 7077, 7329, 7413,
    11795, 12215, 12355, 15165, 15705, 15885, 21231, 21987, 22239,
    35385, 36645, 37065, 106155, 109935, 111195, 117613, 118961, 123197,
    124609, 352839, 356883, 369591, 373827, 588065, 594805, 615985, 623045,
    823291, 832727, 862379, 872263, 1058517, 1070649, 1108773, 1121481, 1764195,
    1784415, 1847955, 1869135, 2469873, 2498181, 2587137, 2616789, 4116455, 4163635,
    4311895, 4361315, 5292585, 5353245, 5543865, 5607405, 7409619, 7494543, 7761411,
    7850367, 12349365, 12490905, 12935685, 13083945, 37048095, 37472715, 38807055, 39251835,
    41517389, 41993233, 43488541, 124552167, 125979699, 130465623, 207586945, 209966165, 217442705,
    290621723, 293952631, 304419787, 373656501, 377939097, 391396869, 622760835, 629898495, 652328115,
    871865169, 881857893, 913259361, 1453108615, 1469763155, 1522098935, 1868282505, 1889695485, 1956984345,
    2615595507, 2645573679, 2739778083, 4359325845, 4409289465, 4566296805, 13077977535, 13227868395, 13698890415,
    14655638317, 43966914951, 73278191585, 102589468219, 131900744853, 219834574755, 307768404657, 512947341095, 659503724265,
    923305213971, 1538842023285] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1101 ≤ p) (hi : p ≤ 196742)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4608142619427 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4616526069855) ∧ (∀ i ∈ b, i ∣ 4616526069855) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4608142619427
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
  have uk : k ≤ 4608142619427 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4608142619428 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 1101 ≤ p) (lt : p < q) (hi : q ≤ 196742)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4616526069855 * p + 4608142619427 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4616526069855) ∧ (∀ i ∈ b, i ∣ 4616526069855) ∧ (∀ i ∈ c, i ∣ 4616526069855) := by
  by_cases low : E ≤ 4608142619427 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4616526069855 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4616526069855 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4616526069855}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2308263034927 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2308263034927 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4616526069855) : p * i ∈ (4616526069855 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4616526069855 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1101 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4616526069855 * p * q).properDivisors, d) = 4616526069855 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4616526069855) ∧ (∀ i ∈ b, i ∣ 4616526069855) ∧ (∀ i ∈ c, i ∣ 4616526069855)) :
    Nat.Pseudoperfect (4616526069855 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4616526069855 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4616526069855 < 4616526069855 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4616526069855 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4616526069855 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1101 ≤ p) (lt : p < q)
    (bound : 4616526069855 * p * q < 10 ^ 21) : ¬ Nat.Weird (4616526069855 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4616526069855 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4616526069855 * p * q).divisors, d) = 9224668689600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4616526069855 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4616526069855 * p * q < ∑ d ∈ (4616526069855 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8383450110 * (p * q) = 9224668689600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1101 * p + 1101 * q ≤ p * q + 1101 * 1101 := by
    nlinarith only [lo, show 1101 ≤ q from lo.trans lt.le]
  have hi : q ≤ 196742 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4616526069855 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4616526069855 * p + 4608142619427 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 210*u = 210*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 39921191*(p*q)) (v := 43926993760*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 355 ≤ p)
    (hd : Nat.Deficient (4616526069855 * p)) : 1101 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V353

def num (r : ℕ) := 26131996800 * (1+r+r^2)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1091 ≤ r)
    (hex : (∑ d ∈ (13077977535 * r^2 * s).properDivisors, d) = 13077977535 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13077977535) ∧ (∀ i ∈ b, i ∣ 13077977535)) :
    Nat.Pseudoperfect (13077977535 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (13077977535 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 13077977535 * r^2 := by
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
  refine ⟨by positivity, (13077977535 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1091 ≤ r) (ls : 1091 ≤ s)
    (cap : 13077977535 * r^2 * s < 10^21)
    (hw : Nat.Weird (13077977535 * r^2 * s))
    (proper : ∀ d ∈ (13077977535 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1091^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 70086546 := by
    have h := Nat.mul_le_mul_left (13077977535 * r^2) ls
    linarith only [h, cap]
  have high : s ≤ 64240 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 13077977535 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (13077977535 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 13077977535 * r^2 * s = 13077977535 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 13077977535 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (13077977535 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 13077977535 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13077977535 * r^2 * s < ∑ d ∈ (13077977535 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*13077977535*r^2*s = num r * (s+1) := by linarith only [sig]
  unfold num at he
  have hmin : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have aux {e x y : ℕ} (p : 0 < e) (h : e + 630*x = 630*y) :
        3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact aux (x := 41517389 * r^2*s) (y := 41479360 * (1+r+r^2)*(s+1))
      hpos (by linarith only [he])
  have hmax : E ≤ 13054018947 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

end Deficient353

set_option maxHeartbeats 5000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, false), (349, 1, false), (353, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 355) ∧ ys.length = 2 →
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
  have hx4 : x4 = 349 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 353 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 7^e2 * 337^e3 * 349^e4 * 353^e5 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 13077977535 * p * q ∣ 3^e0 * 5^e1 * 7^e2 * 337^e3 * 349^e4 * 353^e5 * p^a * q^b := by
    rw [show 13077977535 = 3^2 * 5 * 7 * 337 * 349 * 353 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 7 he2)) (pow_dvd_pow 337 he3)) (pow_dvd_pow 349 he4)) (pow_dvd_pow 353 he5)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (13077977535 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 13077977535 * p by positivity)
  have pq : p < q := by omega
  have strong := Deficient353.V1.cutoff hp lo hd
  have high := strong.trans pq.le
  have one0 : e0 = 2 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, pow_one, pow_one] at hlt hw hproper
  have impossible (u v w y z : ℕ) (h3 : u ≤ e3) (h4 : v ≤ e4) (h5 : w ≤ e5)
      (h6 : y ≤ a) (h7 : z ≤ b)
      (large : 10^21 ≤ 3^2 * 5 * 7 * 337^u * 349^v * 353^w * 1091^y * 1091^z) : False := by
    have dp' := (Nat.pow_le_pow_left strong y).trans (Nat.pow_le_pow_right posp h6)
    have dq' := (Nat.pow_le_pow_left high z).trans (Nat.pow_le_pow_right posq h7)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3^2 * 5 * 7) (Nat.pow_le_pow_right (by decide : 0 < 337) h3))
      (Nat.pow_le_pow_right (by decide : 0 < 349) h4))
      (Nat.pow_le_pow_right (by decide : 0 < 353) h5)) dp') dq'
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
    have cut : 1091 ≤ p := by
      apply Deficient353.V1.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (13077977535 * p) q,
        lt_mul_of_one_lt_right (show 0 < 13077977535 * p by positivity) hq.one_lt⟩
    exact Deficient353.V1.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1102 ≤ p := by
      apply Deficient353.V337.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4407278429295 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4407278429295 * p by positivity) hq.one_lt⟩
    exact Deficient353.V337.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1101 ≤ p := by
      apply Deficient353.V349.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4564214159715 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4564214159715 * p by positivity) hq.one_lt⟩
    exact Deficient353.V349.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 1101 ≤ p := by
      apply Deficient353.V353.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4616526069855 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4616526069855 * p by positivity) hq.one_lt⟩
    exact Deficient353.V353.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient353.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient353.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  exact close_case
