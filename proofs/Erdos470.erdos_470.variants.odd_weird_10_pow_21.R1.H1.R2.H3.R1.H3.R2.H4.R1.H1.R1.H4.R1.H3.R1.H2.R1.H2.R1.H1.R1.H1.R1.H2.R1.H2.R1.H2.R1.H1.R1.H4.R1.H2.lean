import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapts my divisor blocks in PR 272036 to two separated intervals.
-- The excess is a multiple of a divisor of twice the prefix. It
-- cannot fall in [307,317]. When a quotient falls in the gap,
-- move twelve units of that digit back to the remainder.

namespace Deficient373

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p) :
    p.Coprime 13818939435 := by
  rw [show 13818939435 = 3^2 * 5 * 7 * 337 * 349 * 373 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 373 → p.Coprime k := by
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
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 13818939435, d) = 27608380800 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 13818939435 = 3^2 * 5 * 7 * 337 * 349 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 349 by norm_num),
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 13818939435 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 13818939435) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 13818939435 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 13818939435 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1365 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1028
  · exact shift (u := 722) {349, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1343
  · exact shift (u := 1037) {315, 349, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1059) {337, 349, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 13818939435 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 4606313145 13789441047 :=
  follow [
    1011, 1047, 1119, 1685, 1745, 1865, 2359, 2443, 2611,
    3033, 3141, 3357, 5055, 5235, 5595, 7077, 7329, 7833,
    11795, 12215, 13055, 15165, 15705, 16785, 21231, 21987, 23499,
    35385, 36645, 39165, 106155, 109935, 117495, 117613, 125701, 130177,
    352839, 377103, 390531, 588065, 628505, 650885, 823291, 879907, 911239,
    1058517, 1131309, 1171593, 1764195, 1885515, 1952655, 2469873, 2639721, 2733717,
    4116455, 4399535, 4556195, 5292585, 5656545, 5857965, 7409619, 7919163, 8201151,
    12349365, 13198605, 13668585, 37048095, 39595815, 41005755, 43869649, 131608947, 219348245,
    307087543, 394826841, 658044735, 921262629, 1535437715, 1974134205, 2763787887, 4606313145] seed (by decide)

lemma pieces {p E : ℕ} (lo : 936 ≤ p) (hi : p ≤ 77312450)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13789441047 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13818939435) ∧ (∀ i ∈ b, i ∣ 13818939435) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 13789441047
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
  have uk : k ≤ 13789441047 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 13789441048 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 936 ≤ p) (lt : p < q) (hi : q ≤ 77312450)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13818939435 * p + 13789441047 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13818939435) ∧ (∀ i ∈ b, i ∣ 13818939435) ∧ (∀ i ∈ c, i ∣ 13818939435) := by
  by_cases low : E ≤ 13789441047 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 13818939435 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 13818939435 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {13818939435}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 6909469717 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 6909469717 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 13818939435) : p * i ∈ (13818939435 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 13818939435 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 936 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (13818939435 * p * q).properDivisors, d) = 13818939435 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13818939435) ∧ (∀ i ∈ b, i ∣ 13818939435) ∧ (∀ i ∈ c, i ∣ 13818939435)) :
    Nat.Pseudoperfect (13818939435 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (13818939435 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 13818939435 < 13818939435 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 13818939435 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (13818939435 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 936 ≤ p) (lt : p < q)
    (bound : 13818939435 * p * q < 10 ^ 21) : ¬ Nat.Weird (13818939435 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (13818939435 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (13818939435 * p * q).divisors, d) = 27608380800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 13818939435 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13818939435 * p * q < ∑ d ∈ (13818939435 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 29498070 * (p * q) = 27608380800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 936 * p + 936 * q ≤ p * q + 936 * 936 := by
    nlinarith only [lo, show 936 ≤ q from lo.trans lt.le]
  have hi : q ≤ 77312450 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 13818939435 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 13818939435 * p + 13789441047 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 210*u = 210*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 140467*(p*q)) (v := 131468480*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p)
    (hd : Nat.Deficient (13818939435 * p)) : 936 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V337

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p) :
    p.Coprime 4656982589595 := by
  rw [show 4656982589595 = 3^2 * 5 * 7 * 337^2 * 349 * 373 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 373 → p.Coprime k := by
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
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4656982589595, d) = 9304106011200 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h337 : (∑ d ∈ ((337 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (337 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4656982589595 = 3^2 * 5 * 7 * 337^2 * 349 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2 * 349) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    h337,
    sigma_prime (show Nat.Prime 349 by norm_num),
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4656982589595 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4656982589595) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4656982589595 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4656982589595 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1365 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1028
  · exact shift (u := 722) {349, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1343
  · exact shift (u := 1037) {315, 349, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1059) {337, 349, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4656982589595 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1552327529865 4647123421287 :=
  follow [
    1011, 1047, 1119, 1685, 1745, 1865, 2359, 2443, 2611,
    3033, 3141, 3357, 5055, 5235, 5595, 7077, 7329, 7833,
    11795, 12215, 13055, 15165, 15705, 16785, 21231, 21987, 23499,
    35385, 36645, 39165, 106155, 109935, 113569, 117495, 117613, 125701,
    130177, 340707, 352839, 377103, 390531, 567845, 588065, 628505, 650885,
    794983, 823291, 879907, 911239, 1022121, 1058517, 1131309, 1171593, 1703535,
    1764195, 1885515, 1952655, 2384949, 2469873, 2639721, 2733717, 3974915, 4116455,
    4399535, 4556195, 5110605, 5292585, 5656545, 5857965, 7154847, 7409619, 7919163,
    8201151, 11924745, 12349365, 13198605, 13668585, 35774235, 37048095, 39595815, 39635581,
    41005755, 42361237, 43869649, 118906743, 127083711, 131608947, 198177905, 211806185, 219348245,
    277449067, 296528659, 307087543, 356720229, 381251133, 394826841, 594533715, 635418555, 658044735,
    832347201, 889585977, 921262629, 1387245335, 1482643295, 1535437715, 1783601145, 1906255665, 1974134205,
    2497041603, 2668757931, 2763787887, 4161736005, 4447929885, 4606313145, 12485208015, 13343789655, 13818939435,
    14784071713, 44352215139, 73920358565, 103488501991, 133056645417, 221761075695, 310465505973, 517442509955, 665283227085,
    931396517919, 1552327529865] seed (by decide)

lemma pieces {p E : ℕ} (lo : 944 ≤ p) (hi : p ≤ 227469)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4647123421287 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4656982589595) ∧ (∀ i ∈ b, i ∣ 4656982589595) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4647123421287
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
  have uk : k ≤ 4647123421287 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4647123421288 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 944 ≤ p) (lt : p < q) (hi : q ≤ 227469)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4656982589595 * p + 4647123421287 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4656982589595) ∧ (∀ i ∈ b, i ∣ 4656982589595) ∧ (∀ i ∈ c, i ∣ 4656982589595) := by
  by_cases low : E ≤ 4647123421287 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4656982589595 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4656982589595 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4656982589595}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2328491294797 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2328491294797 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4656982589595) : p * i ∈ (4656982589595 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4656982589595 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 944 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4656982589595 * p * q).properDivisors, d) = 4656982589595 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4656982589595) ∧ (∀ i ∈ b, i ∣ 4656982589595) ∧ (∀ i ∈ c, i ∣ 4656982589595)) :
    Nat.Pseudoperfect (4656982589595 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4656982589595 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4656982589595 < 4656982589595 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4656982589595 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4656982589595 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 944 ≤ p) (lt : p < q)
    (bound : 4656982589595 * p * q < 10 ^ 21) : ¬ Nat.Weird (4656982589595 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4656982589595 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4656982589595 * p * q).divisors, d) = 9304106011200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4656982589595 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4656982589595 * p * q < ∑ d ∈ (4656982589595 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 9859167990 * (p * q) = 9304106011200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 944 * p + 944 * q ≤ p * q + 944 * 944 := by
    nlinarith only [lo, show 944 ≤ q from lo.trans lt.le]
  have hi : q ≤ 227469 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4656982589595 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4656982589595 * p + 4647123421287 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 630*u = 630*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 15649473*(p*q)) (v := 14768422240*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p)
    (hd : Nat.Deficient (4656982589595 * p)) : 944 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V337

namespace V349

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p) :
    p.Coprime 4822809862815 := by
  rw [show 4822809862815 = 3^2 * 5 * 7 * 337 * 349^2 * 373 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 373 → p.Coprime k := by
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
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4822809862815, d) = 9635403780288 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h349 : (∑ d ∈ ((349 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (349 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4822809862815 = 3^2 * 5 * 7 * 337 * 349^2 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349^2) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    h349,
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4822809862815 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4822809862815) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4822809862815 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4822809862815 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1365 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1028
  · exact shift (u := 722) {349, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1343
  · exact shift (u := 1037) {315, 349, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1059) {337, 349, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4822809862815 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1607603287605 4812593917155 :=
  follow [
    1011, 1047, 1119, 1685, 1745, 1865, 2359, 2443, 2611,
    3033, 3141, 3357, 5055, 5235, 5595, 7077, 7329, 7833,
    11795, 12215, 13055, 15165, 15705, 16785, 21231, 21987, 23499,
    35385, 36645, 39165, 106155, 109935, 117495, 117613, 121801, 125701,
    130177, 352839, 365403, 377103, 390531, 588065, 609005, 628505, 650885,
    823291, 852607, 879907, 911239, 1058517, 1096209, 1131309, 1171593, 1764195,
    1827015, 1885515, 1952655, 2469873, 2557821, 2639721, 2733717, 4116455, 4263035,
    4399535, 4556195, 5292585, 5481045, 5656545, 5857965, 7409619, 7673463, 7919163,
    8201151, 12349365, 12789105, 13198605, 13668585, 37048095, 38367315, 39595815, 41005755,
    41046937, 43869649, 45431773, 123140811, 131608947, 136295319, 205234685, 219348245, 227158865,
    287328559, 307087543, 318022411, 369422433, 394826841, 408885957, 615704055, 658044735, 681476595,
    861985677, 921262629, 954067233, 1436642795, 1535437715, 1590112055, 1847112165, 1974134205, 2044429785,
    2585957031, 2763787887, 2862201699, 4309928385, 4606313145, 4770336165, 12929785155, 13818939435, 14311008495,
    15310507501, 45931522503, 76552537505, 107173552507, 137794567509, 229657612515, 321520657521, 535867762535, 688972837545,
    964561972563, 1607603287605] seed (by decide)

lemma pieces {p E : ℕ} (lo : 944 ≤ p) (hi : p ≤ 219648)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4812593917155 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4822809862815) ∧ (∀ i ∈ b, i ∣ 4822809862815) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4812593917155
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
  have uk : k ≤ 4812593917155 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4812593917156 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 944 ≤ p) (lt : p < q) (hi : q ≤ 219648)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4822809862815 * p + 4812593917155 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4822809862815) ∧ (∀ i ∈ b, i ∣ 4822809862815) ∧ (∀ i ∈ c, i ∣ 4822809862815) := by
  by_cases low : E ≤ 4812593917155 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4822809862815 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4822809862815 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4822809862815}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2411404931407 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2411404931407 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4822809862815) : p * i ∈ (4822809862815 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4822809862815 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 944 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4822809862815 * p * q).properDivisors, d) = 4822809862815 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4822809862815) ∧ (∀ i ∈ b, i ∣ 4822809862815) ∧ (∀ i ∈ c, i ∣ 4822809862815)) :
    Nat.Pseudoperfect (4822809862815 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4822809862815 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4822809862815 < 4822809862815 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4822809862815 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4822809862815 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 944 ≤ p) (lt : p < q)
    (bound : 4822809862815 * p * q < 10 ^ 21) : ¬ Nat.Weird (4822809862815 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4822809862815 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4822809862815 * p * q).divisors, d) = 9635403780288 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4822809862815 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4822809862815 * p * q < ∑ d ∈ (4822809862815 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 10215945342 * (p * q) = 9635403780288 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 944 * p + 944 * q ≤ p * q + 944 * 944 := by
    nlinarith only [lo, show 944 ≤ q from lo.trans lt.le]
  have hi : q ≤ 219648 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4822809862815 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4822809862815 * p + 4812593917155 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 18*u = 18*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 567552519*(p*q)) (v := 535300210016*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p)
    (hd : Nat.Deficient (4822809862815 * p)) : 944 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V349

namespace V373

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p) :
    p.Coprime 5154464409255 := by
  rw [show 5154464409255 = 3^2 * 5 * 7 * 337 * 349 * 373^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 373 → p.Coprime k := by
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
  have c5 : p.Coprime (373^2) := by
    apply Nat.Coprime.pow_right
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5154464409255, d) = 10297999857600 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h373 : (∑ d ∈ ((373 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (373 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5154464409255 = 3^2 * 5 * 7 * 337 * 349 * 373^2 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 349) (373^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (349) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 349 by norm_num),
    h373]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5154464409255 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 5154464409255) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 5154464409255 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 5154464409255 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1365 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 655
  · exact shift (u := 349) {349} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 970
  · exact shift (u := 664) {315, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 992
  · exact shift (u := 686) {337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1028
  · exact shift (u := 722) {349, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1307
  · exact shift (u := 1001) {315, 337, 349} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1343
  · exact shift (u := 1037) {315, 349, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1059) {337, 349, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5154464409255 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1718154803085 5143535448027 :=
  follow [
    1011, 1047, 1119, 1685, 1745, 1865, 2359, 2443, 2611,
    3033, 3141, 3357, 5055, 5235, 5595, 7077, 7329, 7833,
    11795, 12215, 13055, 15165, 15705, 16785, 21231, 21987, 23499,
    35385, 36645, 39165, 106155, 109935, 117495, 117613, 125701, 130177,
    139129, 352839, 377103, 390531, 417387, 588065, 628505, 650885, 695645,
    823291, 879907, 911239, 973903, 1058517, 1131309, 1171593, 1252161, 1764195,
    1885515, 1952655, 2086935, 2469873, 2639721, 2733717, 2921709, 4116455, 4399535,
    4556195, 4869515, 5292585, 5656545, 5857965, 6260805, 7409619, 7919163, 8201151,
    8765127, 12349365, 13198605, 13668585, 14608545, 37048095, 39595815, 41005755, 43825635,
    43869649, 46886473, 48556021, 131608947, 140659419, 145668063, 219348245, 234432365, 242780105,
    307087543, 328205311, 339892147, 394826841, 421978257, 437004189, 658044735, 703297095, 728340315,
    921262629, 984615933, 1019676441, 1535437715, 1641026555, 1699460735, 1974134205, 2109891285, 2185020945,
    2763787887, 2953847799, 3059029323, 4606313145, 4923079665, 5098382205, 13818939435, 14769238995, 15295146615,
    16363379077, 49090137231, 81816895385, 114543653539, 147270411693, 245450686155, 343630960617, 572718267695, 736352058465,
    1030892881851, 1718154803085] seed (by decide)

lemma pieces {p E : ℕ} (lo : 943 ≤ p) (hi : p ≤ 205733)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5143535448027 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5154464409255) ∧ (∀ i ∈ b, i ∣ 5154464409255) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 5143535448027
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
  have uk : k ≤ 5143535448027 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5143535448028 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 943 ≤ p) (lt : p < q) (hi : q ≤ 205733)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5154464409255 * p + 5143535448027 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5154464409255) ∧ (∀ i ∈ b, i ∣ 5154464409255) ∧ (∀ i ∈ c, i ∣ 5154464409255) := by
  by_cases low : E ≤ 5143535448027 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5154464409255 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 5154464409255 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {5154464409255}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2577232204627 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2577232204627 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 5154464409255) : p * i ∈ (5154464409255 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5154464409255 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 943 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5154464409255 * p * q).properDivisors, d) = 5154464409255 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5154464409255) ∧ (∀ i ∈ b, i ∣ 5154464409255) ∧ (∀ i ∈ c, i ∣ 5154464409255)) :
    Nat.Pseudoperfect (5154464409255 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5154464409255 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5154464409255 < 5154464409255 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5154464409255 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5154464409255 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 943 ≤ p) (lt : p < q)
    (bound : 5154464409255 * p * q < 10 ^ 21) : ¬ Nat.Weird (5154464409255 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5154464409255 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5154464409255 * p * q).divisors, d) = 10297999857600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5154464409255 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5154464409255 * p * q < ∑ d ∈ (5154464409255 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 10928960910 * (p * q) = 10297999857600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 943 * p + 943 * q ≤ p * q + 943 * 943 := by
    nlinarith only [lo, show 943 ≤ q from lo.trans lt.le]
  have hi : q ≤ 205733 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5154464409255 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5154464409255 * p + 5143535448027 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 630*u = 630*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 17347557*(p*q)) (v := 16346031520*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 375 ≤ p)
    (hd : Nat.Deficient (5154464409255 * p)) : 943 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V373

def num (r : ℕ) := 27608380800 * (1+r+r^2)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 936 ≤ r)
    (hex : (∑ d ∈ (13818939435 * r^2 * s).properDivisors, d) = 13818939435 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13818939435) ∧ (∀ i ∈ b, i ∣ 13818939435)) :
    Nat.Pseudoperfect (13818939435 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (13818939435 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 13818939435 * r^2 := by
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
  refine ⟨by positivity, (13818939435 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 936 ≤ r) (ls : 936 ≤ s)
    (cap : 13818939435 * r^2 * s < 10^21)
    (hw : Nat.Weird (13818939435 * r^2 * s))
    (proper : ∀ d ∈ (13818939435 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 936^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 77312450 := by
    have h := Nat.mul_le_mul_left (13818939435 * r^2) ls
    linarith only [h, cap]
  have high : s ≤ 82598 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 13818939435 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (13818939435 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 13818939435 * r^2 * s = 13818939435 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 13818939435 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (13818939435 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 13818939435 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13818939435 * r^2 * s < ∑ d ∈ (13818939435 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*13818939435*r^2*s = num r * (s+1) := by linarith only [sig]
  unfold num at he
  have hmin : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have aux {e x y : ℕ} (p : 0 < e) (h : e + 210*x = 210*y) :
        3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact aux (x := 131608947 * r^2*s) (y := 131468480 * (1+r+r^2)*(s+1))
      hpos (by linarith only [he])
  have hmax : E ≤ 13789441047 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

end Deficient373

set_option maxHeartbeats 5000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (349, 1, false), (373, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 937) ∧ ys.length = 2 →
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
  have hx5 : x5 = 373 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 7^e2 * 337^e3 * 349^e4 * 373^e5 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 13818939435 * p * q ∣ 3^e0 * 5^e1 * 7^e2 * 337^e3 * 349^e4 * 373^e5 * p^a * q^b := by
    rw [show 13818939435 = 3^2 * 5 * 7 * 337 * 349 * 373 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 7 he2)) (pow_dvd_pow 337 he3)) (pow_dvd_pow 349 he4)) (pow_dvd_pow 373 he5)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (13818939435 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 13818939435 * p by positivity)
  have pq : p < q := by omega
  have strong := Deficient373.V1.cutoff hp (by omega) hd
  have high := strong.trans pq.le
  have one0 : e0 = 2 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, pow_one, pow_one] at hlt hw hproper
  have impossible (u v w y z : ℕ) (h3 : u ≤ e3) (h4 : v ≤ e4) (h5 : w ≤ e5)
      (h6 : y ≤ a) (h7 : z ≤ b)
      (large : 10^21 ≤ 3^2 * 5 * 7 * 337^u * 349^v * 373^w * 936^y * 936^z) : False := by
    have dp' := (Nat.pow_le_pow_left strong y).trans (Nat.pow_le_pow_right posp h6)
    have dq' := (Nat.pow_le_pow_left high z).trans (Nat.pow_le_pow_right posq h7)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3^2 * 5 * 7) (Nat.pow_le_pow_right (by decide : 0 < 337) h3))
      (Nat.pow_le_pow_right (by decide : 0 < 349) h4))
      (Nat.pow_le_pow_right (by decide : 0 < 373) h5)) dp') dq'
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
    have cut : 936 ≤ p := by
      apply Deficient373.V1.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (13818939435 * p) q,
        lt_mul_of_one_lt_right (show 0 < 13818939435 * p by positivity) hq.one_lt⟩
    exact Deficient373.V1.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 944 ≤ p := by
      apply Deficient373.V337.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4656982589595 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4656982589595 * p by positivity) hq.one_lt⟩
    exact Deficient373.V337.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 944 ≤ p := by
      apply Deficient373.V349.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4822809862815 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4822809862815 * p by positivity) hq.one_lt⟩
    exact Deficient373.V349.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 943 ≤ p := by
      apply Deficient373.V373.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5154464409255 * p) q,
        lt_mul_of_one_lt_right (show 0 < 5154464409255 * p by positivity) hq.one_lt⟩
    exact Deficient373.V373.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient373.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient373.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  exact close_case
