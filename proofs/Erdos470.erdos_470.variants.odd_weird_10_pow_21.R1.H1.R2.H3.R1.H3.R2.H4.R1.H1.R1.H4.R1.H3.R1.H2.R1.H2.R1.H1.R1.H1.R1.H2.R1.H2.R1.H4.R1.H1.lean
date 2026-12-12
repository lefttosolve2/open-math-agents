import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p) :
    p.Coprime 13739747805 := by
  rw [show 13739747805 = 3^2 * 5 * 7 * 337 * 347 * 373 by decide]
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
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 13739747805, d) = 27450618624 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 13739747805 = 3^2 * 5 * 7 * 337 * 347 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 347 by norm_num),
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 13739747805 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 13739747805) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 13739747805 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 13739747805 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1363 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1026
  · exact shift (u := 720) {347, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1341
  · exact shift (u := 1035) {315, 347, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1057) {337, 347, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 13739747805 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 4579915935 13710870501 :=
  follow [
    1011, 1041, 1119, 1685, 1735, 1865, 2359, 2429, 2611,
    3033, 3123, 3357, 5055, 5205, 5595, 7077, 7287, 7833,
    11795, 12145, 13055, 15165, 15615, 16785, 21231, 21861, 23499,
    35385, 36435, 39165, 106155, 109305, 116939, 117495, 125701, 129431,
    350817, 377103, 388293, 584695, 628505, 647155, 818573, 879907, 906017,
    1052451, 1131309, 1164879, 1754085, 1885515, 1941465, 2455719, 2639721, 2718051,
    4092865, 4399535, 4530085, 5262255, 5656545, 5824395, 7367157, 7919163, 8154153,
    12278595, 13198605, 13590255, 36835785, 39595815, 40770765, 43618247, 130854741, 218091235,
    305327729, 392564223, 654273705, 915983187, 1526638645, 1962821115, 2747949561, 4579915935] seed (by decide)

lemma pieces {p E : ℕ} (lo : 951 ≤ p) (hi : p ≤ 76531587)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13710870501 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13739747805) ∧ (∀ i ∈ b, i ∣ 13739747805) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 13710870501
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
  have uk : k ≤ 13710870501 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 13710870502 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 951 ≤ p) (lt : p < q) (hi : q ≤ 76531587)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13739747805 * p + 13710870501 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13739747805) ∧ (∀ i ∈ b, i ∣ 13739747805) ∧ (∀ i ∈ c, i ∣ 13739747805) := by
  by_cases low : E ≤ 13710870501 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 13739747805 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 13739747805 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {13739747805}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 6869873902 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 6869873902 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 13739747805) : p * i ∈ (13739747805 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 13739747805 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 951 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (13739747805 * p * q).properDivisors, d) = 13739747805 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13739747805) ∧ (∀ i ∈ b, i ∣ 13739747805) ∧ (∀ i ∈ c, i ∣ 13739747805)) :
    Nat.Pseudoperfect (13739747805 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (13739747805 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 13739747805 < 13739747805 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 13739747805 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (13739747805 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 951 ≤ p) (lt : p < q)
    (bound : 13739747805 * p * q < 10 ^ 21) : ¬ Nat.Weird (13739747805 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (13739747805 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (13739747805 * p * q).divisors, d) = 27450618624 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 13739747805 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13739747805 * p * q < ∑ d ∈ (13739747805 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 28876986 * (p * q) = 27450618624 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 951 * p + 951 * q ≤ p * q + 951 * 951 := by
    nlinarith only [lo, show 951 ≤ q from lo.trans lt.le]
  have hi : q ≤ 76531587 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 13739747805 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 13739747805 * p + 13710870501 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 18*u = 18*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 1604277*(p*q)) (v := 1525034368*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (_hp : p.Prime) (hl : 951 ≤ p)
    (_hd : Nat.Deficient (13739747805 * p)) : 951 ≤ p := hl

end V1

namespace V337

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p) :
    p.Coprime 4630295010285 := by
  rw [show 4630295010285 = 3^2 * 5 * 7 * 337^2 * 347 * 373 by decide]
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
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4630295010285, d) = 9250939691136 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h337 : (∑ d ∈ ((337 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (337 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4630295010285 = 3^2 * 5 * 7 * 337^2 * 347 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2 * 347) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    h337,
    sigma_prime (show Nat.Prime 347 by norm_num),
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4630295010285 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4630295010285) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4630295010285 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4630295010285 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1363 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1026
  · exact shift (u := 720) {347, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1341
  · exact shift (u := 1035) {315, 347, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1057) {337, 347, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4630295010285 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1543431670095 4620644680533 :=
  follow [
    1011, 1041, 1119, 1685, 1735, 1865, 2359, 2429, 2611,
    3033, 3123, 3357, 5055, 5205, 5595, 7077, 7287, 7833,
    11795, 12145, 13055, 15165, 15615, 16785, 21231, 21861, 23499,
    35385, 36435, 39165, 106155, 109305, 113569, 116939, 117495, 125701,
    129431, 340707, 350817, 377103, 388293, 567845, 584695, 628505, 647155,
    794983, 818573, 879907, 906017, 1022121, 1052451, 1131309, 1164879, 1703535,
    1754085, 1885515, 1941465, 2384949, 2455719, 2639721, 2718051, 3974915, 4092865,
    4399535, 4530085, 5110605, 5262255, 5656545, 5824395, 7154847, 7367157, 7919163,
    8154153, 11924745, 12278595, 13198605, 13590255, 35774235, 36835785, 39408443, 39595815,
    40770765, 42361237, 43618247, 118225329, 127083711, 130854741, 197042215, 211806185, 218091235,
    275859101, 296528659, 305327729, 354675987, 381251133, 392564223, 591126645, 635418555, 654273705,
    827577303, 889585977, 915983187, 1379295505, 1482643295, 1526638645, 1773379935, 1906255665, 1962821115,
    2482731909, 2668757931, 2747949561, 4137886515, 4447929885, 4579915935, 12413659545, 13343789655, 13739747805,
    14699349239, 44098047717, 73496746195, 102895444673, 132294143151, 220490238585, 308686334019, 514477223365, 661470715755,
    926059002057, 1543431670095] seed (by decide)

lemma pieces {p E : ℕ} (lo : 959 ≤ p) (hi : p ≤ 225202)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4620644680533 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4630295010285) ∧ (∀ i ∈ b, i ∣ 4630295010285) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4620644680533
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
  have uk : k ≤ 4620644680533 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4620644680534 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 959 ≤ p) (lt : p < q) (hi : q ≤ 225202)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4630295010285 * p + 4620644680533 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4630295010285) ∧ (∀ i ∈ b, i ∣ 4630295010285) ∧ (∀ i ∈ c, i ∣ 4630295010285) := by
  by_cases low : E ≤ 4620644680533 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4630295010285 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4630295010285 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4630295010285}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2315147505142 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2315147505142 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4630295010285) : p * i ∈ (4630295010285 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4630295010285 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 959 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4630295010285 * p * q).properDivisors, d) = 4630295010285 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4630295010285) ∧ (∀ i ∈ b, i ∣ 4630295010285) ∧ (∀ i ∈ c, i ∣ 4630295010285)) :
    Nat.Pseudoperfect (4630295010285 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4630295010285 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4630295010285 < 4630295010285 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4630295010285 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4630295010285 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 959 ≤ p) (lt : p < q)
    (bound : 4630295010285 * p * q < 10 ^ 21) : ¬ Nat.Weird (4630295010285 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4630295010285 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4630295010285 * p * q).divisors, d) = 9250939691136 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4630295010285 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4630295010285 * p * q < ∑ d ∈ (4630295010285 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 9650329434 * (p * q) = 9250939691136 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 959 * p + 959 * q ≤ p * q + 959 * 959 := by
    nlinarith only [lo, show 959 ≤ q from lo.trans lt.le]
  have hi : q ≤ 225202 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4630295010285 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4630295010285 * p + 4620644680533 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 18*u = 18*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 536129413*(p*q)) (v := 513941093952*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p)
    (hd : Nat.Deficient (4630295010285 * p)) : 959 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V337

namespace V347

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p) :
    p.Coprime 4767692488335 := by
  rw [show 4767692488335 = 3^2 * 5 * 7 * 337 * 347^2 * 373 by decide]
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
  have c4 : p.Coprime (347^2) := by
    apply Nat.Coprime.pow_right
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (373) := by
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4767692488335, d) = 9525443543616 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h347 : (∑ d ∈ ((347 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (347 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4767692488335 = 3^2 * 5 * 7 * 337 * 347^2 * 373 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347^2) (373) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    h347,
    sigma_prime (show Nat.Prime 373 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4767692488335 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4767692488335) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4767692488335 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4767692488335 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1363 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1026
  · exact shift (u := 720) {347, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1341
  · exact shift (u := 1035) {315, 347, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1057) {337, 347, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4767692488335 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1589230829445 4757751054963 :=
  follow [
    1011, 1041, 1119, 1685, 1735, 1865, 2359, 2429, 2611,
    3033, 3123, 3357, 5055, 5205, 5595, 7077, 7287, 7833,
    11795, 12145, 13055, 15165, 15615, 16785, 21231, 21861, 23499,
    35385, 36435, 39165, 106155, 109305, 116939, 117495, 120409, 125701,
    129431, 350817, 361227, 377103, 388293, 584695, 602045, 628505, 647155,
    818573, 842863, 879907, 906017, 1052451, 1083681, 1131309, 1164879, 1754085,
    1806135, 1885515, 1941465, 2455719, 2528589, 2639721, 2718051, 4092865, 4214315,
    4399535, 4530085, 5262255, 5418405, 5656545, 5824395, 7367157, 7585767, 7919163,
    8154153, 12278595, 12642945, 13198605, 13590255, 36835785, 37928835, 39595815, 40577833,
    40770765, 43618247, 44912557, 121733499, 130854741, 134737671, 202889165, 218091235, 224562785,
    284044831, 305327729, 314387899, 365200497, 392564223, 404213013, 608667495, 654273705, 673688355,
    852134493, 915983187, 943163697, 1420224155, 1526638645, 1571939495, 1826002485, 1962821115, 2021065065,
    2556403479, 2747949561, 2829491091, 4260672465, 4579915935, 4715818485, 12782017395, 13739747805, 14147455455,
    15135531709, 45406595127, 75677658545, 105948721963, 136219785381, 227032975635, 317846165889, 529743609815, 681098926905,
    953538497667, 1589230829445] seed (by decide)

lemma pieces {p E : ℕ} (lo : 959 ≤ p) (hi : p ≤ 218712)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4757751054963 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4767692488335) ∧ (∀ i ∈ b, i ∣ 4767692488335) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4757751054963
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
  have uk : k ≤ 4757751054963 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4757751054964 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 959 ≤ p) (lt : p < q) (hi : q ≤ 218712)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4767692488335 * p + 4757751054963 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4767692488335) ∧ (∀ i ∈ b, i ∣ 4767692488335) ∧ (∀ i ∈ c, i ∣ 4767692488335) := by
  by_cases low : E ≤ 4757751054963 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4767692488335 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4767692488335 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4767692488335}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2383846244167 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2383846244167 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4767692488335) : p * i ∈ (4767692488335 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4767692488335 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 959 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4767692488335 * p * q).properDivisors, d) = 4767692488335 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4767692488335) ∧ (∀ i ∈ b, i ∣ 4767692488335) ∧ (∀ i ∈ c, i ∣ 4767692488335)) :
    Nat.Pseudoperfect (4767692488335 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4767692488335 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4767692488335 < 4767692488335 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4767692488335 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4767692488335 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 959 ≤ p) (lt : p < q)
    (bound : 4767692488335 * p * q < 10 ^ 21) : ¬ Nat.Weird (4767692488335 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4767692488335 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4767692488335 * p * q).divisors, d) = 9525443543616 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4767692488335 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4767692488335 * p * q < ∑ d ∈ (4767692488335 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 9941433054 * (p * q) = 9525443543616 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 959 * p + 959 * q ≤ p * q + 959 * 959 := by
    nlinarith only [lo, show 959 ≤ q from lo.trans lt.le]
  have hi : q ≤ 218712 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4767692488335 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4767692488335 * p + 4757751054963 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 42*u = 42*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 236700787*(p*q)) (v := 226796274848*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p)
    (hd : Nat.Deficient (4767692488335 * p)) : 959 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V347

namespace V373

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p) :
    p.Coprime 5124925931265 := by
  rw [show 5124925931265 = 3^2 * 5 * 7 * 337 * 347 * 373^2 by decide]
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
  have c4 : p.Coprime (347) := by
    exact h 347 (by decide) (by decide)
  have c5 : p.Coprime (373^2) := by
    apply Nat.Coprime.pow_right
    exact h 373 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5124925931265, d) = 10239154144128 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h373 : (∑ d ∈ ((373 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (373 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5124925931265 = 3^2 * 5 * 7 * 337 * 347 * 373^2 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 347) (373^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (347) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 347 by norm_num),
    h373]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5124925931265 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 5124925931265) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 5124925931265 ∧ 105 < x ∧ x ≤ 373)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 5124925931265 ∧ x ≤ 373 := by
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
lemma seed : covers 318 373 1363 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 653
  · exact shift (u := 347) {347} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 679
  · exact shift (u := 373) {373} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 968
  · exact shift (u := 662) {315, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 990
  · exact shift (u := 684) {337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 994
  · exact shift (u := 688) {315, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1016
  · exact shift (u := 710) {337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1026
  · exact shift (u := 720) {347, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1305
  · exact shift (u := 999) {315, 337, 347} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1331
  · exact shift (u := 1025) {315, 337, 373} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1341
  · exact shift (u := 1035) {315, 347, 373} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1057) {337, 347, 373} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5124925931265 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1708308643755 5114228212545 :=
  follow [
    1011, 1041, 1119, 1685, 1735, 1865, 2359, 2429, 2611,
    3033, 3123, 3357, 5055, 5205, 5595, 7077, 7287, 7833,
    11795, 12145, 13055, 15165, 15615, 16785, 21231, 21861, 23499,
    35385, 36435, 39165, 106155, 109305, 116939, 117495, 125701, 129431,
    139129, 350817, 377103, 388293, 417387, 584695, 628505, 647155, 695645,
    818573, 879907, 906017, 973903, 1052451, 1131309, 1164879, 1252161, 1754085,
    1885515, 1941465, 2086935, 2455719, 2639721, 2718051, 2921709, 4092865, 4399535,
    4530085, 4869515, 5262255, 5656545, 5824395, 6260805, 7367157, 7919163, 8154153,
    8765127, 12278595, 13198605, 13590255, 14608545, 36835785, 39595815, 40770765, 43618247,
    43825635, 46886473, 48277763, 130854741, 140659419, 144833289, 218091235, 234432365, 241388815,
    305327729, 328205311, 337944341, 392564223, 421978257, 434499867, 654273705, 703297095, 724166445,
    915983187, 984615933, 1013833023, 1526638645, 1641026555, 1689721705, 1962821115, 2109891285, 2172499335,
    2747949561, 2953847799, 3041499069, 4579915935, 4923079665, 5069165115, 13739747805, 14769238995, 15207495345,
    16269606131, 48808818393, 81348030655, 113887242917, 146426455179, 244044091965, 341661728751, 569436214585, 732132275895,
    1024985186253, 1708308643755] seed (by decide)

lemma pieces {p E : ℕ} (lo : 958 ≤ p) (hi : p ≤ 203679)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5114228212545 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5124925931265) ∧ (∀ i ∈ b, i ∣ 5124925931265) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 5114228212545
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
  have uk : k ≤ 5114228212545 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5114228212546 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 958 ≤ p) (lt : p < q) (hi : q ≤ 203679)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5124925931265 * p + 5114228212545 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5124925931265) ∧ (∀ i ∈ b, i ∣ 5124925931265) ∧ (∀ i ∈ c, i ∣ 5124925931265) := by
  by_cases low : E ≤ 5114228212545 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5124925931265 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 5124925931265 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {5124925931265}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2562462965632 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2562462965632 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 5124925931265) : p * i ∈ (5124925931265 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5124925931265 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 958 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5124925931265 * p * q).properDivisors, d) = 5124925931265 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5124925931265) ∧ (∀ i ∈ b, i ∣ 5124925931265) ∧ (∀ i ∈ c, i ∣ 5124925931265)) :
    Nat.Pseudoperfect (5124925931265 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5124925931265 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5124925931265 < 5124925931265 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5124925931265 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5124925931265 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 958 ≤ p) (lt : p < q)
    (bound : 5124925931265 * p * q < 10 ^ 21) : ¬ Nat.Weird (5124925931265 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5124925931265 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5124925931265 * p * q).divisors, d) = 10239154144128 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5124925931265 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5124925931265 * p * q < ∑ d ∈ (5124925931265 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 10697718402 * (p * q) = 10239154144128 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 958 * p + 958 * q ≤ p * q + 958 * 958 := by
    nlinarith only [lo, show 958 ≤ q from lo.trans lt.le]
  have hi : q ≤ 203679 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5124925931265 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5124925931265 * p + 5114228212545 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 126*u = 126*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 84902527*(p*q)) (v := 81263128128*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 951 ≤ p)
    (hd : Nat.Deficient (5124925931265 * p)) : 958 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V373

def num (r : ℕ) := 27450618624 * (1+r+r^2)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 951 ≤ r)
    (hex : (∑ d ∈ (13739747805 * r^2 * s).properDivisors, d) = 13739747805 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13739747805) ∧ (∀ i ∈ b, i ∣ 13739747805)) :
    Nat.Pseudoperfect (13739747805 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (13739747805 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 13739747805 * r^2 := by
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
  refine ⟨by positivity, (13739747805 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 951 ≤ r) (ls : 951 ≤ s)
    (cap : 13739747805 * r^2 * s < 10^21)
    (hw : Nat.Weird (13739747805 * r^2 * s))
    (proper : ∀ d ∈ (13739747805 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 951^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 76531587 := by
    have h := Nat.mul_le_mul_left (13739747805 * r^2) ls
    linarith only [h, cap]
  have high : s ≤ 80474 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 13739747805 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (13739747805 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 13739747805 * r^2 * s = 13739747805 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 13739747805 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (13739747805 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 13739747805 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13739747805 * r^2 * s < ∑ d ∈ (13739747805 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*13739747805*r^2*s = num r * (s+1) := by linarith only [sig]
  unfold num at he
  have hmin : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have aux {e x y : ℕ} (p : 0 < e) (h : e + 18*x = 18*y) :
        3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact aux (x := 1526638645 * r^2*s) (y := 1525034368 * (1+r+r^2)*(s+1))
      hpos (by linarith only [he])
  have hmax : E ≤ 13710870501 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

end Deficient373

set_option maxHeartbeats 5000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (347, 1, false), (373, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 951) ∧ ys.length = 2 →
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
  have hx5 : x5 = 373 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 7^e2 * 337^e3 * 347^e4 * 373^e5 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 13739747805 * p * q ∣ 3^e0 * 5^e1 * 7^e2 * 337^e3 * 347^e4 * 373^e5 * p^a * q^b := by
    rw [show 13739747805 = 3^2 * 5 * 7 * 337 * 347 * 373 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 7 he2)) (pow_dvd_pow 337 he3)) (pow_dvd_pow 347 he4)) (pow_dvd_pow 373 he5)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (13739747805 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 13739747805 * p by positivity)
  have pq : p < q := by omega
  have strong := Deficient373.V1.cutoff hp lo hd
  have high := strong.trans pq.le
  have one0 : e0 = 2 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, pow_one, pow_one] at hlt hw hproper
  have impossible (u v w y z : ℕ) (h3 : u ≤ e3) (h4 : v ≤ e4) (h5 : w ≤ e5)
      (h6 : y ≤ a) (h7 : z ≤ b)
      (large : 10^21 ≤ 3^2 * 5 * 7 * 337^u * 347^v * 373^w * 951^y * 951^z) : False := by
    have dp' := (Nat.pow_le_pow_left strong y).trans (Nat.pow_le_pow_right posp h6)
    have dq' := (Nat.pow_le_pow_left high z).trans (Nat.pow_le_pow_right posq h7)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3^2 * 5 * 7) (Nat.pow_le_pow_right (by decide : 0 < 337) h3))
      (Nat.pow_le_pow_right (by decide : 0 < 347) h4))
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
    have cut : 951 ≤ p := by
      apply Deficient373.V1.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (13739747805 * p) q,
        lt_mul_of_one_lt_right (show 0 < 13739747805 * p by positivity) hq.one_lt⟩
    exact Deficient373.V1.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 959 ≤ p := by
      apply Deficient373.V337.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4630295010285 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4630295010285 * p by positivity) hq.one_lt⟩
    exact Deficient373.V337.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 959 ≤ p := by
      apply Deficient373.V347.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4767692488335 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4767692488335 * p by positivity) hq.one_lt⟩
    exact Deficient373.V347.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 958 ≤ p := by
      apply Deficient373.V373.cutoff hp lo
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5124925931265 * p) q,
        lt_mul_of_one_lt_right (show 0 < 5124925931265 * p by positivity) hq.one_lt⟩
    exact Deficient373.V373.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient373.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient373.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  exact close_case
