import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Adapts my divisor blocks in PR 272036 to two separated intervals.
-- The excess is a multiple of a divisor of twice the prefix. It
-- cannot fall in [307,317]. When a quotient falls in the gap,
-- move twelve units of that digit back to the remainder.

namespace Deficient367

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p) :
    p.Coprime 13986239715 := by
  rw [show 13986239715 = 3^2 * 5 * 7 * 337 * 359 * 367 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 367 → p.Coprime k := by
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
  have c4 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  have c5 : p.Coprime (367) := by
    exact h 367 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 13986239715, d) = 27941621760 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 13986239715 = 3^2 * 5 * 7 * 337 * 359 * 367 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 359) (367) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 359 by norm_num),
    sigma_prime (show Nat.Prime 367 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 13986239715 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 13986239715) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 13986239715 ∧ 105 < x ∧ x ≤ 367)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 13986239715 ∧ x ≤ 367 := by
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
lemma seed : covers 318 367 1369 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 673
  · exact shift (u := 367) {367} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 988
  · exact shift (u := 682) {315, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1010
  · exact shift (u := 704) {337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1032
  · exact shift (u := 726) {359, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1325
  · exact shift (u := 1019) {315, 337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1347
  · exact shift (u := 1041) {315, 359, 367} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1063) {337, 359, 367} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 13986239715 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 4662079905 13955381727 :=
  follow [
    1011, 1077, 1101, 1685, 1795, 1835, 2359, 2513, 2569,
    3033, 3231, 3303, 5055, 5385, 5505, 7077, 7539, 7707,
    11795, 12565, 12845, 15165, 16155, 16515, 21231, 22617, 23121,
    35385, 37695, 38535, 106155, 113085, 115605, 120983, 123679, 131753,
    362949, 371037, 395259, 604915, 618395, 658765, 846881, 865753, 922271,
    1088847, 1113111, 1185777, 1814745, 1855185, 1976295, 2540643, 2597259, 2766813,
    4234405, 4328765, 4611355, 5444235, 5565555, 5928885, 7621929, 7791777, 8300439,
    12703215, 12986295, 13834065, 38109645, 38958885, 41502195, 44400761, 133202283, 222003805,
    310805327, 399606849, 666011415, 932415981, 1554026635, 1998034245, 2797247943, 4662079905] seed (by decide)

lemma pieces {p E : ℕ} (lo : 906 ≤ p) (hi : p ≤ 78917048)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13955381727 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13986239715) ∧ (∀ i ∈ b, i ∣ 13986239715) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 13955381727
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
  have uk : k ≤ 13955381727 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 13955381728 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 906 ≤ p) (lt : p < q) (hi : q ≤ 78917048)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 13986239715 * p + 13955381727 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13986239715) ∧ (∀ i ∈ b, i ∣ 13986239715) ∧ (∀ i ∈ c, i ∣ 13986239715) := by
  by_cases low : E ≤ 13955381727 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 13986239715 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 13986239715 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {13986239715}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 6993119857 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 6993119857 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 13986239715) : p * i ∈ (13986239715 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 13986239715 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 906 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (13986239715 * p * q).properDivisors, d) = 13986239715 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 13986239715) ∧ (∀ i ∈ b, i ∣ 13986239715) ∧ (∀ i ∈ c, i ∣ 13986239715)) :
    Nat.Pseudoperfect (13986239715 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (13986239715 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 13986239715 < 13986239715 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 13986239715 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (13986239715 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 906 ≤ p) (lt : p < q)
    (bound : 13986239715 * p * q < 10 ^ 21) : ¬ Nat.Weird (13986239715 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (13986239715 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (13986239715 * p * q).divisors, d) = 27941621760 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 13986239715 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13986239715 * p * q < ∑ d ∈ (13986239715 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 30857670 * (p * q) = 27941621760 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 906 * p + 906 * q ≤ p * q + 906 * 906 := by
    nlinarith only [lo, show 906 ≤ q from lo.trans lt.le]
  have hi : q ≤ 78917048 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 13986239715 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 13986239715 * p + 13955381727 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 90*u = 90*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 342863*(p*q)) (v := 310462464*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p)
    (hd : Nat.Deficient (13986239715 * p)) : 906 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V337

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p) :
    p.Coprime 4713362783955 := by
  rw [show 4713362783955 = 3^2 * 5 * 7 * 337^2 * 359 * 367 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 367 → p.Coprime k := by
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
  have c4 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  have c5 : p.Coprime (367) := by
    exact h 367 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 4713362783955, d) = 9416409200640 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h337 : (∑ d ∈ ((337 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (337 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 4713362783955 = 3^2 * 5 * 7 * 337^2 * 359 * 367 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2 * 359) (367) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337^2) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    h337,
    sigma_prime (show Nat.Prime 359 by norm_num),
    sigma_prime (show Nat.Prime 367 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 4713362783955 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 4713362783955) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 4713362783955 ∧ 105 < x ∧ x ≤ 367)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 4713362783955 ∧ x ≤ 367 := by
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
lemma seed : covers 318 367 1369 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 673
  · exact shift (u := 367) {367} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 988
  · exact shift (u := 682) {315, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1010
  · exact shift (u := 704) {337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1032
  · exact shift (u := 726) {359, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1325
  · exact shift (u := 1019) {315, 337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1347
  · exact shift (u := 1041) {315, 359, 367} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1063) {337, 359, 367} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 4713362783955 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1571120927985 4703046416367 :=
  follow [
    1011, 1077, 1101, 1685, 1795, 1835, 2359, 2513, 2569,
    3033, 3231, 3303, 5055, 5385, 5505, 7077, 7539, 7707,
    11795, 12565, 12845, 15165, 16155, 16515, 21231, 22617, 23121,
    35385, 37695, 38535, 106155, 113085, 113569, 115605, 120983, 123679,
    131753, 340707, 362949, 371037, 395259, 567845, 604915, 618395, 658765,
    794983, 846881, 865753, 922271, 1022121, 1088847, 1113111, 1185777, 1703535,
    1814745, 1855185, 1976295, 2384949, 2540643, 2597259, 2766813, 3974915, 4234405,
    4328765, 4611355, 5110605, 5444235, 5565555, 5928885, 7154847, 7621929, 7791777,
    8300439, 11924745, 12703215, 12986295, 13834065, 35774235, 38109645, 38958885, 40771271,
    41502195, 41679823, 44400761, 122313813, 125039469, 133202283, 203856355, 208399115, 222003805,
    285398897, 291758761, 310805327, 366941439, 375118407, 399606849, 611569065, 625197345, 666011415,
    856196691, 875276283, 932415981, 1426994485, 1458793805, 1554026635, 1834707195, 1875592035, 1998034245,
    2568590073, 2625828849, 2797247943, 4280983455, 4376381415, 4662079905, 12842950365, 13129144245, 13986239715,
    14963056457, 44889169371, 74815282285, 104741395199, 134667508113, 224445846855, 314224185597, 523706975995, 673337540565,
    942672556791, 1571120927985] seed (by decide)

lemma pieces {p E : ℕ} (lo : 913 ≤ p) (hi : p ≤ 232379)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4703046416367 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 4713362783955) ∧ (∀ i ∈ b, i ∣ 4713362783955) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 4703046416367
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
  have uk : k ≤ 4703046416367 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 4703046416368 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 913 ≤ p) (lt : p < q) (hi : q ≤ 232379)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 4713362783955 * p + 4703046416367 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4713362783955) ∧ (∀ i ∈ b, i ∣ 4713362783955) ∧ (∀ i ∈ c, i ∣ 4713362783955) := by
  by_cases low : E ≤ 4703046416367 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 4713362783955 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 4713362783955 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {4713362783955}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2356681391977 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2356681391977 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 4713362783955) : p * i ∈ (4713362783955 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 4713362783955 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 913 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (4713362783955 * p * q).properDivisors, d) = 4713362783955 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 4713362783955) ∧ (∀ i ∈ b, i ∣ 4713362783955) ∧ (∀ i ∈ c, i ∣ 4713362783955)) :
    Nat.Pseudoperfect (4713362783955 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (4713362783955 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 4713362783955 < 4713362783955 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 4713362783955 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (4713362783955 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 913 ≤ p) (lt : p < q)
    (bound : 4713362783955 * p * q < 10 ^ 21) : ¬ Nat.Weird (4713362783955 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (4713362783955 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (4713362783955 * p * q).divisors, d) = 9416409200640 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 4713362783955 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 4713362783955 * p * q < ∑ d ∈ (4713362783955 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 10316367270 * (p * q) = 9416409200640 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 913 * p + 913 * q ≤ p * q + 913 * 913 := by
    nlinarith only [lo, show 913 ≤ q from lo.trans lt.le]
  have hi : q ≤ 232379 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 4713362783955 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 4713362783955 * p + 4703046416367 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 90*u = 90*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 114626303*(p*q)) (v := 104626768896*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p)
    (hd : Nat.Deficient (4713362783955 * p)) : 913 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V337

namespace V359

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p) :
    p.Coprime 5021060057685 := by
  rw [show 5021060057685 = 3^2 * 5 * 7 * 337 * 359^2 * 367 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 367 → p.Coprime k := by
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
  have c4 : p.Coprime (359^2) := by
    apply Nat.Coprime.pow_right
    exact h 359 (by decide) (by decide)
  have c5 : p.Coprime (367) := by
    exact h 367 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5021060057685, d) = 10031119827456 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h359 : (∑ d ∈ ((359 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (359 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5021060057685 = 3^2 * 5 * 7 * 337 * 359^2 * 367 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 359^2) (367) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (359^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    h359,
    sigma_prime (show Nat.Prime 367 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5021060057685 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 5021060057685) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 5021060057685 ∧ 105 < x ∧ x ≤ 367)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 5021060057685 ∧ x ≤ 367 := by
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
lemma seed : covers 318 367 1369 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 673
  · exact shift (u := 367) {367} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 988
  · exact shift (u := 682) {315, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1010
  · exact shift (u := 704) {337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1032
  · exact shift (u := 726) {359, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1325
  · exact shift (u := 1019) {315, 337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1347
  · exact shift (u := 1041) {315, 359, 367} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1063) {337, 359, 367} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5021060057685 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1673686685895 5010059769453 :=
  follow [
    1011, 1077, 1101, 1685, 1795, 1835, 2359, 2513, 2569,
    3033, 3231, 3303, 5055, 5385, 5505, 7077, 7539, 7707,
    11795, 12565, 12845, 15165, 16155, 16515, 21231, 22617, 23121,
    35385, 37695, 38535, 106155, 113085, 115605, 120983, 123679, 128881,
    131753, 362949, 371037, 386643, 395259, 604915, 618395, 644405, 658765,
    846881, 865753, 902167, 922271, 1088847, 1113111, 1159929, 1185777, 1814745,
    1855185, 1933215, 1976295, 2540643, 2597259, 2706501, 2766813, 4234405, 4328765,
    4510835, 4611355, 5444235, 5565555, 5799645, 5928885, 7621929, 7791777, 8119503,
    8300439, 12703215, 12986295, 13532505, 13834065, 38109645, 38958885, 40597515, 41502195,
    43432897, 44400761, 47299327, 130298691, 133202283, 141897981, 217164485, 222003805, 236496635,
    304030279, 310805327, 331095289, 390896073, 399606849, 425693943, 651493455, 666011415, 709489905,
    912090837, 932415981, 993285867, 1520151395, 1554026635, 1655476445, 1954480365, 1998034245, 2128469715,
    2736272511, 2797247943, 2979857601, 4560454185, 4662079905, 4966429335, 13681362555, 13986239715, 14899288005,
    15939873199, 47819619597, 79699365995, 111579112393, 143458858791, 239098097985, 334737337179, 557895561965, 717294293955,
    1004212011537, 1673686685895] seed (by decide)

lemma pieces {p E : ℕ} (lo : 912 ≤ p) (hi : p ≤ 218378)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5010059769453 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5021060057685) ∧ (∀ i ∈ b, i ∣ 5021060057685) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 5010059769453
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
  have uk : k ≤ 5010059769453 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5010059769454 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 912 ≤ p) (lt : p < q) (hi : q ≤ 218378)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5021060057685 * p + 5010059769453 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5021060057685) ∧ (∀ i ∈ b, i ∣ 5021060057685) ∧ (∀ i ∈ c, i ∣ 5021060057685) := by
  by_cases low : E ≤ 5010059769453 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5021060057685 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 5021060057685 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {5021060057685}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2510530028842 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2510530028842 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 5021060057685) : p * i ∈ (5021060057685 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5021060057685 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 912 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5021060057685 * p * q).properDivisors, d) = 5021060057685 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5021060057685) ∧ (∀ i ∈ b, i ∣ 5021060057685) ∧ (∀ i ∈ c, i ∣ 5021060057685)) :
    Nat.Pseudoperfect (5021060057685 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5021060057685 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5021060057685 < 5021060057685 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5021060057685 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5021060057685 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 912 ≤ p) (lt : p < q)
    (bound : 5021060057685 * p * q < 10 ^ 21) : ¬ Nat.Weird (5021060057685 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5021060057685 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5021060057685 * p * q).divisors, d) = 10031119827456 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5021060057685 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5021060057685 * p * q < ∑ d ∈ (5021060057685 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 11000287914 * (p * q) = 10031119827456 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 912 * p + 912 * q ≤ p * q + 912 * 912 := by
    nlinarith only [lo, show 912 ≤ q from lo.trans lt.le]
  have hi : q ≤ 218378 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5021060057685 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5021060057685 * p + 5010059769453 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 42*u = 42*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 261911617*(p*q)) (v := 238836186368*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p)
    (hd : Nat.Deficient (5021060057685 * p)) : 912 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V359

namespace V367

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p) :
    p.Coprime 5132949975405 := by
  rw [show 5132949975405 = 3^2 * 5 * 7 * 337 * 359 * 367^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 367 → p.Coprime k := by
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
  have c4 : p.Coprime (359) := by
    exact h 359 (by decide) (by decide)
  have c5 : p.Coprime (367^2) := by
    apply Nat.Coprime.pow_right
    exact h 367 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 5132949975405, d) = 10254651114240 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h367 : (∑ d ∈ ((367 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (367 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 5132949975405 = 3^2 * 5 * 7 * 337 * 359 * 367^2 by decide,
    (show Nat.Coprime (3^2 * 5 * 7 * 337 * 359) (367^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7 * 337) (359) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5 * 7) (337) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 5) (7) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (5) by decide).sum_divisors_mul,
    h3,
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 337 by norm_num),
    sigma_prime (show Nat.Prime 359 by norm_num),
    h367]
  norm_num [Finset.sum_range_succ]

def covers (low m k : ℕ) : Prop :=
  ∀ r : ℕ, low ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 5132949975405 ∧ x ≤ m

lemma grow {low m k d : ℕ} (prev : covers low m k) (large : m < d)
    (div : d ∣ 5132949975405) (gap : d + low ≤ k + 1) : covers low d (k + d) := by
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

lemma shift {r u : ℕ} (s : Finset ℕ) (h : ∀ x ∈ s, x ∣ 5132949975405 ∧ 105 < x ∧ x ≤ 367)
    (total : (∑ x ∈ s, x) = u) (lo : u + 3 ≤ r) (hi : r ≤ u + 306) :
    ∃ a : Finset ℕ, (∑ x ∈ a, x) = r ∧ ∀ x ∈ a, x ∣ 5132949975405 ∧ x ≤ 367 := by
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
lemma seed : covers 318 367 1369 := by
  intro r lo hi
  by_cases h0 : r ≤ 621
  · exact shift (u := 315) {315} (by decide) (by decide) (by omega) (by omega)
  by_cases h1 : r ≤ 643
  · exact shift (u := 337) {337} (by decide) (by decide) (by omega) (by omega)
  by_cases h2 : r ≤ 665
  · exact shift (u := 359) {359} (by decide) (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 673
  · exact shift (u := 367) {367} (by decide) (by decide) (by omega) (by omega)
  by_cases h4 : r ≤ 958
  · exact shift (u := 652) {315, 337} (by decide) (by decide) (by omega) (by omega)
  by_cases h5 : r ≤ 980
  · exact shift (u := 674) {315, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h6 : r ≤ 988
  · exact shift (u := 682) {315, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h7 : r ≤ 1002
  · exact shift (u := 696) {337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h8 : r ≤ 1010
  · exact shift (u := 704) {337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h9 : r ≤ 1032
  · exact shift (u := 726) {359, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h10 : r ≤ 1317
  · exact shift (u := 1011) {315, 337, 359} (by decide) (by decide) (by omega) (by omega)
  by_cases h11 : r ≤ 1325
  · exact shift (u := 1019) {315, 337, 367} (by decide) (by decide) (by omega) (by omega)
  by_cases h12 : r ≤ 1347
  · exact shift (u := 1041) {315, 359, 367} (by decide) (by decide) (by omega) (by omega)
  exact shift (u := 1063) {337, 359, 367} (by decide) (by decide) (by omega) (by omega)

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 5132949975405 ∧ d+318 ≤ total+1) &&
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
lemma block : covers 318 1710983325135 5121701138517 :=
  follow [
    1011, 1077, 1101, 1685, 1795, 1835, 2359, 2513, 2569,
    3033, 3231, 3303, 5055, 5385, 5505, 7077, 7539, 7707,
    11795, 12565, 12845, 15165, 16155, 16515, 21231, 22617, 23121,
    35385, 37695, 38535, 106155, 113085, 115605, 120983, 123679, 131753,
    134689, 362949, 371037, 395259, 404067, 604915, 618395, 658765, 673445,
    846881, 865753, 922271, 942823, 1088847, 1113111, 1185777, 1212201, 1814745,
    1855185, 1976295, 2020335, 2540643, 2597259, 2766813, 2828469, 4234405, 4328765,
    4611355, 4714115, 5444235, 5565555, 5928885, 6061005, 7621929, 7791777, 8300439,
    8485407, 12703215, 12986295, 13834065, 14142345, 38109645, 38958885, 41502195, 42427035,
    44400761, 45390193, 48353351, 133202283, 136170579, 145060053, 222003805, 226950965, 241766755,
    310805327, 317731351, 338473457, 399606849, 408511737, 435180159, 666011415, 680852895, 725300265,
    932415981, 953194053, 1015420371, 1554026635, 1588656755, 1692367285, 1998034245, 2042558685, 2175900795,
    2797247943, 2859582159, 3046261113, 4662079905, 4765970265, 5077101855, 13986239715, 14297910795, 15231305565,
    16295079287, 48885237861, 81475396435, 114065555009, 146655713583, 244426189305, 342196665027, 570327775045, 733278567915,
    1026589995081, 1710983325135] seed (by decide)

lemma pieces {p E : ℕ} (lo : 912 ≤ p) (hi : p ≤ 213618)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5121701138517 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 5132949975405) ∧ (∀ i ∈ b, i ∣ 5132949975405) := by
  by_cases h0 : E ≤ 306
  · obtain ⟨a, ha, da⟩ := early E small.1 h0
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  have highE : 318 ≤ E := by omega
  by_cases h : E ≤ 5121701138517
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
  have uk : k ≤ 5121701138517 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 5121701138518 ≤ k by omega)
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


lemma three_blocks {p q E : ℕ} (lo : 912 ≤ p) (lt : p < q) (hi : q ≤ 213618)
    (small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E)) (big : E ≤ 5132949975405 * p + 5121701138517 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5132949975405) ∧ (∀ i ∈ b, i ∣ 5132949975405) ∧ (∀ i ∈ c, i ∣ 5132949975405) := by
  by_cases low : E ≤ 5121701138517 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 5132949975405 * p + 318 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 5132949975405 * p) (lo.trans lt.le) hi
      ⟨by omega, Or.inr (by omega)⟩ (by omega)
    refine ⟨a, {5132949975405}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 2566474987702 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (E := E - 2566474987702 * p) (lo.trans lt.le) hi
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
    (hi : i ∣ 5132949975405) : p * i ∈ (5132949975405 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 5132949975405 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 912 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (5132949975405 * p * q).properDivisors, d) = 5132949975405 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 5132949975405) ∧ (∀ i ∈ b, i ∣ 5132949975405) ∧ (∀ i ∈ c, i ∣ 5132949975405)) :
    Nat.Pseudoperfect (5132949975405 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (5132949975405 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 5132949975405 < 5132949975405 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 5132949975405 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (5132949975405 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 912 ≤ p) (lt : p < q)
    (bound : 5132949975405 * p * q < 10 ^ 21) : ¬ Nat.Weird (5132949975405 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (5132949975405 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (5132949975405 * p * q).divisors, d) = 10254651114240 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 5132949975405 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 5132949975405 * p * q < ∑ d ∈ (5132949975405 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 11248836570 * (p * q) = 10254651114240 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 912 * p + 912 * q ≤ p * q + 912 * 912 := by
    nlinarith only [lo, show 912 ≤ q from lo.trans lt.le]
  have hi : q ≤ 213618 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 5132949975405 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 5132949975405 * p + 5121701138517 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 90*u = 90*v) : 3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact div (u := 124987073*(p*q)) (v := 113940567936*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 369 ≤ p)
    (hd : Nat.Deficient (5132949975405 * p)) : 912 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V367

def num (r : ℕ) := 27941621760 * (1+r+r^2)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 906 ≤ r)
    (hex : (∑ d ∈ (13986239715 * r^2 * s).properDivisors, d) = 13986239715 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 13986239715) ∧ (∀ i ∈ b, i ∣ 13986239715)) :
    Nat.Pseudoperfect (13986239715 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (13986239715 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 13986239715 * r^2 := by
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
  refine ⟨by positivity, (13986239715 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 906 ≤ r) (ls : 906 ≤ s)
    (cap : 13986239715 * r^2 * s < 10^21)
    (hw : Nat.Weird (13986239715 * r^2 * s))
    (proper : ∀ d ∈ (13986239715 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 906^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 78917048 := by
    have h := Nat.mul_le_mul_left (13986239715 * r^2) ls
    linarith only [h, cap]
  have high : s ≤ 87104 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 13986239715 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (13986239715 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 13986239715 * r^2 * s = 13986239715 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 13986239715 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (13986239715 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 13986239715 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 13986239715 * r^2 * s < ∑ d ∈ (13986239715 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*13986239715*r^2*s = num r * (s+1) := by linarith only [sig]
  unfold num at he
  have hmin : 3 ≤ E ∧ (E ≤ 306 ∨ 318 ≤ E) := by
    have aux {e x y : ℕ} (p : 0 < e) (h : e + 90*x = 90*y) :
        3 ≤ e ∧ (e ≤ 306 ∨ 318 ≤ e) := by omega
    exact aux (x := 310805327 * r^2*s) (y := 310462464 * (1+r+r^2)*(s+1))
      hpos (by linarith only [he])
  have hmax : E ≤ 13955381727 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

end Deficient367

set_option maxHeartbeats 5000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 2, true), (5, 1, true), (7, 1, true), (337, 1, true), (359, 1, false), (367, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 907) ∧ ys.length = 2 →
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
  have hx4 : x4 = 359 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 367 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 7^e2 * 337^e3 * 359^e4 * 367^e5 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 13986239715 * p * q ∣ 3^e0 * 5^e1 * 7^e2 * 337^e3 * 359^e4 * 367^e5 * p^a * q^b := by
    rw [show 13986239715 = 3^2 * 5 * 7 * 337 * 359 * 367 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 7 he2)) (pow_dvd_pow 337 he3)) (pow_dvd_pow 359 he4)) (pow_dvd_pow 367 he5)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (13986239715 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 13986239715 * p by positivity)
  have pq : p < q := by omega
  have strong := Deficient367.V1.cutoff hp (by omega) hd
  have high := strong.trans pq.le
  have one0 : e0 = 2 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, pow_one, pow_one] at hlt hw hproper
  have impossible (u v w y z : ℕ) (h3 : u ≤ e3) (h4 : v ≤ e4) (h5 : w ≤ e5)
      (h6 : y ≤ a) (h7 : z ≤ b)
      (large : 10^21 ≤ 3^2 * 5 * 7 * 337^u * 359^v * 367^w * 906^y * 906^z) : False := by
    have dp' := (Nat.pow_le_pow_left strong y).trans (Nat.pow_le_pow_right posp h6)
    have dq' := (Nat.pow_le_pow_left high z).trans (Nat.pow_le_pow_right posq h7)
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3^2 * 5 * 7) (Nat.pow_le_pow_right (by decide : 0 < 337) h3))
      (Nat.pow_le_pow_right (by decide : 0 < 359) h4))
      (Nat.pow_le_pow_right (by decide : 0 < 367) h5)) dp') dq'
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
    have cut : 906 ≤ p := by
      apply Deficient367.V1.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (13986239715 * p) q,
        lt_mul_of_one_lt_right (show 0 < 13986239715 * p by positivity) hq.one_lt⟩
    exact Deficient367.V1.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 913 ≤ p := by
      apply Deficient367.V337.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (4713362783955 * p) q,
        lt_mul_of_one_lt_right (show 0 < 4713362783955 * p by positivity) hq.one_lt⟩
    exact Deficient367.V337.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 912 ≤ p := by
      apply Deficient367.V359.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5021060057685 * p) q,
        lt_mul_of_one_lt_right (show 0 < 5021060057685 * p by positivity) hq.one_lt⟩
    exact Deficient367.V359.two_primes hp hq cut pq hlt hw
  · rw [pow_one p, pow_one q] at hlt hw hproper
    have cut : 912 ≤ p := by
      apply Deficient367.V367.cutoff hp (by omega)
      apply hproper
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right (5132949975405 * p) q,
        lt_mul_of_one_lt_right (show 0 < 5132949975405 * p by positivity) hq.one_lt⟩
    exact Deficient367.V367.two_primes hp hq cut pq hlt hw
  · rw [pow_one, pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient367.square_tail hp hq pq.ne strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient367.square_tail hq hp (Ne.symm pq.ne) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  exact close_case
