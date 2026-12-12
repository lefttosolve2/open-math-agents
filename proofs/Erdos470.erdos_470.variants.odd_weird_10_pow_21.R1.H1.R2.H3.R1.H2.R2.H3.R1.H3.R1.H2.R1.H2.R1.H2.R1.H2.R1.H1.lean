import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Adapted from my three-block certificate in PR 266767.
-- The fixed prefix B is 25109598675. Write the excess as a sum of
-- divisors, then remove them from the proper divisors.
-- The slot unpacking follows @bdolan02's approach in PR 231544.
-- The interval certificate, excess estimate and factor test are for this branch.

namespace OddWeird29223

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 18 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 25109598675 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 21 53 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 15}, by decide, by decide⟩
  · exact ⟨{5, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 15}, by decide, by decide⟩
  · exact ⟨{7, 15}, by decide, by decide⟩
  · exact ⟨{3, 5, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15}, by decide, by decide⟩
  · exact ⟨{3, 7, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 15}, by decide, by decide⟩
  · exact ⟨{5, 7, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 15}, by decide, by decide⟩
  · exact ⟨{3, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 7, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 7, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 19}, by decide, by decide⟩
  · exact ⟨{5, 7, 21}, by decide, by decide⟩
  · exact ⟨{3, 5, 7, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 7, 21}, by decide, by decide⟩
  · exact ⟨{3, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{7, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 7, 15, 21}, by decide, by decide⟩
  · exact ⟨{3, 5, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 7, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 7, 15, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 7, 15, 21}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 19, 21}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 25109598675) (gap : d + 17 ≤ k) : covers d (k + d) := by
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
lemma block : covers 8369866225 25005451619 := by
  have c0 := seed
  have c1 := grow c0 (d := 35) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 57) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 105) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 175) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 399) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 665) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 1425) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 2569) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 5415) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 9975) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 20577) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 38535) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 64225) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 144039) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 244055) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 522975) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 927409) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 1954815) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 3660825) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 7551759) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 13911135) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 22806175) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 23185225) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 37758795) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 47827807) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 52862313) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 62931325) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 68418525) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 69555675) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 88103855) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 143483421) (by decide) (by decide) (by decide)
  have c32 := grow c31 (d := 188793975) (by decide) (by decide) (by decide)
  have c33 := grow c32 (d := 239139035) (by decide) (by decide) (by decide)
  have c34 := grow c33 (d := 264311565) (by decide) (by decide) (by decide)
  have c35 := grow c34 (d := 334794649) (by decide) (by decide) (by decide)
  have c36 := grow c35 (d := 440519275) (by decide) (by decide) (by decide)
  have c37 := grow c36 (d := 717417105) (by decide) (by decide) (by decide)
  have c38 := grow c37 (d := 1004383947) (by decide) (by decide) (by decide)
  have c39 := grow c38 (d := 1195695175) (by decide) (by decide) (by decide)
  have c40 := grow c39 (d := 1321557825) (by decide) (by decide) (by decide)
  have c41 := grow c40 (d := 1673973245) (by decide) (by decide) (by decide)
  have c42 := grow c41 (d := 3587085525) (by decide) (by decide) (by decide)
  have c43 := grow c42 (d := 5021919735) (by decide) (by decide) (by decide)
  have c44 := grow c43 (d := 8369866225) (by decide) (by decide) (by decide)
  exact c44

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 29223 ≤ p) :
    p.Coprime 25109598675 := by
  rw [show 25109598675 = 3 * 5^2 * 7 * 19^4 * 367 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 367 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have h3 := h 3 (by decide) (by decide)
  have h5 : p.Coprime (5^2) := by
    apply Nat.Coprime.pow_right
    exact h 5 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h19 : p.Coprime (19^4) := by
    apply Nat.Coprime.pow_right
    exact h 19 (by decide) (by decide)
  exact (((h3.mul_right h5).mul_right h7).mul_right h19).mul_right
    (h 367 (by decide) (by decide))

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

set_option maxHeartbeats 1000000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 25109598675, d) = 50217468416 := by
  have h5 : (∑ d ∈ ((5 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (5 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h19 : (∑ d ∈ ((19 : ℕ)^4).divisors, d) = ∑ i ∈ Finset.range (4+1), (19 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 25109598675 = 3 * 5^2 * 7 * 19^4 * 367 by decide,
    (show Nat.Coprime (3 * 5^2 * 7 * 19^4) 367 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5^2 * 7) (19^4) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5^2) 7 by decide).sum_divisors_mul,
    (show Nat.Coprime 3 (5^2) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num), h5, sigma_prime (show Nat.Prime 7 by norm_num),
    h19, sigma_prime (show Nat.Prime 367 by norm_num)]
  <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
lemma residue2 {x : ℕ} (hl : 29223 ≤ x) (hu : x ≤ 1370000)
    (dv : 44939 ∣ 864467 * x - 25108734208)
    (hd : (864467 * x - 25108734208) ∣ 44939 * 14029467482590247) : False := by
  obtain ⟨k, hk⟩ := dv
  have hx : 25108734208 ≤ 864467 * x := by linarith only [hl]
  have h := Nat.sub_add_cancel hx
  rw [hk] at h
  have eq : x + 44939 * (721040 * x) = 44939 * (37483 * k + 20942848846) + 28070 := by
    linarith only [h]
  have hx' : 28070 ≤ x := by
    linarith only [hl]
  have le : 721040 * x ≤ 37483 * k + 20942848846 := by linarith only [hx', eq]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le le
  rw [ht] at eq
  have tEq : x = 44939 * t + 28070 := by linarith only [eq]
  have lo : 1 ≤ t := by linarith only [tEq, hl]
  have hi : t ≤ 29 := by linarith only [tEq, hu]
  rw [tEq] at hd
  clear hk h le ht eq hx hx' tEq hl hu
  interval_cases t <;> revert hd <;> decide

set_option maxHeartbeats 2000000 in
lemma exclude2 {p q : ℕ} (lo : 29223 ≤ p) (ord : p ≤ q) (hi : q ≤ 1370000)
    (he : 2 + 1728934 * (p * q) = 50217468416 * (p + q + 1)) : False := by
  let u := 864467 * p - 25108734208
  let v := 864467 * q - 25108734208
  have hu : u + 25108734208 = 864467 * p := Nat.sub_add_cancel (by linarith only [lo])
  have hv : v + 25108734208 = 864467 * q := Nat.sub_add_cancel (by linarith only [lo, ord])
  have eqn : u * v = 44939 * 14029467482590247 := by
    have eq := congrArg₂ (fun a b : ℕ => a * b) hu hv
    linarith only [eq, hu, hv, he]
  have hd : 44939 ∣ u * v := ⟨14029467482590247, eqn⟩
  rcases (show Nat.Prime 44939 by norm_num).dvd_mul.mp hd with h | h
  · exact residue2 lo (ord.trans hi) h ⟨v, eqn.symm⟩
  · exact residue2 (lo.trans ord) hi h ⟨u, by rw [← eqn, mul_comm u v]⟩

set_option maxHeartbeats 4000000 in
lemma residue14 {x : ℕ} (hl : 29223 ≤ x) (hu : x ≤ 1370000)
    (dv : 218719 ∣ 864467 * x - 25108734208)
    (hd : (864467 * x - 25108734208) ∣ 218719 * 2882558164586149) : False := by
  obtain ⟨k, hk⟩ := dv
  have hx : 25108734208 ≤ 864467 * x := by linarith only [hl]
  have h := Nat.sub_add_cancel hx
  rw [hk] at h
  have eq : x + 218719 * (671625 * x) = 218719 * (169928 * k + 19507573582) + 215566 := by
    linarith only [h]
  have hx' : 215566 ≤ x := by
    by_contra bad
    have hlt : 169928 * k + 19507573582 < 671625 * x := by linarith only [eq, bad]
    have hle : 169928 * k + 19507573582 + 1 ≤ 671625 * x := hlt
    linarith only [hle, eq, hl]
  have le : 671625 * x ≤ 169928 * k + 19507573582 := by linarith only [hx', eq]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le le
  rw [ht] at eq
  have tEq : x = 218719 * t + 215566 := by linarith only [eq]
  have lo : 0 ≤ t := by exact Nat.zero_le _
  have hi : t ≤ 5 := by linarith only [tEq, hu]
  rw [tEq] at hd
  clear hk h le ht eq hx hx' tEq hl hu
  interval_cases t <;> revert hd <;> decide

set_option maxHeartbeats 2000000 in
lemma exclude14 {p q : ℕ} (lo : 29223 ≤ p) (ord : p ≤ q) (hi : q ≤ 1370000)
    (he : 14 + 1728934 * (p * q) = 50217468416 * (p + q + 1)) : False := by
  let u := 864467 * p - 25108734208
  let v := 864467 * q - 25108734208
  have hu : u + 25108734208 = 864467 * p := Nat.sub_add_cancel (by linarith only [lo])
  have hv : v + 25108734208 = 864467 * q := Nat.sub_add_cancel (by linarith only [lo, ord])
  have eqn : u * v = 218719 * 2882558164586149 := by
    have eq := congrArg₂ (fun a b : ℕ => a * b) hu hv
    linarith only [eq, hu, hv, he]
  have hd : 218719 ∣ u * v := ⟨2882558164586149, eqn⟩
  rcases (show Nat.Prime 218719 by norm_num).dvd_mul.mp hd with h | h
  · exact residue14 lo (ord.trans hi) h ⟨v, eqn.symm⟩
  · exact residue14 (lo.trans ord) hi h ⟨u, by rw [← eqn, mul_comm u v]⟩

set_option maxHeartbeats 1000000 in
lemma pieces {p E : ℕ} (lo : 29223 ≤ p) (hi : p ≤ 1370000)
    (small : 18 ≤ E) (big : E ≤ 25005451619 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 25109598675) ∧ (∀ i ∈ b, i ∣ 25109598675) := by
  by_cases h : E ≤ 25005451619
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 18) / p
  let r := (E - 18) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 18 := Nat.mod_add_div _ _
  have lk : 18 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 17 by omega)
    omega
  have uk : k ≤ 25005451619 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 25005451620 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 18) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 29223 ≤ p) (lt : p < q) (hi : q ≤ 1370000)
    (small : 18 ≤ E) (big : E ≤ 50000000000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 25109598675) ∧ (∀ i ∈ b, i ∣ 25109598675) ∧ (∀ i ∈ c, i ∣ 25109598675) := by
  by_cases low : E ≤ 25005451619 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  obtain ⟨b, hb, db⟩ := block 25000000000 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 18 ≤ E - 25000000000 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 25109598675) : p * i ∈ (25109598675 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 25109598675 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 29223 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (25109598675 * p * q).properDivisors, d) = 25109598675 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 25109598675) ∧ (∀ i ∈ b, i ∣ 25109598675) ∧ (∀ i ∈ c, i ∣ 25109598675)) :
    Nat.Pseudoperfect (25109598675 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (25109598675 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 25109598675 < 25109598675 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 25109598675 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (25109598675 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 29223 ≤ p) (lt : p < q) (op : Odd p) (oq : Odd q)
    (bound : 25109598675 * p * q < 10 ^ 21) : ¬ Nat.Weird (25109598675 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp lo).symm
  have hq' : (25109598675 * p).Coprime q :=
    ((base_coprime hq (lo.trans lt.le)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (25109598675 * p * q).divisors, d) = 50217468416 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 25109598675 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 25109598675 * p * q < ∑ d ∈ (25109598675 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 1728934 * (p * q) = 50217468416 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 29223 * p + 29223 * q ≤ p * q + 29223 * 29223 := by
    nlinarith [show 29223 ≤ q from lo.trans lt.le]
  have hi : q ≤ 1370000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 25109598675 lo)
    exact le_of_not_gt (fun bigq => by linarith only [l, bound, bigq])
  have big : E ≤ 50000000000 * p := by omega
  have ne2 : E ≠ 2 := by
    intro eq
    exact exclude2 lo lt.le hi (by rw [eq] at he; exact he)
  have ne14 : E ≠ 14 := by
    intro eq
    exact exclude14 lo lt.le hi (by rw [eq] at he; exact he)
  apply hw.2
  apply remove_pieces hp hq lo lt hE
  by_cases six : E = 6
  · subst E
    exact ⟨{1, 5}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  by_cases ten : E = 10
  · subst E
    exact ⟨{3, 7}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  obtain ⟨k, hk⟩ := op.mul oq
  rw [hk] at he
  exact three_blocks lo lt hi (by omega) big

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 29223 ≤ p) (lt : p < q) (op : Odd p) (oq : Odd q) (ha : 0 < a) (hb : 0 < b)
    (bound : 25109598675 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (25109598675 * p ^ a * q ^ b) := by
  have high : 29223 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 29223 ≤ x → i ≤ k → 29223 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 25109598675 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 25109598675 * 29223 ^ 2 * 29223 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 25109598675 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 25109598675 * 29223 ^ 1 * 29223 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  exact two_primes hp hq lo lt op oq bound

end OddWeird29223

set_option maxHeartbeats 2000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,1,true),(5,2,true),(7,1,true),(19,4,true),(367,1,true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 29223) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw _
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : e0 = 1 := (h0.2.2.2 rfl).symm
  subst x0
  subst e0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : e1 = 2 := (h1.2.2.2 rfl).symm
  subst x1
  subst e1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 7 := h2.2.1.symm
  have he2 : e2 = 1 := (h2.2.2.2 rfl).symm
  subst x2
  subst e2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : e3 = 4 := (h3.2.2.2 rfl).symm
  subst x3
  subst e3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 367 := h4.2.1.symm
  have he4 : e4 = 1 := (h4.2.2.2 rfl).symm
  subst x4
  subst e4
  rcases List.forall₂_nil_left_iff.mp s5 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, op, ha, gap, _, hq, oq, hb, _⟩ := htail
  have hn : n = 25109598675 * p ^ a * q ^ b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw
  exact OddWeird29223.tail hp hq lo (by omega) op oq ha hb hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact close_case
