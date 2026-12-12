import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Combines my four-prime product inequality in PR 268530 with the
-- deficit construction in PR 269329. Extend a consecutive interval of
-- subset sums through p, q and r in turn. The remaining prime s scales
-- the proper divisors of the preceding product.

namespace Deficient673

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 675 ≤ p) :
    p.Coprime 17716725 := by
  rw [show 17716725 = 3^4 * 5^2 * 13 * 673 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 673 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^4) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5^2) := by
    apply Nat.Coprime.pow_right
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (673) := by
    exact h 673 (by decide) (by decide)
  exact (((c0.mul_right c1).mul_right c2).mul_right c3)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 17716725, d) = 35394436 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^4).divisors, d) = ∑ i ∈ Finset.range (4+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h5 : (∑ d ∈ ((5 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (5 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 17716725 = 3^4 * 5^2 * 13 * 673 by decide,
    (show Nat.Coprime (3^4 * 5^2 * 13) (673) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^4 * 5^2) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^4) (5^2) by decide).sum_divisors_mul,
    h3,
    h5,
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 673 by norm_num)]
  norm_num [Finset.sum_range_succ]

lemma triple (x y z : ℕ) :
    3 * (x*y + x*z + y*z) ≤ (x+y+z)*(x+y+z) := by
  have pair (a b : ℕ) : 2*a*b ≤ a*a + b*b := by
    have h : 2*(a : ℤ)*b ≤ a*a + (b : ℤ)*b := by
      nlinarith only [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h
  linarith only [pair x y, pair y z, pair x z]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 12 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 17716725 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 27 50 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 9}, by decide, by decide⟩
  · exact ⟨{5, 9}, by decide, by decide⟩
  · exact ⟨{1, 5, 9}, by decide, by decide⟩
  · exact ⟨{3, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9}, by decide, by decide⟩
  · exact ⟨{1, 5, 13}, by decide, by decide⟩
  · exact ⟨{5, 15}, by decide, by decide⟩
  · exact ⟨{3, 5, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13}, by decide, by decide⟩
  · exact ⟨{1, 9, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15}, by decide, by decide⟩
  · exact ⟨{3, 9, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 13}, by decide, by decide⟩
  · exact ⟨{5, 9, 13}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 13}, by decide, by decide⟩
  · exact ⟨{5, 9, 15}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 13}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 13}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 9, 25}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 9, 25}, by decide, by decide⟩
  · exact ⟨{3, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 25}, by decide, by decide⟩
  · exact ⟨{3, 5, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 25}, by decide, by decide⟩
  · exact ⟨{1, 9, 13, 25}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 25}, by decide, by decide⟩
  · exact ⟨{3, 9, 13, 25}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 17716725) (gap : d + 11 ≤ k) : covers d (k + d) := by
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
lemma block : covers 5905575 17677663 := by
  have c0 := seed
  have c1 := grow c0 (d := 39) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 45) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 65) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 75) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 81) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 117) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 135) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 195) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 225) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 325) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 351) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 405) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 585) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 673) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 675) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 975) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 1053) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 1755) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 2019) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 2025) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 2925) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 3365) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 5265) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 6057) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 8749) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 8775) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 10095) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 16825) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 18171) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 26247) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 26325) (by decide) (by decide) (by decide)
  have c32 := grow c31 (d := 30285) (by decide) (by decide) (by decide)
  have c33 := grow c32 (d := 43745) (by decide) (by decide) (by decide)
  have c34 := grow c33 (d := 50475) (by decide) (by decide) (by decide)
  have c35 := grow c34 (d := 54513) (by decide) (by decide) (by decide)
  have c36 := grow c35 (d := 78741) (by decide) (by decide) (by decide)
  have c37 := grow c36 (d := 90855) (by decide) (by decide) (by decide)
  have c38 := grow c37 (d := 131235) (by decide) (by decide) (by decide)
  have c39 := grow c38 (d := 151425) (by decide) (by decide) (by decide)
  have c40 := grow c39 (d := 218725) (by decide) (by decide) (by decide)
  have c41 := grow c40 (d := 236223) (by decide) (by decide) (by decide)
  have c42 := grow c41 (d := 272565) (by decide) (by decide) (by decide)
  have c43 := grow c42 (d := 393705) (by decide) (by decide) (by decide)
  have c44 := grow c43 (d := 454275) (by decide) (by decide) (by decide)
  have c45 := grow c44 (d := 656175) (by decide) (by decide) (by decide)
  have c46 := grow c45 (d := 708669) (by decide) (by decide) (by decide)
  have c47 := grow c46 (d := 1181115) (by decide) (by decide) (by decide)
  have c48 := grow c47 (d := 1362825) (by decide) (by decide) (by decide)
  have c49 := grow c48 (d := 1968525) (by decide) (by decide) (by decide)
  have c50 := grow c49 (d := 3543345) (by decide) (by decide) (by decide)
  have c51 := grow c50 (d := 5905575) (by decide) (by decide) (by decide)
  exact c51

lemma scaled (z : ℕ) (hz : 0 < z) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => z * i), x) = z * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hz eq

def spans (m U : ℕ) : Prop :=
  ∀ F : ℕ, 12 ≤ F → F ≤ U →
    ∃ s : Finset ℕ, (∑ i ∈ s, i) = F ∧ ∀ i ∈ s, i ∣ m

set_option maxHeartbeats 1500000 in
lemma extend {N z U : ℕ} (base : spans N U) (size : 100000 ≤ U)
    (pos : 0 < z) (hi : z ≤ 3100) (fresh : ¬ z ∣ N) :
    spans (N*z) (U*z) := by
  intro F lo top
  by_cases tiny : F ≤ U
  · obtain ⟨s, sm, div⟩ := base F lo tiny
    exact ⟨s, sm, fun i h => dvd_trans (div i h) (dvd_mul_right _ _)⟩
  let a := (F-12) % z + 12
  let b := (F-12) / z
  have split : a + z*b = F := by
    have total := Nat.mod_add_div (F-12) z
    unfold a b
    omega
  have ma : a ≤ 3111 := by
    unfold a
    have h := Nat.mod_lt (F-12) pos
    omega
  have lb : 12 ≤ b := by
    by_contra! bad
    have h := Nat.mul_le_mul hi (show b ≤ 11 by omega)
    omega
  have ub : b ≤ U := by
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_left bad pos
    rw [Nat.mul_comm U z] at top
    omega
  obtain ⟨s, sa, da⟩ := base a (by unfold a; omega) (by omega)
  obtain ⟨t, sb, db⟩ := base b lb ub
  let u := t.image (fun i => z*i)
  have dis : Disjoint s u := by
    refine Finset.disjoint_left.mpr ?_
    intro i h h'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h'
    exact fresh (dvd_trans (dvd_mul_right z j) (da _ h))
  refine ⟨s ∪ u, ?_, ?_⟩
  · rw [Finset.sum_union dis, sa]
    unfold u
    rw [scaled z pos, sb, split]
  intro i hi'
  rcases Finset.mem_union.mp hi' with l | r
  · exact dvd_trans (da i l) (dvd_mul_right _ _)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp r
  rw [Nat.mul_comm z j]
  exact Nat.mul_dvd_mul (db j hj) (dvd_refl _)

-- All proper divisors of m scaled by r give r*(m-D). Fill r*D from divisors of m.
lemma complete {m r D : ℕ} (pm : 0 < m) (hr : r.Prime) (fresh : ¬ r ∣ m)
    (gap : (∑ d ∈ m.properDivisors, d) + D = m)
    (fill : ∃ s : Finset ℕ, (∑ i ∈ s, i) = r*D ∧ ∀ i ∈ s, i ∣ m) :
    Nat.Pseudoperfect (m*r) := by
  obtain ⟨s, sm, ds⟩ := fill
  let t := m.properDivisors.image (fun i => r*i)
  have dis : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro i h h'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h'
    exact fresh (dvd_trans (dvd_mul_right r j) (ds _ h))
  have pr := hr.pos
  refine ⟨by positivity, s ∪ t, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with l | h
    · exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans (ds i l) (dvd_mul_right _ _), lt_of_le_of_lt (Nat.le_of_dvd pm (ds i l))
          (lt_mul_of_one_lt_right pm hr.one_lt)⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨dj, lj⟩ := Nat.mem_properDivisors.mp hj
    rw [Nat.mul_comm r j]
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul dj (dvd_refl _), Nat.mul_lt_mul_of_pos_right lj pr⟩
  rw [Finset.sum_union dis, sm]
  unfold t
  rw [scaled r pr, ← Nat.left_distrib, Nat.add_comm D, gap, Nat.mul_comm]

set_option maxHeartbeats 2500000 in
lemma finish {p q r s n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 675 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s)
    (hd : Nat.Deficient (17716725 * p * q * r))
    (dv : 17716725 * p * q * r * s ∣ n) (lt : n < 10^21) (hw : n.Weird) : False := by
  have small := small_sum hd
  have cp : Nat.Coprime (17716725) p :=
    (base_coprime hp (by omega)).symm
  have cq : Nat.Coprime (17716725 * p) q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  have cr : Nat.Coprime (17716725 * p * q) r :=
    (((base_coprime hr (by omega)).mul_right
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))).symm
  rw [cr.sum_divisors_mul, cq.sum_divisors_mul, cp.sum_divisors_mul,
    sigma_base, sigma_prime hp, sigma_prime hq, sigma_prime hr] at small
  have key : 2721 * (p*q+p*r+q*r) < 3 * (p*q*r) := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q, Nat.zero_le r,
      Nat.zero_le (p*q), Nat.zero_le (p*r), Nat.zero_le (q*r)]
  have step : 2721 * (p+q+r) < p*q+p*r+q*r := by
    have pp := hp.pos
    have qq := hq.pos
    have rr := hr.pos
    refine Nat.lt_of_mul_lt_mul_left (show 3 * (p*q*r) * (2721 * (p+q+r)) < 3 * (p*q*r) * (p*q+p*r+q*r) from ?_)
    have tr := triple (p*q) (p*r) (q*r)
    have lhs := Nat.mul_le_mul_left 2721 tr
    have rhs := Nat.mul_lt_mul_of_pos_right key (show 0 < p*q+p*r+q*r by positivity)
    linarith only [lhs, rhs]
  have add : 3 * 2721 < p+q+r := by
    by_contra! bad
    linarith only [step, triple p q r, Nat.mul_le_mul_right (p+q+r) bad]
  have prod : 2721 * 2721 * 2721 ≤ p*q*r := by linarith only [key, step, add]
  have low : 2721 ≤ s := by omega
  have pn := hp.pos
  have qn := hq.pos
  have rn := hr.pos
  have lowprod : 17716725 * 2721^4 ≤ 17716725 * p * q * r * s := by
    rw [Nat.mul_assoc 17716725 p q, Nat.mul_assoc 17716725 (p*q) r, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul prod low)
  have eq : n = 17716725 * p * q * r * s := by
    obtain ⟨l, el⟩ := dv
    have np : 0 < n := by
      have hh : n < ∑ d ∈ n.properDivisors, d := hw.1
      by_contra! bad
      have h0 : n = 0 := by omega
      simp [h0] at hh
    have hl : l = 1 := by
      by_contra h
      have h2 : 2 ≤ l := by
        have nz : l ≠ 0 := by
          intro e
          rw [el, e, Nat.mul_zero] at np
          omega
        omega
      have h3 := Nat.mul_le_mul lowprod h2
      omega
    rw [el, hl, Nat.mul_one]
  rw [eq] at lt hw
  have hi : s ≤ 2802 := by
    have h := Nat.mul_le_mul_left 17716725 (Nat.mul_le_mul_right s prod)
    rw [Nat.mul_assoc 17716725 p q, Nat.mul_assoc 17716725 (p*q) r, Nat.mul_assoc] at lt
    omega
  let m := 17716725 * p * q * r
  have pm : 0 < m := by unfold m; positivity
  have sm : (∑ d ∈ m.divisors, d) = 35394436*(p+1)*(q+1)*(r+1) := by
    unfold m
    rw [cr.sum_divisors_mul, cq.sum_divisors_mul, cp.sum_divisors_mul,
      sigma_base, sigma_prime hp, sigma_prime hq, sigma_prime hr]
  have hh : (∑ d ∈ m.properDivisors, d) < m := hd
  obtain ⟨D, eD⟩ := Nat.exists_eq_add_of_le hh.le
  have dp : 0 < D := by omega
  have bal : D + 35394436*(p*q+p*r+q*r+p+q+r+1) = 39014*(p*q*r) := by
    rw [← Nat.insert_self_properDivisors pm.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at sm
    unfold m at sm eD
    linarith only [sm, eD]
  have top : s*D ≤ 17000000*p*q*r := by
    have a1 := Nat.mul_le_mul_right D hi
    have a2 := Nat.mul_le_mul_left (p*q) (show r ≤ 2802 by omega)
    have a3 := Nat.mul_le_mul_left (p*r) (show q ≤ 2802 by omega)
    have a4 := Nat.mul_le_mul_left (q*r) (show p ≤ 2802 by omega)
    linarith only [bal, a1, a2, a3, a4, Nat.zero_le (p*q*r),
      Nat.zero_le p, Nat.zero_le q, Nat.zero_le r]
  have init : spans 17716725 17000000 := by
    intro F l h
    obtain ⟨u, smu, mem⟩ := block F l (by omega)
    exact ⟨u, smu, fun j hj => (mem j hj).1⟩
  have level1 := extend init (by decide) pn (by omega)
    (hp.coprime_iff_not_dvd.mp cp.symm)
  have level2 := extend level1 (by omega) qn (by omega)
    (hq.coprime_iff_not_dvd.mp cq.symm)
  have level3 := extend level2 (by
    have h := Nat.mul_le_mul_left 17000000 (show 1 ≤ p*q from Nat.mul_pos pn qn)
    rw [← Nat.mul_assoc] at h
    omega) rn (by omega) (hr.coprime_iff_not_dvd.mp cr.symm)
  have fill := level3 (s*D) (le_trans (by decide) (Nat.mul_le_mul low (show 1 ≤ D from dp))) top
  have cop : s.Coprime m := by
    unfold m
    exact (((base_coprime hs (by omega)).mul_right
      ((Nat.coprime_primes hs hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hq).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hr).mpr (by omega))
  exact hw.2 (complete pm hs (hs.coprime_iff_not_dvd.mp cop) eD.symm fill)

end Deficient673

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 4, true), (5, 2, true), (13, 1, true), (673, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 675) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 4 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 2 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 13 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 673 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_nil_left_iff.mp s4 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨s,d⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc, gs, _, hs, _, hd, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 673^e3 * p^a * q^b * r^c * s^d := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dr : r ∣ r^c := by simpa using (pow_dvd_pow r hc)
  have posr := hr.pos
  have ds : s ∣ s^d := by simpa using (pow_dvd_pow s hd)
  have poss := hs.pos
  have dvd : 17716725 * p * q * r * s ∣ 3^e0 * 5^e1 * 13^e2 * 673^e3 * p^a * q^b * r^c * s^d := by
    rw [show 17716725 = 3^4 * 5^2 * 13 * 673 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 673 he3)) dp) dq) dr) ds)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (17716725 * p * q * r) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < s by omega)
      (show 0 < 17716725 * p * q * r by positivity)
  exact Deficient673.finish hp hq hr hs lo gq gr gs hd dvd hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  exact close_case
