import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Two-prime application of the deficit method from my PR 269329.
-- If m = Bp, the scaled proper divisors of m fall short by q times
-- its deficit. Fill that gap from divisors of m.

namespace Deficient421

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 423 ≤ p) :
    p.Coprime 52270625355 := by
  rw [show 52270625355 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 421 → p.Coprime k := by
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
  have c6 : p.Coprime (47) := by
    exact h 47 (by decide) (by decide)
  have c7 : p.Coprime (421) := by
    exact h 421 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 52270625355, d) = 104540405760 := by
  rw [show 52270625355 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 47) (421) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (47) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 47 by norm_num),
    sigma_prime (show Nat.Prime 421 by norm_num)]


def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 52270625355 ∧ x ≤ m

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
    (div : d ∣ 52270625355) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
lemma block : covers 10454125071 27035925142 := by
  have c0 := seed
  have c1 := grow c0 (d := 39) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 69) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 141) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 285) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 465) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 897) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 1833) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 3705) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 7285) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 14053) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 28405) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 56823) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 103987) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 210795) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 415245) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 801021) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 1559805) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 3183545) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 5916313) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 11958505) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 23922483) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 43234595) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 88744695) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 174818145) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 337229841) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 562049735) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 1112140965) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 1686149205) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 2272635885) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 2751085545) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 3484708357) (by decide) (by decide) (by decide)
  have c32 := grow c31 (d := 4020817335) (by decide) (by decide) (by decide)
  have c33 := grow c32 (d := 10454125071) (by decide) (by decide) (by decide)
  exact c33

lemma scaled (z : ℕ) (hz : 0 < z) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => z * i), x) = z * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hz eq

def spans (m U : ℕ) : Prop :=
  ∀ F : ℕ, 31 ≤ F → F ≤ U →
    ∃ s : Finset ℕ, (∑ i ∈ s, i) = F ∧ ∀ i ∈ s, i ∣ m

set_option maxHeartbeats 1500000 in
lemma extend {N z U : ℕ} (base : spans N U) (size : 10000000 ≤ U)
    (pos : 0 < z) (hi : z ≤ 160000) (fresh : ¬ z ∣ N) :
    spans (N*z) (U*z) := by
  intro F lo top
  by_cases tiny : F ≤ U
  · obtain ⟨s, sm, div⟩ := base F lo tiny
    exact ⟨s, sm, fun i h => dvd_trans (div i h) (dvd_mul_right _ _)⟩
  let a := (F-31) % z + 31
  let b := (F-31) / z
  have split : a + z*b = F := by
    have total := Nat.mod_add_div (F-31) z
    unfold a b
    omega
  have ma : a ≤ 160030 := by
    unfold a
    have h := Nat.mod_lt (F-31) pos
    omega
  have lb : 31 ≤ b := by
    by_contra! bad
    have h := Nat.mul_le_mul hi (show b ≤ 30 by omega)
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

set_option maxHeartbeats 2000000 in
lemma finish {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 423 ≤ p) (gq : p+2 ≤ q) (hd : Nat.Deficient (52270625355*p))
    (dv : 52270625355*p*q ∣ n) (lt : n < 10^21) (hw : n.Weird) : False := by
  let m := 52270625355 * p
  have pn := hp.pos
  have pm : 0 < m := by unfold m; positivity
  have cp := base_coprime hp lo
  have sm : (∑ d ∈ m.divisors, d) = 104540405760*(p+1) := by
    unfold m
    rw [cp.symm.sum_divisors_mul, sigma_base, sigma_prime hp]
  have hh : (∑ d ∈ m.properDivisors, d) < m := hd
  obtain ⟨D, eD⟩ := Nat.exists_eq_add_of_le hh.le
  have dp : 0 < D := by omega
  have bal : D + 104540405760 = 844950*p := by
    rw [← Nat.insert_self_properDivisors pm.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at sm
    unfold m at sm eD
    linarith only [sm, eD]
  have low : 123723 ≤ p := by omega
  have lowprod := Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 low) (show 123723 ≤ q by omega)
  have eq : n = 52270625355*p*q := by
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
  have hi : q ≤ 154630 := by
    have h := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 52270625355 low)
    omega
  have top : q*D ≤ 27000000000*p := by
    have h := Nat.mul_le_mul_right D hi
    omega
  have init : spans 52270625355 27000000000 := by
    intro F l h
    obtain ⟨u, smu, mem⟩ := block F l (by omega)
    exact ⟨u, smu, fun j hj => (mem j hj).1⟩
  have full := extend init (by decide) pn (by omega)
    (hp.coprime_iff_not_dvd.mp cp)
  have fill := full (q*D) (le_trans (by decide)
    (Nat.mul_le_mul (show 123723 ≤ q by omega) (show 1 ≤ D from dp))) top
  have cop : q.Coprime m := by
    unfold m
    exact (base_coprime hq (by omega)).mul_right ((Nat.coprime_primes hq hp).mpr (by omega))
  exact hw.2 (complete pm hq (hq.coprime_iff_not_dvd.mp cop) eD.symm fill)

end Deficient421

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (421, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 423) ∧ ys.length = 2 →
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
  have hx6 : x6 = 47 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 421 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 421^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 52270625355 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 47^e6 * 421^e7 * p^a * q^b := by
    rw [show 52270625355 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 47 he6)) (pow_dvd_pow 421 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (52270625355 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 52270625355 * p by positivity)
  exact Deficient421.finish hp hq lo gq hd dvd hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  exact close_case
