import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- The product lower bound leaves a small window at 919. In this window
-- the deficit of the first two factors times the last prime can be
-- represented by two blocks of divisors. The interval construction
-- adapts my earlier PR 269329.

namespace Deficient919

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 921 ≤ p) :
    p.Coprime 18380618487 := by
  rw [show 18380618487 = 3^2 * 7^3 * 11 * 19 * 31 * 919 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 919 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3^2) := by
    apply Nat.Coprime.pow_right
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (7^3) := by
    apply Nat.Coprime.pow_right
    exact h 7 (by decide) (by decide)
  have c2 : p.Coprime (11) := by
    exact h 11 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c5 : p.Coprime (919) := by
    exact h 919 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 18380618487, d) = 36741120000 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h7 : (∑ d ∈ ((7 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (7 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 18380618487 = 3^2 * 7^3 * 11 * 19 * 31 * 919 by decide,
    (show Nat.Coprime (3^2 * 7^3 * 11 * 19 * 31) (919) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3 * 11 * 19) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3 * 11) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3) (11) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (7^3) by decide).sum_divisors_mul,
    h3,
    h7,
    sigma_prime (show Nat.Prime 11 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 919 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 7 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 18380618487 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 21 37 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{3, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide⟩
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 9}, by decide, by decide⟩
  · exact ⟨{3, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 11}, by decide, by decide⟩
  · exact ⟨{7, 9}, by decide, by decide⟩
  · exact ⟨{1, 7, 9}, by decide, by decide⟩
  · exact ⟨{7, 11}, by decide, by decide⟩
  · exact ⟨{3, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9}, by decide, by decide⟩
  · exact ⟨{3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
  · exact ⟨{3, 9, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 21}, by decide, by decide⟩
  · exact ⟨{7, 19}, by decide, by decide⟩
  · exact ⟨{7, 9, 11}, by decide, by decide⟩
  · exact ⟨{1, 7, 9, 11}, by decide, by decide⟩
  · exact ⟨{3, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 9, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 9, 19}, by decide, by decide⟩
  · exact ⟨{3, 11, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 19}, by decide, by decide⟩
  · exact ⟨{7, 9, 19}, by decide, by decide⟩
  · exact ⟨{1, 7, 9, 19}, by decide, by decide⟩
  · exact ⟨{7, 11, 19}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 18380618487) (gap : d + 6 ≤ k) : covers d (k + d) := by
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
lemma block : covers 6126872829 13152284800 := by
  have c0 := seed
  have c1 := grow c0 (d := 31) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 57) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 99) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 217) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 399) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 693) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 1519) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 2793) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 5301) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 10633) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 21483) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 37107) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 71687) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 150381) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 259749) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 541291) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 1100043) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 2193653) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 4187883) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 7700301) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 15355571) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 31206483) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 53902107) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 107488997) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 197641059) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 375114663) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 592923177) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 967400973) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 2042290943) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 2625802641) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 6126872829) (by decide) (by decide) (by decide)
  exact c31

lemma scaled (z : ℕ) (hz : 0 < z) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => z * i), x) = z * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hz eq

-- Combine digits supported on divisors of B and their multiples by z.
set_option maxHeartbeats 2000000 in
lemma digits {z F : ℕ} (pos : 0 < z) (hi : z ≤ 17000000)
    (fresh : ¬ z ∣ 18380618487) (lo : 7 ≤ F) (top : F ≤ 9000000000 * z) :
    ∃ s : Finset ℕ, (∑ i ∈ s, i) = F ∧ ∀ i ∈ s, i ∣ 18380618487 * z := by
  by_cases tiny : F ≤ 13152284800
  · obtain ⟨s, sm, div⟩ := block F lo tiny
    exact ⟨s, sm, fun i h => dvd_trans (div i h).1 (dvd_mul_right _ _)⟩
  let a := (F-7) % z + 7
  let b := (F-7) / z
  have split : a + z*b = F := by
    have total := Nat.mod_add_div (F-7) z
    unfold a b
    omega
  have ma : a ≤ 17000006 := by
    unfold a
    have h := Nat.mod_lt (F-7) pos
    omega
  have lb : 7 ≤ b := by
    by_contra! bad
    have h := Nat.mul_le_mul hi (show b ≤ 6 by omega)
    omega
  have ub : b ≤ 13152284800 := by
    by_contra! bad
    have h := Nat.mul_le_mul_left z bad.le
    rw [Nat.mul_comm 9000000000 z] at top
    omega
  obtain ⟨s, sa, da⟩ := block a (by unfold a; omega) (by omega)
  obtain ⟨t, sb, db⟩ := block b lb ub
  let u := t.image (fun i => z*i)
  have dis : Disjoint s u := by
    refine Finset.disjoint_left.mpr ?_
    intro i h h'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h'
    exact fresh (dvd_trans (dvd_mul_right z j) (da _ h).1)
  refine ⟨s ∪ u, ?_, ?_⟩
  · rw [Finset.sum_union dis, sa]
    unfold u
    rw [scaled z pos, sb, split]
  intro i hi'
  rcases Finset.mem_union.mp hi' with l | r
  · exact dvd_trans (da i l).1 (dvd_mul_right _ _)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp r
  rw [Nat.mul_comm z j]
  exact Nat.mul_dvd_mul (db j hj).1 (dvd_refl _)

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
lemma finish {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 921 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r)
    (hd : Nat.Deficient (18380618487 * p * q))
    (dv : 18380618487 * p * q * r ∣ n) (lt : n < 10^21) (hw : n.Weird) : False := by
  have small := small_sum hd
  have cp : Nat.Coprime (18380618487) p :=
    (base_coprime hp (by omega)).symm
  have cq : Nat.Coprime (18380618487 * p) q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  rw [cq.sum_divisors_mul, cp.sum_divisors_mul,
    sigma_base, sigma_prime hp, sigma_prime hq] at small
  have key : 3652 * (p + q) < 2 * (p*q) := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q]
  have sq : 4 * (p*q) ≤ (p+q)*(p+q) := by
    have h : 2*(p*q) ≤ p*p + q*q := by
      have hh := Nat.mul_le_mul_left (q-p) (show p ≤ q by omega)
      rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib] at hh
      have j := Nat.mul_le_mul_right p (show p ≤ q by omega)
      have j' := Nat.mul_le_mul_right q (show p ≤ q by omega)
      rw [Nat.mul_comm q p] at hh j
      omega
    linarith only [h]
  have add : 2 * 3652 < p+q := by
    by_contra! bad
    linarith only [key, sq, Nat.mul_le_mul_right (p+q) bad]
  have prod : 3652 * 3652 ≤ p*q := by linarith only [key, add]
  have low : 3652 ≤ r := by omega
  have pn := hp.pos
  have qn := hq.pos
  have rn := hr.pos
  have lowprod : 18380618487 * 3652^3 ≤ 18380618487 * p * q * r := by
    rw [Nat.mul_assoc 18380618487 p q, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul prod low)
  have eq : n = 18380618487 * p * q * r := by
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
  have hi : r ≤ 4080 := by
    have h := Nat.mul_le_mul_left 18380618487 (Nat.mul_le_mul_right r prod)
    rw [Nat.mul_assoc 18380618487 p q, Nat.mul_assoc] at lt
    omega
  let m := 18380618487 * p * q
  have pm : 0 < m := by unfold m; positivity
  have sm : (∑ d ∈ m.divisors, d) = 36741120000*(p+1)*(q+1) := by
    unfold m
    rw [cq.sum_divisors_mul, cp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have hh : (∑ d ∈ m.properDivisors, d) < m := hd
  obtain ⟨D, eD⟩ := Nat.exists_eq_add_of_le hh.le
  have dp : 0 < D := by omega
  have bal : D + 36741120000*(p+q+1) = 20116974*(p*q) := by
    rw [← Nat.insert_self_properDivisors pm.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at sm
    unfold m at sm eD
    linarith only [sm, eD]
  have top : r*D ≤ 9000000000*(p*q) := by
    have a1 := Nat.mul_le_mul_right D hi
    have a2 := Nat.mul_le_mul_left p (show q ≤ 4080 by omega)
    have a3 := Nat.mul_le_mul_left q (show p ≤ 4080 by omega)
    linarith only [bal, a1, a2, a3, Nat.zero_le (p*q)]
  have fresh : ¬ p*q ∣ 18380618487 := by
    intro h
    exact hp.coprime_iff_not_dvd.mp (base_coprime hp lo) (dvd_trans (dvd_mul_right p q) h)
  have fill := digits (z := p*q) (by positivity)
    (le_trans (Nat.mul_le_mul (show p ≤ 4080 by omega) (show q ≤ 4080 by omega)) (by decide))
    fresh (show 7 ≤ r*D from le_trans (by decide) (Nat.mul_le_mul low (show 1 ≤ D from dp))) top
  rw [← Nat.mul_assoc 18380618487 p q] at fill
  have cop : r.Coprime m := by
    unfold m
    exact ((base_coprime hr (by omega)).mul_right
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))
  exact hw.2 (complete pm hr (hr.coprime_iff_not_dvd.mp cop) eD.symm fill)

end Deficient919

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,2,true),(7,3,false),(11,1,true),(19,1,true),(31,1,false),(919,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 921) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 2 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 7 := h1.2.1.symm
  have he1 : 3 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 11 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 31 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 919 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc, _⟩ := htail
  have hn : n = 3^e0 * 7^e1 * 11^e2 * 19^e3 * 31^e4 * 919^e5 * p^a * q^b * r^c := by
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
  have dvd : 18380618487 * p * q * r ∣ 3^e0 * 7^e1 * 11^e2 * 19^e3 * 31^e4 * 919^e5 * p^a * q^b * r^c := by
    rw [show 18380618487 = 3^2 * 7^3 * 11 * 19 * 31 * 919 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 31 he4)) (pow_dvd_pow 919 he5)) dp) dq) dr)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (18380618487 * p * q) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega)
      (show 0 < 18380618487 * p * q by positivity)
  exact Deficient919.finish hp hq hr lo gq gr hd dvd hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  exact close_case
