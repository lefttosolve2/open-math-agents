import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Use only the minimum exponents. Delete the last prime and use
-- deficiency of the resulting proper divisor to force a large product.

namespace Deficient877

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 879 ≤ p) :
    p.Coprime 17540590221 := by
  rw [show 17540590221 = 3^2 * 7^3 * 11 * 19 * 31 * 877 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 877 → p.Coprime k := by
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
  have c5 : p.Coprime (877) := by
    exact h 877 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 17540590221, d) = 35063808000 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h7 : (∑ d ∈ ((7 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (7 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 17540590221 = 3^2 * 7^3 * 11 * 19 * 31 * 877 by decide,
    (show Nat.Coprime (3^2 * 7^3 * 11 * 19 * 31) (877) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3 * 11 * 19) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3 * 11) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2 * 7^3) (11) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^2) (7^3) by decide).sum_divisors_mul,
    h3,
    h7,
    sigma_prime (show Nat.Prime 11 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 877 by norm_num)]
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2500000 in
lemma large {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 879 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r)
    (hd : Nat.Deficient (17540590221 * p * q)) : 10 ^ 21 ≤ 17540590221 * p * q * r := by
  have small := small_sum hd
  have cp : Nat.Coprime (17540590221) p :=
    (base_coprime hp (by omega)).symm
  have cq : Nat.Coprime (17540590221 * p) q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  rw [cq.sum_divisors_mul, cp.sum_divisors_mul,
    sigma_base, sigma_prime hp, sigma_prime hq] at small
  have key : 3849 * (p + q) < 2 * (p*q) := by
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
  have add : 2 * 3849 < p+q := by
    by_contra! bad
    linarith only [key, sq, Nat.mul_le_mul_right (p+q) bad]
  have prod : 3849 * 3849 ≤ p*q := by linarith only [key, add]
  have tr := Nat.mul_le_mul prod (show 3849 ≤ r by omega)
  rw [Nat.mul_assoc 17540590221 p q, Nat.mul_assoc]
  exact le_trans (by decide) (Nat.mul_le_mul_left 17540590221 tr)

end Deficient877

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,2,true),(7,3,false),(11,1,true),(19,1,true),(31,1,false),(877,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 879) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt _ hproper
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
  have hx5 : x5 = 877 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc, _⟩ := htail
  have hn : n = 3^e0 * 7^e1 * 11^e2 * 19^e3 * 31^e4 * 877^e5 * p^a * q^b * r^c := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dr : r ∣ r^c := by simpa using (pow_dvd_pow r hc)
  have posr := hr.pos
  have dvd : 17540590221 * p * q * r ∣ 3^e0 * 7^e1 * 11^e2 * 19^e3 * 31^e4 * 877^e5 * p^a * q^b * r^c := by
    rw [show 17540590221 = 3^2 * 7^3 * 11 * 19 * 31 * 877 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 7 he1)) (pow_dvd_pow 11 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 31 he4)) (pow_dvd_pow 877 he5)) dp) dq) dr)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (17540590221 * p * q) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < r by omega)
      (show 0 < 17540590221 * p * q by positivity)
  exact (not_le_of_gt hlt) (le_trans
    (Deficient877.large hp hq lo gq gr hd) le)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  exact close_case
