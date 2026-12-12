import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Use only the minimum exponents. Delete the last prime and use
-- deficiency of the resulting proper divisor to force a large product.

namespace Deficient643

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 645 ≤ p) :
    p.Coprime 16926975 := by
  rw [show 16926975 = 3^4 * 5^2 * 13 * 643 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 643 → p.Coprime k := by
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
  have c3 : p.Coprime (643) := by
    exact h 643 (by decide) (by decide)
  exact (((c0.mul_right c1).mul_right c2).mul_right c3)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 16926975, d) = 33819016 := by
  have h3 : (∑ d ∈ ((3 : ℕ)^4).divisors, d) = ∑ i ∈ Finset.range (4+1), (3 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  have h5 : (∑ d ∈ ((5 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (5 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 16926975 = 3^4 * 5^2 * 13 * 643 by decide,
    (show Nat.Coprime (3^4 * 5^2 * 13) (643) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^4 * 5^2) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3^4) (5^2) by decide).sum_divisors_mul,
    h3,
    h5,
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 643 by norm_num)]
  norm_num [Finset.sum_range_succ]

lemma triple (x y z : ℕ) :
    3 * (x*y + x*z + y*z) ≤ (x+y+z)*(x+y+z) := by
  have pair (a b : ℕ) : 2*a*b ≤ a*a + b*b := by
    have h : 2*(a : ℤ)*b ≤ a*a + (b : ℤ)*b := by
      nlinarith only [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast h
  linarith only [pair x y, pair y z, pair x z]

set_option maxHeartbeats 2500000 in
lemma large {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (lo : 645 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s)
    (hd : Nat.Deficient (16926975 * p * q * r)) : 10 ^ 21 ≤ 16926975 * p * q * r * s := by
  have small := small_sum hd
  have cp : Nat.Coprime (16926975) p :=
    (base_coprime hp (by omega)).symm
  have cq : Nat.Coprime (16926975 * p) q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  have cr : Nat.Coprime (16926975 * p * q) r :=
    (((base_coprime hr (by omega)).mul_right
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))).symm
  rw [cr.sum_divisors_mul, cq.sum_divisors_mul, cp.sum_divisors_mul,
    sigma_base, sigma_prime hp, sigma_prime hq, sigma_prime hr] at small
  have key : 2773 * (p*q+p*r+q*r) < 3 * (p*q*r) := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q, Nat.zero_le r,
      Nat.zero_le (p*q), Nat.zero_le (p*r), Nat.zero_le (q*r)]
  have step : 2773 * (p+q+r) < p*q+p*r+q*r := by
    have pp := hp.pos
    have qq := hq.pos
    have rr := hr.pos
    refine Nat.lt_of_mul_lt_mul_left (show 3 * (p*q*r) * (2773 * (p+q+r)) < 3 * (p*q*r) * (p*q+p*r+q*r) from ?_)
    have tr := triple (p*q) (p*r) (q*r)
    have lhs := Nat.mul_le_mul_left 2773 tr
    have rhs := Nat.mul_lt_mul_of_pos_right key (show 0 < p*q+p*r+q*r by positivity)
    linarith only [lhs, rhs]
  have add : 3 * 2773 < p+q+r := by
    by_contra! bad
    linarith only [step, triple p q r, Nat.mul_le_mul_right (p+q+r) bad]
  have prod : 2773 * 2773 * 2773 ≤ p*q*r := by linarith only [key, step, add]
  have tr := Nat.mul_le_mul prod (show 2773 ≤ s by omega)
  rw [Nat.mul_assoc 16926975 p q, Nat.mul_assoc 16926975 (p*q) r, Nat.mul_assoc]
  exact le_trans (by decide) (Nat.mul_le_mul_left 16926975 tr)

end Deficient643

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 4, true), (5, 2, true), (13, 1, true), (643, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 645) ∧ ys.length = 4 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt _ hproper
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
  have hx3 : x3 = 643 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_nil_left_iff.mp s4 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨s,d⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc, gs, _, hs, _, hd, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 643^e3 * p^a * q^b * r^c * s^d := by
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
  have ds : s ∣ s^d := by simpa using (pow_dvd_pow s hd)
  have poss := hs.pos
  have dvd : 16926975 * p * q * r * s ∣ 3^e0 * 5^e1 * 13^e2 * 643^e3 * p^a * q^b * r^c * s^d := by
    rw [show 16926975 = 3^4 * 5^2 * 13 * 643 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 643 he3)) dp) dq) dr) ds)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (16926975 * p * q * r) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < s by omega)
      (show 0 < 16926975 * p * q * r by positivity)
  exact (not_le_of_gt hlt) (le_trans
    (Deficient643.large hp hq hr lo gq gr gs hd) le)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  exact close_case
