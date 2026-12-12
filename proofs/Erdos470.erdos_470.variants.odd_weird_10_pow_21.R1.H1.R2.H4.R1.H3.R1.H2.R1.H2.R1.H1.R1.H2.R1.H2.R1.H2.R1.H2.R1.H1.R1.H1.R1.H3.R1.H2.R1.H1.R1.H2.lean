import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Use only the minimum exponents. Delete the last prime and use
-- deficiency of the resulting proper divisor to force a large product.

namespace Deficient47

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 87 ≤ p) :
    p.Coprime 164209305 := by
  rw [show 164209305 = 3 * 5 * 13 * 19 * 23 * 41 * 47 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 47 → p.Coprime k := by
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
  have c5 : p.Coprime (41) := by
    exact h 41 (by decide) (by decide)
  have c6 : p.Coprime (47) := by
    exact h 47 (by decide) (by decide)
  exact ((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 164209305, d) = 325140480 := by
  rw [show 164209305 = 3 * 5 * 13 * 19 * 23 * 41 * 47 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 41) (47) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (41) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 41 by norm_num),
    sigma_prime (show Nat.Prime 47 by norm_num)]

set_option maxHeartbeats 2500000 in
lemma large {p q r s t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lo : 87 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s) (gt : s + 2 ≤ t)
    (hd : Nat.Deficient (164209305 * p * q * r * s)) : 10 ^ 21 ≤ 164209305 * p * q * r * s * t := by
  have small := small_sum hd
  have cp : Nat.Coprime (164209305) p :=
    (base_coprime hp (by omega)).symm
  have cq : Nat.Coprime (164209305 * p) q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  have cr : Nat.Coprime (164209305 * p * q) r :=
    (((base_coprime hr (by omega)).mul_right
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))).symm
  have cs : Nat.Coprime (164209305 * p * q * r) s :=
    ((((base_coprime hs (by omega)).mul_right
      ((Nat.coprime_primes hs hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hq).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hr).mpr (by omega))).symm
  rw [cs.sum_divisors_mul, cr.sum_divisors_mul, cq.sum_divisors_mul, cp.sum_divisors_mul,
    sigma_base, sigma_prime hp, sigma_prime hq, sigma_prime hr, sigma_prime hs] at small
  have key : 361 * (p*q*(r+s)+r*s*(p+q)) < 4 * (p*q*r*s) := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q, Nat.zero_le r, Nat.zero_le s,
      Nat.zero_le (p*q), Nat.zero_le (p*r), Nat.zero_le (q*r), Nat.zero_le (p*s),
      Nat.zero_le (q*s), Nat.zero_le (r*s), Nat.zero_le (p*q*r), Nat.zero_le (p*q*s),
      Nat.zero_le (p*r*s), Nat.zero_le (q*r*s)]
  have square (x y : ℕ) : 4*x*y ≤ (x+y)*(x+y) := by
    have h : 4*(x : ℤ)*y ≤ (x+(y : ℤ))*(x+y) := by
      nlinarith only [sq_nonneg ((x : ℤ) - y)]
    exact_mod_cast h
  have step : 361^2 * ((p+q)*(r+s)) < 4 * (p*q*r*s) := by
    refine Nat.lt_of_mul_lt_mul_left
      (show 4*(p*q*r*s)*(361^2*((p+q)*(r+s))) < 4*(p*q*r*s)*(4*(p*q*r*s)) from ?_)
    have a1 := Nat.mul_le_mul_left (361^2) (square (p*q*(r+s)) (r*s*(p+q)))
    have a2 := Nat.mul_le_mul_right (361 * (p*q*(r+s)+r*s*(p+q))) key.le
    have pp := hp.pos
    have qq := hq.pos
    have rr := hr.pos
    have xx := hs.pos
    have a3 := Nat.mul_lt_mul_of_pos_left key (show 0 < 4 * (p*q*r*s) by positivity)
    linarith only [a1, a2, a3]
  have long : 4 * 361^2 < (p+q)*(r+s) := by
    by_contra! bad
    have z := Nat.mul_le_mul (square p q) (square r s)
    linarith only [step, z, Nat.mul_le_mul_left ((p+q)*(r+s)) bad]
  have prod : 361^4 ≤ p*q*r*s := by linarith only [long, step]
  have last : 361 ≤ t := by
    by_contra! bad
    have w := Nat.mul_le_mul (show p+q ≤ 2*361 by omega) (show r+s ≤ 2*361 by omega)
    linarith only [w, long]
  have tr := Nat.mul_le_mul prod last
  rw [Nat.mul_assoc 164209305 p q, Nat.mul_assoc 164209305 (p*q) r,
    Nat.mul_assoc 164209305 (p*q*r) s, Nat.mul_assoc]
  exact le_trans (by decide) (Nat.mul_le_mul_left 164209305 tr)

end Deficient47

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(41,1,true),(47,1,true)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 87) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt _ hproper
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
  have hx5 : x5 = 41 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 47 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_nil_left_iff.mp s7 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨s,d⟩, _ | ⟨⟨t,e⟩, _ | _⟩⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc, gs, _, hs, _, hd, gt, _, ht, _, he, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 41^e5 * 47^e6 * p^a * q^b * r^c * s^d * t^e := by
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
  have dt : t ∣ t^e := by simpa using (pow_dvd_pow t he)
  have post := ht.pos
  have dvd : 164209305 * p * q * r * s * t ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 41^e5 * 47^e6 * p^a * q^b * r^c * s^d * t^e := by
    rw [show 164209305 = 3 * 5 * 13 * 19 * 23 * 41 * 47 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 41 he5)) (pow_dvd_pow 47 he6)) dp) dq) dr) ds) dt)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (164209305 * p * q * r * s) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < t by omega)
      (show 0 < 164209305 * p * q * r * s by positivity)
  exact (not_le_of_gt hlt) (le_trans
    (Deficient47.large hp hq hr hs lo gq gr gs gt hd) le)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  exact close_case
