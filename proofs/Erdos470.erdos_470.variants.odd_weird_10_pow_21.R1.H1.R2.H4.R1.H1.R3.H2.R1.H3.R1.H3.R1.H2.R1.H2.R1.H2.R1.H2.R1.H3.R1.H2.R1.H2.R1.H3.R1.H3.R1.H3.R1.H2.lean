import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Proof of H2 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 3, true), (7, 1, true), (19, 1, false), (23, 1, false), (29, 1, false), (61, 1, false)] 83 4 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_..._R1_H3_R1_H3_R1_H3_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting
  and kernel-certified small-excess search framework from earlier checked bdolan02 Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 83 <= p1, 89 <= p2, 97 <= p3, 101 <= p4. Proper-divisor
   deficiency of M9 gives 50 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 82593 = 3^3 * 7 * 19 * 23 cover [7, 13] and [19, 70988].
   Residue lifts across 19^(e19 - 1) and 23^(e23 - 1) (using divisors of 189 = 27 * 7)
   followed by prime-power lifts across 29^e29, 61^e61, p1^a1, p2^a2, p3^a3, p4^a4
   unconditionally cover [19, U] with 82593 * U = 70988 * n > 82593 * Delta, eliminating
   every Delta >= 19.
3. Since 4 | 40 * 8 = sigma(27) * sigma(7) divides sigma(n) and n is odd, Delta = 2 (mod 4).
   Direct coverage of [7, 13] on 82593 eliminates Delta = 10, leaving Delta in {2, 6, 14, 18}.
4. When 7 does not divide sigma(n) (i.e. Delta in {2, 6, 18}), 3 not dividing S6 forces e23 >= 4
   (as 7 | sigma(23^2) = 553) and e29 >= 2, exceeding 10^21. Thus Delta = 2 is impossible and
   3 | S6 for Delta in {6, 18}.
5. Size bounds directly enforce e19, e23, e29 <= 4, e61 <= 3, a_i <= 3, no three a_i >= 2,
   and no (a_i = 3, a_j >= 2). Moreover any raised prefix exponent forces at most one a_i = 2
   and no a_i = 3. Six kernel-verified shards exhaustively eliminate all remaining tuples
   for Delta = 6, Delta = 14, Delta = 18 (v3(S6) in {1, 2}), and the 2-square and cube tail
   patterns at prefix (1, 1, 1, 1).
-/

namespace Erdos470TenPrimeCut83H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Prime-power divisor sums and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e * p + 1

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ]

private lemma sigmaPE_split (p k : ℕ) :
    sigmaPE p (k + 1) = p ^ (k + 1) + sigmaPE p k := by
  rw [sigmaPE_eq_sum, sigmaPE_eq_sum, Finset.sum_range_succ, add_comm]

private lemma pow_le_sigmaPE (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | k + 1 => by rw [sigmaPE_split]; omega

private lemma sigmaPE_mul_pred {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * sigmaPE p e + 1 = p ^ (e + 1)
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_pred hp e
    rw [sigmaPE]
    have hmul : (p - 1) * (sigmaPE p e * p + 1) + 1 =
        ((p - 1) * sigmaPE p e + 1) * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * (sigmaPE p e * p + 1) + 1
          = (p - 1) * sigmaPE p e * p + ((p - 1) + 1) := by ring
        _ = (p - 1) * sigmaPE p e * p + p := by rw [← hp1]
        _ = ((p - 1) * sigmaPE p e + 1) * p := by ring
    rw [hmul, ih, ← pow_succ]

private lemma sigmaPE_lt_inf {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  have h := sigmaPE_mul_pred (by omega : 1 ≤ p) e
  have h1 : sigmaPE p e * (p - 1) + 1 = p ^ e * p := by
    calc sigmaPE p e * (p - 1) + 1 = (p - 1) * sigmaPE p e + 1 := by ring
      _ = p ^ (e + 1) := h
      _ = p ^ e * p := pow_succ p e
  omega

private lemma sigmaPE_lt_inf_ge (p q : ℕ) (hq : 2 ≤ q) (hqp : q ≤ p) (e : ℕ) :
    sigmaPE p e * (q - 1) < p ^ e * q := by
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := sigmaPE_lt_inf (by omega) e
  have h2 : p * (q - 1) ≤ (p - 1) * q := by
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hp1, hq1]
    nlinarith only [hqp]
  have h3 : sigmaPE p e * (q - 1) * p < p ^ e * q * p := by
    calc sigmaPE p e * (q - 1) * p
        = sigmaPE p e * (p * (q - 1)) := by ring
      _ ≤ sigmaPE p e * ((p - 1) * q) := Nat.mul_le_mul_left _ h2
      _ = (sigmaPE p e * (p - 1)) * q := by ring
      _ < (p ^ e * p) * q := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * q * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigmaPE_mod_three_of_mod2 {p : ℕ} (hp : p % 3 = 2) :
    ∀ e : ℕ, sigmaPE p e % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    have ih := sigmaPE_mod_three_of_mod2 hp e
    rw [sigmaPE, Nat.add_mod, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

private lemma three_dvd_sigmaPE_of_mod2_odd {p e : ℕ} (hp : p % 3 = 2) (he : e % 2 = 1) :
    3 ∣ sigmaPE p e := by
  have h := sigmaPE_mod_three_of_mod2 hp e
  have : sigmaPE p e % 3 = 0 := by rw [h]; split_ifs <;> omega
  exact Nat.dvd_of_mod_eq_zero this

private lemma even_exp_of_not_three_dvd_mod2 {p e : ℕ} (hp : p % 3 = 2) (hnd : ¬ 3 ∣ sigmaPE p e) :
    e % 2 = 0 :=
  (Nat.mod_two_eq_zero_or_one e).resolve_right fun h => hnd (three_dvd_sigmaPE_of_mod2_odd hp h)

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma deficient_mul_left_pow {M S p e : ℕ}
    (hdef : S * sigmaPE p e < 2 * (M * p ^ e)) : S < 2 * M := by
  by_contra hge; push Not at hge
  have h1 : 2 * M * p ^ e ≤ S * p ^ e := Nat.mul_le_mul_right _ hge
  have h2 : S * p ^ e ≤ S * sigmaPE p e := Nat.mul_le_mul_left S (pow_le_sigmaPE p e)
  have h3 : 2 * (M * p ^ e) = 2 * M * p ^ e := by ring
  linarith only [hdef, h1, h2, h3]

private lemma deficient_mul_left_a1 {M S p : ℕ} (hdef : S * (p + 1) < 2 * (M * p)) :
    S < 2 * M := by
  by_contra hge; push Not at hge
  have h1 : 2 * M * p ≤ S * p := Nat.mul_le_mul_right p hge
  have h2 : S * p ≤ S * (p + 1) := Nat.mul_le_mul_left S (Nat.le_succ p)
  have h3 : 2 * (M * p) = 2 * M * p := by ring
  linarith only [hdef, h1, h2, h3]

private lemma deficient_mul_left_sq {M S q : ℕ}
    (hdef : S * (q * q + q + 1) < 2 * (M * q * q)) : S < 2 * M := by
  by_contra hge; push Not at hge
  have h1 : 2 * M * (q * q) ≤ S * (q * q) := Nat.mul_le_mul_right _ hge
  have h2 : S * (q * q) ≤ S * (q * q + q + 1) := Nat.mul_le_mul_left S (by omega)
  have h3 : 2 * (M * q * q) = 2 * M * (q * q) := by ring
  linarith only [hdef, h1, h2, h3]

private lemma succ_mul_le_of_le {lo p : ℕ} (h : lo ≤ p) : (p + 1) * lo ≤ p * (lo + 1) := by
  have : (p + 1) * lo = p * lo + lo := by ring
  have : p * (lo + 1) = p * lo + p := by ring
  omega

private lemma prime_not_dvd_pow_of_lt {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    ¬ q ∣ p ^ e := by
  intro h
  have hd : q ∣ p := hq.dvd_of_dvd_pow h
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
  · exact hq.ne_one h1
  · omega

private lemma prime_not_dvd_mul {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h =>
  (hq.dvd_mul.mp h).elim ha hb

private lemma mod6_eq_one_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h3 : ¬ 3 ∣ p + 1) :
    p % 6 = 1 := by
  have h2 : p % 2 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
  have h3p : p % 3 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) hp3
  have h3' : (p + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hdiv : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
  have hr : p % 6 < 6 := Nat.mod_lt p (by decide)
  generalize p % 6 = r at hdiv hr ⊢
  interval_cases r <;> omega

private lemma mod6_eq_five_of_prime_sq {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (h3 : ¬ 3 ∣ q * q + q + 1) : q % 6 = 5 := by
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) (by omega)
  have h3q : q % 3 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) hq3
  have hq3_ne1 : q % 3 ≠ 1 := by
    intro h1
    apply h3
    apply Nat.dvd_of_mod_eq_zero
    have : (q * q + q + 1) % 3 = ((q % 3) * (q % 3) + q % 3 + 1) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, h1]
  have hdiv : 6 * (q / 6) + q % 6 = q := Nat.div_add_mod q 6
  have hr : q % 6 < 6 := Nat.mod_lt q (by decide)
  generalize q % 6 = r at hdiv hr ⊢
  interval_cases r <;> omega

private lemma ge_97_of_m6 {p : ℕ} (hp : p.Prime) (hp83 : 83 ≤ p) (hm6 : p % 6 = 1) : 97 ≤ p := by
  by_contra hlt; push Not at hlt
  have hcases : p = 85 ∨ p = 91 := by omega
  rcases hcases with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime 85) hp
  · exact (by norm_num : ¬ Nat.Prime 91) hp

private lemma ge_103_of_m6_nd7 {p : ℕ} (hp : p.Prime) (hp83 : 83 ≤ p) (hm6 : p % 6 = 1)
    (h7 : (p + 1) % 7 ≠ 0) : 103 ≤ p := by
  have h97 := ge_97_of_m6 hp hp83 hm6
  by_contra hlt; push Not at hlt
  have : p = 97 := by omega
  subst this; exact h7 (by decide)

private lemma ge_89_of_sq_nd19 {q : ℕ} (hq83 : 83 ≤ q) (hm6 : q % 6 = 5)
    (h19 : (q * q + q + 1) % 19 ≠ 0) : 89 ≤ q := by
  by_contra hlt; push Not at hlt
  have : q = 83 := by omega
  subst this; exact h19 (by decide)

private lemma add_step_le_of_lt_mod {step x y : ℕ} (_hstep : 0 < step)
    (hx : x % step = 1) (hy : y % step = 1) (hlt : x < y) : x + step ≤ y := by
  have hdx : step * (x / step) + x % step = x := Nat.div_add_mod x step
  have hdy : step * (y / step) + y % step = y := Nat.div_add_mod y step
  have hq : x / step < y / step := by
    by_contra hge; push Not at hge
    have : step * (y / step) ≤ step * (x / step) := Nat.mul_le_mul_left step hge
    omega
  have h1 : step * (x / step + 1) ≤ step * (y / step) := Nat.mul_le_mul_left step hq
  have h2 : step * (x / step + 1) = step * (x / step) + step := by ring
  omega

private lemma add_step_le_of_lt_mod_q {step x y : ℕ} (hs : step = 2 ∨ step = 6)
    (hx : x % step = if step = 2 then 1 else 5) (hy : y % step = if step = 2 then 1 else 5)
    (hlt : x < y) : x + step ≤ y := by
  rcases hs with rfl | rfl <;> simp at hx hy <;> omega

private lemma exp_cases_other {a1 a2 a3 a4 : ℕ}
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (u1 : a1 ≤ 2) (u2 : a2 ≤ 2) (u3 : a3 ≤ 2) (u4 : a4 ≤ 2)
    (n12 : ¬ (2 ≤ a1 ∧ 2 ≤ a2)) (n13 : ¬ (2 ≤ a1 ∧ 2 ≤ a3)) (n14 : ¬ (2 ≤ a1 ∧ 2 ≤ a4))
    (n23 : ¬ (2 ≤ a2 ∧ 2 ≤ a3)) (n24 : ¬ (2 ≤ a2 ∧ 2 ≤ a4)) (n34 : ¬ (2 ≤ a3 ∧ 2 ≤ a4)) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by omega

private lemma exp_cases_1111 {a1 a2 a3 a4 : ℕ}
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (u1 : a1 ≤ 3) (u2 : a2 ≤ 3) (u3 : a3 ≤ 3) (u4 : a4 ≤ 3)
    (n3sq : ¬ (2 ≤ a1 ∧ 2 ≤ a2 ∧ 2 ≤ a3) ∧ ¬ (2 ≤ a1 ∧ 2 ≤ a2 ∧ 2 ≤ a4) ∧
            ¬ (2 ≤ a1 ∧ 2 ≤ a3 ∧ 2 ≤ a4) ∧ ¬ (2 ≤ a2 ∧ 2 ≤ a3 ∧ 2 ≤ a4))
    (ncsq : (a1 = 3 → a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∧
            (a2 = 3 → a1 = 1 ∧ a3 = 1 ∧ a4 = 1) ∧
            (a3 = 3 → a1 = 1 ∧ a2 = 1 ∧ a4 = 1) ∧
            (a4 = 3 → a1 = 1 ∧ a2 = 1 ∧ a3 = 1)) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 2 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 2) ∨
    (a1 = 3 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 3 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 3) := by
  by_cases c1 : a1 = 3
  · obtain ⟨h2', h3', h4'⟩ := ncsq.1 c1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, h2', h3', h4'⟩)))))))))))
  · by_cases c2 : a2 = 3
    · obtain ⟨h1', h3', h4'⟩ := ncsq.2.1 c2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', c2, h3', h4'⟩))))))))))))
    · by_cases c3 : a3 = 3
      · obtain ⟨h1', h2', h4'⟩ := ncsq.2.2.1 c3
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', h2', c3, h4'⟩)))))))))))))
      · by_cases c4 : a4 = 3
        · obtain ⟨h1', h2', h3'⟩ := ncsq.2.2.2 c4
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1', h2', h3', c4⟩)))))))))))))
        · have b1 : a1 = 1 ∨ a1 = 2 := by omega
          have b2 : a2 = 1 ∨ a2 = 2 := by omega
          have b3 : a3 = 1 ∨ a3 = 2 := by omega
          have b4 : a4 = 1 ∨ a4 = 2 := by omega
          rcases b1 with rfl | rfl <;> rcases b2 with rfl | rfl <;> rcases b3 with rfl | rfl <;>
            rcases b4 with rfl | rfl
          · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))
          · exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ n3sq.2.2.2
          · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
          · exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ n3sq.2.2.1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
          · exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ n3sq.2.1
          · exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ n3sq.1
          · exact absurd ⟨le_rfl, le_rfl, le_rfl⟩ n3sq.1

private lemma size_kill_4 {B M x1 b1 k1 ax1 x2 b2 k2 ax2 x3 b3 k3 ax3 x4 b4 k4 ax4 : ℕ}
    (hBM : B ≤ M)
    (hx1 : b1 ≤ x1) (hx2 : b2 ≤ x2) (hx3 : b3 ≤ x3) (hx4 : b4 ≤ x4)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (ha1 : k1 ≤ ax1) (ha2 : k2 ≤ ax2) (ha3 : k3 ≤ ax3) (ha4 : k4 ≤ ax4)
    (hbig : LIMIT ≤ B * b1 ^ k1 * b2 ^ k2 * b3 ^ k3 * b4 ^ k4)
    (hlt : M * x1 ^ ax1 * x2 ^ ax2 * x3 ^ ax3 * x4 ^ ax4 < LIMIT) : False := by
  have hp1 : b1 ^ k1 ≤ x1 ^ ax1 := le_trans (Nat.pow_le_pow_left hx1 k1) (Nat.pow_le_pow_right (by omega) ha1)
  have hp2 : b2 ^ k2 ≤ x2 ^ ax2 := le_trans (Nat.pow_le_pow_left hx2 k2) (Nat.pow_le_pow_right (by omega) ha2)
  have hp3 : b3 ^ k3 ≤ x3 ^ ax3 := le_trans (Nat.pow_le_pow_left hx3 k3) (Nat.pow_le_pow_right (by omega) ha3)
  have hp4 : b4 ^ k4 ≤ x4 ^ ax4 := le_trans (Nat.pow_le_pow_left hx4 k4) (Nat.pow_le_pow_right (by omega) ha4)
  have hprod : B * b1 ^ k1 * b2 ^ k2 * b3 ^ k3 * b4 ^ k4 ≤ M * x1 ^ ax1 * x2 ^ ax2 * x3 ^ ax3 * x4 ^ ax4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hBM hp1) hp2) hp3) hp4
  exact not_le_of_gt hlt (le_trans hbig hprod)

private lemma eq_add_of_sub_eq_of_lt {a b c : ℕ} (hlt : b < a) (h : a - b = c) : a = b + c := by omega

private lemma delta_of_mod4_lt19 {n S k4 kn : ℕ}
    (hAb : 2 * n < S) (hlt19 : S - 2 * n < 19)
    (hk4 : S = 4 * k4) (hkn : n = 2 * kn + 1)
    (hnot : ¬ (7 ≤ S - 2 * n ∧ S - 2 * n ≤ 13)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 ∨ S - 2 * n = 18 := by omega

private lemma mem_range'_of_le : ∀ {s n x : ℕ}, s ≤ x → x < s + n → x ∈ List.range' s n
  | _, 0, _, h1, h2 => by omega
  | s, n + 1, x, h1, h2 => by
    simp only [List.range', List.mem_cons]
    by_cases hx : x = s
    · exact Or.inl hx
    · exact Or.inr (mem_range'_of_le (by omega) (by omega))

/- ### Part 2: Proper-divisor interval coverage on 82593 = 27 * 7 * 19 * 23 and lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertIv iv t

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | h :: t =>
    if h.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 h.2) t
    else
      cur :: coalesceGo h t

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | h :: t => coalesceGo h t

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs x (buildIvs xs)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo ∧ hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t)
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons h tl ih =>
    intro a ha t ht1 ht2
    unfold insertIv at ha
    split_ifs at ha with hle
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (by simp) t ht1 ht2
      · exact ih (fun b hb => hvalid b (by simp [hb])) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: tl, cur, hcur, hvalid => by
    unfold coalesceGo
    split_ifs with hov
    · refine validIvs_coalesceGo tl (cur.1, max cur.2 b.2) ?_ (fun c hc => hvalid c (by simp [hc]))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · have ht_lo : b.1 ≤ t := by omega
        have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
        exact hvalid b (by simp) t ht_lo ht_hi
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo tl b (hvalid b (by simp))
          (fun c hc => hvalid c (by simp [hc])) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons hd tl =>
    exact validIvs_coalesceGo tl hd (h hd (by simp)) (fun c hc => h c (by simp [hc]))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: xs => by
    have ih := validIvs_buildIvs xs
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs xs l → ValidIvs (x :: xs) acc →
        ValidIvs (x :: xs) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (by simp [hc])) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨S, hSsub, hSsum⟩ := hl iv (by simp) (t - x) (by omega) (by omega)
        exact ⟨x :: S, List.Sublist.cons_cons x hSsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: xs) (buildIvs xs) := by
      intro iv hiv t ht1 ht2
      obtain ⟨S, hSsub, hSsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨S, List.Sublist.cons x hSsub, hSsum⟩
    exact validIvs_coalesce (hlift (buildIvs xs) (buildIvs xs) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  rw [decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨S, hSsub, hSsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨S.toFinset, fun x hx => List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hSsub)]; simpa using hSsum

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_prime_pow_succ {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ (k + 1) →
      ∃ T ⊆ (m * q ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by
    have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
    have hsub_m : m.properDivisors ⊆ (m * q).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, rfl⟩
    by_cases hle : t ≤ U
    · obtain ⟨T, hTm, hTsum⟩ := hcov t ht1 hle
      exact ⟨T, by simpa [pow_one] using Finset.Subset.trans hTm hsub_m, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have : q * L ≤ q * b := by
          have : q * L ≤ t - L := by omega
          have h1 : t - L = q * b + (t - L) % q := by omega
          have h2 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
          have h3 : q * L < q * (b + 1) := by
            calc q * L ≤ t - L := this
              _ = q * b + (t - L) % q := h1
              _ < q * b + q := by omega
              _ = q * (b + 1) := by ring
          have hlt : L < b + 1 := Nat.lt_of_mul_lt_mul_left h3
          exact Nat.mul_le_mul_left q (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hb_hi : b ≤ U := by
        have hlt : q * b ≤ q * U := by
          have ht2' : t ≤ U * q := by simpa [pow_one] using ht2
          calc q * b ≤ t := by omega
            _ ≤ U * q := ht2'
            _ = q * U := mul_comm U q
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', by simpa [pow_one] using Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov k
    have hqpow_pos : 0 < q ^ (k + 1) := pow_pos (by omega) (k + 1)
    have hmq_pos : 0 < m * q ^ (k + 2) := Nat.mul_pos hm (pow_pos (by omega) (k + 2))
    have hsub_m : m.properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 2), rfl⟩
    have hsub_prev : (m * q ^ (k + 1)).properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, by rw [pow_succ]; ring⟩
    by_cases hle : t ≤ U * q ^ (k + 1)
    · obtain ⟨T, hTm, hTsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hTm hsub_prev, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have hUq_ge : U ≤ U * q ^ (k + 1) := Nat.le_mul_of_pos_right U hqpow_pos
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hb_hi : b ≤ U * q ^ (k + 1) := by
        have hlt : q * b ≤ q * (U * q ^ (k + 1)) := by
          calc q * b ≤ t := by omega
            _ ≤ U * q ^ (k + 2) := ht2
            _ = q * (U * q ^ (k + 1)) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q ^ (k + 2)).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q ^ (k + 2)).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        have hmul_eq : m * q ^ (k + 1) * q = m * q ^ (k + 2) := by rw [pow_succ]; ring
        rw [← hmul_eq]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private lemma cover_mul_prime_pow {m q e L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (he : 1 ≤ e) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q ^ e → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq]
  exact cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov (e - 1)

private lemma cover_mul_res {q B_base Rmax m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : 19 * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, 19 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, 19 ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · set T1 := f (t % q)
    set u := ∑ d ∈ T1, d
    have hs := hspec (t % q) (Nat.mod_lt t hq)
    have hu_le : u ≤ Rmax := hs.2.1
    have hu_mod : u % q = t % q := hs.2.2
    have htu_dvd : q ∣ t - u := by
      have : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have hlt' : (t - u) % q + t % q - q < q := by omega
          have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : 19 ≤ b := by
      have : 19 * q ≤ q * b := by omega
      exact Nat.le_of_mul_le_mul_left (by linarith only [this]) hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.1 d hd
      have hdm : d ∣ m := dvd_trans hspec_d.1 hB
      have hB_le_m : B_base ≤ m := Nat.le_of_dvd hm hB
      have hdm_lt : d < m * q := lt_of_lt_of_le (lt_of_lt_of_le hspec_d.2.1 hB_le_m)
        (Nat.le_mul_of_pos_right m hq)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm q, hdm_lt⟩
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt hq⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      exact (hs.1 (d * q) hy1).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : 19 * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, 19 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 19 ≤ t → t ≤ U * q ^ k → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cover_mul_res_pow f hq hm hB hU hspec hcov k
    have hmk_pos : 0 < m * q ^ k := Nat.mul_pos hm (pow_pos hq k)
    have hB_mk : B_base ∣ m * q ^ k := dvd_mul_of_dvd_left hB _
    have hUk : 19 * q + Rmax ≤ U * q ^ k :=
      le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hq k))
    have hstep := cover_mul_res f hq hmk_pos hB_mk hUk hspec ih
    intro t ht1 ht2
    have hmul_m : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hmul_U : U * q ^ k * q = U * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [← hmul_m]
    exact hstep t ht1 (by rw [hmul_U]; exact ht2)

private def divList82593Prop : List ℕ :=
  [27531, 11799, 9177, 4347, 3933, 3591, 3059, 1449, 1311, 1197, 621, 513, 483, 437, 399,
   207, 189, 171, 161, 133, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]

private lemma divList82593Prop_nodup : divList82593Prop.Nodup := by decide
private lemma divList82593Prop_sub : ∀ d ∈ divList82593Prop, d ∣ 82593 ∧ d < 82593 := by decide
private lemma cov_7_13 : coversInterval divList82593Prop 7 13 = true := by decide +kernel
private lemma cov_19_70988 : coversInterval divList82593Prop 19 70988 = true := by decide +kernel

private lemma cover_82593_7_13 :
    ∀ t, 7 ≤ t → t ≤ 13 → ∃ T ⊆ (82593 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList82593Prop_nodup cov_7_13 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList82593Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private lemma cover_82593_19_70988 :
    ∀ t, 19 ≤ t → t ≤ 70988 → ∃ T ⊆ (82593 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList82593Prop_nodup cov_19_70988 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList82593Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private def res19F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {21}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {3, 21}
  | 6 => {1, 3, 21}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | 10 => {1, 9}
  | 11 => {1, 3, 7}
  | 12 => {3, 9}
  | 13 => {1, 3, 9}
  | 14 => {3, 9, 21}
  | 15 => {7, 27}
  | 16 => {7, 9}
  | 17 => {1, 7, 9}
  | _ => {1, 9, 27}

private def res23F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 3, 21}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {1, 27}
  | 6 => {1, 7, 21}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | 10 => {1, 9}
  | 11 => {1, 3, 7}
  | 12 => {3, 9}
  | 13 => {1, 3, 9}
  | 14 => {1, 9, 27}
  | 15 => {1, 3, 7, 27}
  | 16 => {7, 9}
  | 17 => {1, 7, 9}
  | 18 => {1, 3, 7, 9, 21}
  | 19 => {3, 7, 9}
  | 20 => {1, 3, 7, 9}
  | 21 => {21}
  | _ => {1, 21}

private lemma res19F_spec : ∀ r < 19,
    (∀ d ∈ res19F r, d ∣ 189 ∧ d < 189 ∧ ¬ 19 ∣ d) ∧
    (∑ d ∈ res19F r, d) ≤ 37 ∧ (∑ d ∈ res19F r, d) % 19 = r := by decide

private lemma res23F_spec : ∀ r < 23,
    (∀ d ∈ res23F r, d ∣ 189 ∧ d < 189 ∧ ¬ 23 ∣ d) ∧
    (∑ d ∈ res23F r, d) ≤ 41 ∧ (∑ d ∈ res23F r, d) % 23 = r := by decide

/- ### Part 3: Unconditional elimination of Delta >= 19 and reduction to Delta in {2, 6, 14, 18} -/

private lemma delta_eq_2_6_14_18
    {e19 e23 e29 e61 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29) (he61 : 1 ≤ e61)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef9 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 ∨ S - 2 * n = 18 := by
  have hM4_eq : 27 * 7 * 19 ^ e19 * 23 ^ e23 = 82593 * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) := by
    have h19s : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
      calc 19 ^ e19 = 19 ^ 1 * 19 ^ (e19 - 1) := by rw [← pow_add, Nat.add_sub_of_le he19]
        _ = 19 * 19 ^ (e19 - 1) := by ring
    have h23s : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
        _ = 23 * 23 ^ (e23 - 1) := by ring
    rw [h19s, h23s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  set Δ := S - 2 * n
  have hΔ_pos : 0 < Δ := by omega
  have h50Δ : 50 * Δ < n := by
    have h4 : sigmaPE p4 a4 * 100 < p4 ^ a4 * 101 :=
      sigmaPE_lt_inf_ge p4 101 (by decide) hp4_101 a4
    have hS9_pos : 0 < 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      have hpos : ∀ p e, 0 < sigmaPE p e := fun p e => by
        cases e with
        | zero => simp [sigmaPE]
        | succ k => rw [sigmaPE]; omega
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (hpos 19 e19)) (hpos 23 e23)) (hpos 29 e29)) (hpos 61 e61))
        (hpos p1 a1)) (hpos p2 a2)) (hpos p3 a3)
    have h100S : 100 * S < 202 * n := by
      calc 100 * S
          = (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE p4 a4 * 100) := by
              rw [hsig_eq]; ring
        _ < (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (p4 ^ a4 * 101) :=
              Nat.mul_lt_mul_of_pos_left h4 hS9_pos
        _ < (2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 *
              p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * (p4 ^ a4 * 101) :=
              Nat.mul_lt_mul_of_pos_right hdef9 (mul_pos (pow_pos hp4_p.pos _) (by norm_num))
        _ = 202 * n := by rw [hn_eq]; ring
    omega
  have h19pow_ge : 1 ≤ 19 ^ (e19 - 1) := Nat.one_le_pow _ _ (by decide)
  have h23pow_ge : 1 ≤ 23 ^ (e23 - 1) := Nat.one_le_pow _ _ (by decide)
  have hM4_ge : 82593 ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 := by
    rw [hM4_eq]
    calc 82593 = 82593 * 1 * 1 := by ring
      _ ≤ 82593 * 19 ^ (e19 - 1) * 23 ^ (e23 - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 82593 h19pow_ge) h23pow_ge
  have h29_ge : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
  have h61_ge : 61 ≤ 61 ^ e61 := Nat.le_self_pow (by omega) 61
  have hp1_pow_ge : 83 ≤ p1 ^ a1 := le_trans hp1_83 (Nat.le_self_pow (by omega) p1)
  have hp2_pow_ge : 89 ≤ p2 ^ a2 := le_trans hp2_89 (Nat.le_self_pow (by omega) p2)
  have hp3_pow_ge : 97 ≤ p3 ^ a3 := le_trans hp3_97 (Nat.le_self_pow (by omega) p3)
  have hp4_pow_ge : 101 ≤ p4 ^ a4 := le_trans hp4_101 (Nat.le_self_pow (by omega) p4)
  have hM6_ge : 146107017 ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 := by
    calc 146107017 = 82593 * 29 * 61 := by norm_num
      _ ≤ (27 * 7 * 19 ^ e19 * 23 ^ e23) * 29 ^ e29 * 61 ^ e61 :=
          Nat.mul_le_mul (Nat.mul_le_mul hM4_ge h29_ge) h61_ge
  have hM7_ge : 12126882411 ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 := by
    calc 12126882411 = 146107017 * 83 := by norm_num
      _ ≤ (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61) * p1 ^ a1 :=
          Nat.mul_le_mul hM6_ge hp1_pow_ge
  have hM8_ge : 1079292534579 ≤
      27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 := by
    calc 1079292534579 = 12126882411 * 89 := by norm_num
      _ ≤ (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1) * p2 ^ a2 :=
          Nat.mul_le_mul hM7_ge hp2_pow_ge
  have hM9_ge : 104691375854163 ≤
      27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 104691375854163 = 1079292534579 * 97 := by norm_num
      _ ≤ (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
          Nat.mul_le_mul hM8_ge hp3_pow_ge
  have hp1_ub : p1 ≤ 1617 := by
    by_contra hgt; push Not at hgt
    have h1 : 1618 ≤ p1 ^ a1 := le_trans hgt (Nat.le_self_pow (by omega) p1)
    have h2 : 1620 ≤ p2 ^ a2 := le_trans (by omega : 1620 ≤ p2) (Nat.le_self_pow (by omega) p2)
    have h3 : 1622 ≤ p3 ^ a3 := le_trans (by omega : 1622 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have h4 : 1624 ≤ p4 ^ a4 := le_trans (by omega : 1624 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 146107017 * 1618 * 1620 * 1622 * 1624 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM6_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 146107017 * 1618 * 1620 * 1622 * 1624 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp2_ub : p2 ≤ 4352 := by
    by_contra hgt; push Not at hgt
    have h2 : 4353 ≤ p2 ^ a2 := le_trans hgt (Nat.le_self_pow (by omega) p2)
    have h3 : 4355 ≤ p3 ^ a3 := le_trans (by omega : 4355 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have h4 : 4357 ≤ p4 ^ a4 := le_trans (by omega : 4357 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 12126882411 * 4353 * 4355 * 4357 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM7_ge h2) h3) h4
    have hbig : LIMIT ≤ 12126882411 * 4353 * 4355 * 4357 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp3_ub : p3 ≤ 30439 := by
    by_contra hgt; push Not at hgt
    have h3 : 30440 ≤ p3 ^ a3 := le_trans hgt (Nat.le_self_pow (by omega) p3)
    have h4 : 30442 ≤ p4 ^ a4 := le_trans (by omega : 30442 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 1079292534579 * 30440 * 30442 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hM8_ge h3) h4
    have hbig : LIMIT ≤ 1079292534579 * 30440 * 30442 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp4_ub : p4 ≤ 9551885 := by
    by_contra hgt; push Not at hgt
    have h4 : 9551886 ≤ p4 ^ a4 := le_trans hgt (Nat.le_self_pow (by omega) p4)
    have hprod : 104691375854163 * 9551886 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul hM9_ge h4
    have hbig : LIMIT ≤ 104691375854163 * 9551886 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hΔ_lt_19 : Δ < 19 := by
    by_contra hge19; push Not at hge19
    have hcov_m1 := cover_mul_res_pow res19F (by decide : 0 < 19) (by norm_num : 0 < 82593)
      (⟨437, by norm_num⟩ : 189 ∣ 82593) (by norm_num : 19 * 19 + 37 ≤ 70988)
      res19F_spec cover_82593_19_70988 (e19 - 1)
    set M1 := 82593 * 19 ^ (e19 - 1)
    set U1 := 70988 * 19 ^ (e19 - 1)
    have hM1_pos : 0 < M1 := mul_pos (by norm_num) (pow_pos (by decide) _)
    have hU1_ge : 70988 ≤ U1 := Nat.le_mul_of_pos_right 70988 (pow_pos (by decide) _)
    have hcov_m2 := cover_mul_res_pow res23F (by decide : 0 < 23) hM1_pos
      (dvd_mul_of_dvd_left (⟨437, by norm_num⟩ : 189 ∣ 82593) _) (by omega : 19 * 23 + 41 ≤ U1)
      res23F_spec hcov_m1 (e23 - 1)
    set M4 := 27 * 7 * 19 ^ e19 * 23 ^ e23
    set U4 := U1 * 23 ^ (e23 - 1)
    have hcov_M4 : ∀ t, 19 ≤ t → t ≤ U4 → ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t := by
      simpa [M4, M1, hM4_eq] using hcov_m2
    have hM4_pos : 0 < M4 := mul_pos (mul_pos (by norm_num) (pow_pos (by decide) _))
      (pow_pos (by decide) _)
    have hU4_ge : 70988 ≤ U4 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide) _))
    have h3p : Nat.Prime 3 := by decide
    have h7p : Nat.Prime 7 := by decide
    have h19p : Nat.Prime 19 := by decide
    have h23p : Nat.Prime 23 := by decide
    have h29p : Nat.Prime 29 := by decide
    have h61p : Nat.Prime 61 := by decide
    have h27_eq : (27 : ℕ) = 3 ^ 3 := by norm_num
    have h7_eq : (7 : ℕ) = 7 ^ 1 := by norm_num
    have hndvd_M4 : ∀ {q : ℕ}, q.Prime → 23 < q → ¬ q ∣ M4 := fun hqp h23q => by
      dsimp only [M4]; rw [h27_eq, h7_eq]
      exact prime_not_dvd_mul hqp (prime_not_dvd_mul hqp (prime_not_dvd_mul hqp
        (prime_not_dvd_pow_of_lt hqp h3p (by omega))
        (prime_not_dvd_pow_of_lt hqp h7p (by omega)))
        (prime_not_dvd_pow_of_lt hqp h19p (by omega)))
        (prime_not_dvd_pow_of_lt hqp h23p h23q)
    have hcov_M5 := cover_mul_prime_pow hM4_pos (by decide : 2 ≤ 29) he29 (by decide : 1 ≤ 19)
      (hndvd_M4 h29p (by decide)) (le_trans (by norm_num : 19 + 29 * 19 ≤ 70988 + 1) (Nat.add_le_add_right hU4_ge 1)) hcov_M4
    set M5 := M4 * 29 ^ e29
    set U5 := U4 * 29 ^ e29
    have hM5_pos : 0 < M5 := mul_pos hM4_pos (pow_pos (by decide) _)
    have hU5_ge : 2058652 ≤ U5 := by
      calc 2058652 = 70988 * 29 := by norm_num
        _ ≤ U4 * 29 ^ e29 := Nat.mul_le_mul hU4_ge h29_ge
    have hndvd_M5 : ∀ {q : ℕ}, q.Prime → 29 < q → ¬ q ∣ M5 := fun hqp h29q =>
      prime_not_dvd_mul hqp (hndvd_M4 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp h29p h29q)
    have hcov_M6 := cover_mul_prime_pow hM5_pos (by decide : 2 ≤ 61) he61 (by decide : 1 ≤ 19)
      (hndvd_M5 h61p (by decide)) (le_trans (by norm_num : 19 + 61 * 19 ≤ 2058652 + 1) (Nat.add_le_add_right hU5_ge 1)) hcov_M5
    set M6 := M5 * 61 ^ e61
    set U6 := U5 * 61 ^ e61
    have hM6_pos : 0 < M6 := mul_pos hM5_pos (pow_pos (by decide) _)
    have hU6_ge : 125577772 ≤ U6 := by
      calc 125577772 = 2058652 * 61 := by norm_num
        _ ≤ U5 * 61 ^ e61 := Nat.mul_le_mul hU5_ge h61_ge
    have hndvd_M6 : ∀ {q : ℕ}, q.Prime → 61 < q → ¬ q ∣ M6 := fun hqp h61q =>
      prime_not_dvd_mul hqp (hndvd_M5 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp h61p h61q)
    have hcov_M7 := cover_mul_prime_pow hM6_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 19)
      (hndvd_M6 hp1_p (by omega)) (by linarith only [hp1_ub, hU6_ge]) hcov_M6
    set M7 := M6 * p1 ^ a1
    set U7 := U6 * p1 ^ a1
    have hM7_pos : 0 < M7 := mul_pos hM6_pos (pow_pos hp1_p.pos _)
    have hU7_ge : 10422955076 ≤ U7 := by
      calc 10422955076 = 125577772 * 83 := by norm_num
        _ ≤ U6 * p1 ^ a1 := Nat.mul_le_mul hU6_ge hp1_pow_ge
    have hndvd_M7 : ∀ {q : ℕ}, q.Prime → p1 < q → ¬ q ∣ M7 := fun hqp hp1q =>
      prime_not_dvd_mul hqp (hndvd_M6 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp hp1_p hp1q)
    have hcov_M8 := cover_mul_prime_pow hM7_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 19)
      (hndvd_M7 hp2_p (by omega)) (by linarith only [hp2_ub, hU7_ge]) hcov_M7
    set M8 := M7 * p2 ^ a2
    set U8 := U7 * p2 ^ a2
    have hM8_pos : 0 < M8 := mul_pos hM7_pos (pow_pos hp2_p.pos _)
    have hU8_ge : 927643001764 ≤ U8 := by
      calc 927643001764 = 10422955076 * 89 := by norm_num
        _ ≤ U7 * p2 ^ a2 := Nat.mul_le_mul hU7_ge hp2_pow_ge
    have hndvd_M8 : ∀ {q : ℕ}, q.Prime → p2 < q → ¬ q ∣ M8 := fun hqp hp2q =>
      prime_not_dvd_mul hqp (hndvd_M7 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp hp2_p hp2q)
    have hcov_M9 := cover_mul_prime_pow hM8_pos (by omega : 2 ≤ p3) ha3 (by decide : 1 ≤ 19)
      (hndvd_M8 hp3_p (by omega)) (by linarith only [hp3_ub, hU8_ge]) hcov_M8
    set M9 := M8 * p3 ^ a3
    set U9 := U8 * p3 ^ a3
    have hM9_pos : 0 < M9 := mul_pos hM8_pos (pow_pos hp3_p.pos _)
    have hU9_ge : 89981371171108 ≤ U9 := by
      calc 89981371171108 = 927643001764 * 97 := by norm_num
        _ ≤ U8 * p3 ^ a3 := Nat.mul_le_mul hU8_ge hp3_pow_ge
    have hndvd_M9 : ¬ p4 ∣ M9 :=
      prime_not_dvd_mul hp4_p (hndvd_M8 hp4_p (by omega)) (prime_not_dvd_pow_of_lt hp4_p hp3_p (by omega))
    have hcov_n := cover_mul_prime_pow hM9_pos (by omega : 2 ≤ p4) ha4 (by decide : 1 ≤ 19)
      hndvd_M9 (by linarith only [hp4_ub, hU9_ge]) hcov_M9
    set U10 := U9 * p4 ^ a4
    have hU10_eq : 82593 * U10 = 70988 * n := by
      have h1 : 82593 * U4 = 70988 * M4 := by
        rw [hM4_eq]; dsimp only [U4, U1, M1]; ring
      calc 82593 * U10
          = (82593 * U4) * (29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
              dsimp only [U10, U9, U8, U7, U6, U5]; ring
        _ = (70988 * M4) * (29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by rw [h1]
        _ = 70988 * n := by dsimp only [M4]; rw [hn_eq]; ring
    have hΔ_le_U10 : Δ ≤ U10 := by
      have hmul : 82593 * Δ ≤ 82593 * U10 := by
        calc 82593 * Δ ≤ (50 * 70988) * Δ := Nat.mul_le_mul_right Δ (by norm_num)
          _ = 70988 * (50 * Δ) := by ring
          _ ≤ 70988 * n := Nat.mul_le_mul_left 70988 (le_of_lt h50Δ)
          _ = 82593 * U10 := hU10_eq.symm
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
    have hM9p4 : M9 * p4 ^ a4 = n := by
      dsimp only [M9, M8, M7, M6, M5, M4]; rw [hn_eq]
    obtain ⟨T, hTsub, hTsum⟩ := hcov_n Δ hge19 hΔ_le_U10
    rw [hM9p4] at hTsub
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rwa [hS_eq]) hTsub (by rwa [hS_eq]))
  have h4_S : 4 ∣ S := by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ⟨80, by norm_num⟩ _) _) _) _) _) _) _) _
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((((((by decide : Odd (27 * 7)).mul (Odd.pow (by decide : Odd 19))).mul
      (Odd.pow (by decide : Odd 23))).mul (Odd.pow (by decide : Odd 29))).mul
      (Odd.pow (by decide : Odd 61))).mul (Odd.pow ho1)).mul (Odd.pow ho2)).mul
      (Odd.pow ho3)).mul (Odd.pow ho4))
  have h82593_dvd_n : 82593 ∣ n := by
    rw [hn_eq, hM4_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_refl 82593) _) _) _) _) _) _) _) _
  have hsub_82593 : (82593 : ℕ).properDivisors ⊆ n.properDivisors :=
    properDivisors_subset_of_dvd hn_pos h82593_dvd_n
  have hnot_7_13 : ¬ (7 ≤ Δ ∧ Δ ≤ 13) := fun ⟨hlo, hhi⟩ => by
    obtain ⟨T, hT, hTsum⟩ := cover_82593_7_13 Δ hlo hhi
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rwa [hS_eq])
      (Finset.Subset.trans hT hsub_82593) (by rwa [hS_eq]))
  rcases h4_S with ⟨k4, hk4⟩
  rcases hn_odd with ⟨kn, hkn⟩
  exact delta_of_mod4_lt19 hAb hΔ_lt_19 hk4 hkn hnot_7_13

/- ### Part 4: Kernel-certified elimination for Delta in {2, 6, 14, 18} -/

private def smallPrimeOk (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 &&
  x % 11 != 0 && x % 13 != 0 && x % 17 != 0 && x % 19 != 0 &&
  x % 23 != 0 && x % 29 != 0 && x % 31 != 0 && x % 37 != 0 &&
  x % 41 != 0 && x % 43 != 0 && x % 47 != 0 && x % 53 != 0 &&
  x % 59 != 0 && x % 61 != 0 && x % 67 != 0 && x % 71 != 0 &&
  x % 73 != 0 && x % 79 != 0

private def okLin (check7 reqNo3 : Bool) (x : ℕ) : Bool :=
  smallPrimeOk x &&
  (!reqNo3 || (x + 1) % 3 != 0) &&
  (!check7 || (x + 1) % 7 != 0) &&
  (x + 1) % 19 != 0 && (x + 1) % 23 != 0 && (x + 1) % 29 != 0 && (x + 1) % 61 != 0

private def okSq (check7 reqNo3 : Bool) (q : ℕ) : Bool :=
  let s := q * q + q + 1
  smallPrimeOk q &&
  (!reqNo3 || s % 3 != 0) &&
  (!check7 || s % 7 != 0) &&
  s % 19 != 0 && s % 23 != 0 && s % 29 != 0 && s % 61 != 0

private def okCube (q : ℕ) : Bool :=
  let s := (q + 1) * (q * q + 1)
  smallPrimeOk q &&
  s % 3 != 0 && s % 7 != 0 && s % 19 != 0 && s % 23 != 0 && s % 29 != 0 && s % 61 != 0

private def alignStep (step x : ℕ) : ℕ :=
  let r := x % step
  if r ≤ 1 then x + (1 - r) else x + (step + 1 - r)

private lemma alignStep_spec {step x p : ℕ} (hs : step = 2 ∨ step = 6) (hxp : x ≤ p)
    (hp : p % step = 1) : alignStep step x ≤ p ∧ alignStep step x % step = 1 := by
  rcases hs with rfl | rfl <;> unfold alignStep <;> dsimp only <;> split_ifs <;> omega

private def checkP3Loop (M8 S8 Delta step : ℕ) (check7 reqNo3 v3Cap : Bool) (p3hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p3 =>
    if p3hi < p3 then true
    else
      let ok :=
        if !okLin check7 reqNo3 p3 then true
        else
          let M9 := M8 * p3
          let S9 := S8 * (p3 + 1)
          if 2 * M9 ≤ S9 then true
          else if v3Cap && S9 % 27 == 0 then true
          else
            let D9 := 2 * M9 - S9
            if S9 ≤ D9 * (p3 + step) + (Delta - 1) then true
            else (S9 - Delta) % D9 != 0
      ok && checkP3Loop M8 S8 Delta step check7 reqNo3 v3Cap p3hi fuel (p3 + step)

private def checkP2Loop (M7 S7 Delta step : ℕ) (check7 reqNo3 v3Cap : Bool) (f3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if LIMIT ≤ M7 * p2 * (p2 + step) * (p2 + 2 * step) then true
    else if S7 * (p2 + 1) * (p2 + 1 + step) * (p2 + 1 + 2 * step) ≤
      2 * M7 * p2 * (p2 + step) * (p2 + 2 * step) then true
    else
      let ok :=
        if !okLin check7 reqNo3 p2 then true
        else
          let M8 := M7 * p2
          let S8 := S7 * (p2 + 1)
          if 2 * M8 ≤ S8 then true
          else if v3Cap && S8 % 27 == 0 then true
          else
            let D8 := 2 * M8 - S8
            let lo := alignStep step (max (p2 + step) (S8 / D8 + 1))
            let p3hi := min (Nat.sqrt (LIMIT / M8)) ((2 * S8) / D8 + step)
            let guard :=
              LIMIT ≤ M8 * (p3hi + 1) * (p3hi + 1 + step) ||
              S8 * (p3hi + 2) * (p3hi + 2 + step) ≤ 2 * M8 * (p3hi + 1) * (p3hi + 1 + step)
            guard && checkP3Loop M8 S8 Delta step check7 reqNo3 v3Cap p3hi f3 lo
      ok && checkP2Loop M7 S7 Delta step check7 reqNo3 v3Cap f3 fuel (p2 + step)

private def checkA1Loop (M6 S6 Delta step : ℕ) (check7 reqNo3 v3Cap : Bool) (f2 f3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p1 =>
    if LIMIT ≤ M6 * p1 * (p1 + step) * (p1 + 2 * step) * (p1 + 3 * step) then true
    else if S6 * (p1 + 1) * (p1 + 1 + step) * (p1 + 1 + 2 * step) * (p1 + 1 + 3 * step) ≤
      2 * M6 * p1 * (p1 + step) * (p1 + 2 * step) * (p1 + 3 * step) then true
    else
      let ok :=
        if !okLin check7 reqNo3 p1 then true
        else
          let M7 := M6 * p1
          let S7 := S6 * (p1 + 1)
          if 2 * M7 ≤ S7 then true
          else if v3Cap && S7 % 27 == 0 then true
          else checkP2Loop M7 S7 Delta step check7 reqNo3 v3Cap f3 f2 (p1 + step)
      ok && checkA1Loop M6 S6 Delta step check7 reqNo3 v3Cap f2 f3 fuel (p1 + step)

private def checkOneSqLoop (M6 S6 Delta step r1Start : ℕ) (check7 reqNo3 v3Cap : Bool) (f2 f3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    let Mq := M6 * q * q
    if LIMIT ≤ Mq * r1Start * (r1Start + step) * (r1Start + 2 * step) then true
    else
      let ok :=
        if !okSq check7 reqNo3 q then true
        else
          let Sq := S6 * (q * q + q + 1)
          if 2 * Mq ≤ Sq then true
          else if v3Cap && Sq % 27 == 0 then true
          else checkP2Loop Mq Sq Delta step check7 reqNo3 v3Cap f3 f2 r1Start
      ok && checkOneSqLoop M6 S6 Delta step r1Start check7 reqNo3 v3Cap f2 f3 fuel (q + step)

private def checkAllPrefixes (Delta step p1Start qStart : ℕ) (check7 reqNo3 v3Cap : Bool)
    (v3Need : ℕ) (f1 f2 f3 fq : ℕ) : Bool :=
  (List.range' 1 4).all fun e19 =>
    (List.range' 1 4).all fun e23 =>
      (List.range' 1 4).all fun e29 =>
        (List.range' 1 3).all fun e61 =>
          let M6 := 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61
          let S6 := 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61
          if LIMIT ≤ M6 * 83 * 89 * 97 * 101 then true
          else if 2 * M6 ≤ S6 then true
          else if S6 % 19 == 0 || S6 % 23 == 0 || S6 % 29 == 0 || S6 % 61 == 0 then true
          else if check7 && S6 % 7 == 0 then true
          else if v3Need == 0 && S6 % 3 == 0 then true
          else if v3Need == 1 && (S6 % 3 != 0 || S6 % 9 == 0) then true
          else if v3Need == 2 && (S6 % 9 != 0 || S6 % 27 == 0) then true
          else
            checkA1Loop M6 S6 Delta step check7 reqNo3 v3Cap f2 f3 f1 p1Start &&
            checkOneSqLoop M6 S6 Delta step p1Start check7 reqNo3 v3Cap f2 f3 fq qStart

private def M6_0 : ℕ := 146107017
private def S6_0 : ℕ := 285696000

private def checkTwoSqInner (Mq1 Sq1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q2 =>
    let Mq := Mq1 * q2 * q2
    if LIMIT ≤ Mq * 103 * 109 then true
    else
      let ok :=
        if !okSq true true q2 then true
        else
          let Sq := Sq1 * (q2 * q2 + q2 + 1)
          if 2 * Mq ≤ Sq then true
          else
            let D8 := 2 * Mq - Sq
            let lo := alignStep 6 (max 103 (Sq / D8 + 1))
            let p3hi := min (Nat.sqrt (LIMIT / Mq)) ((2 * Sq) / D8 + 6)
            let guard :=
              LIMIT ≤ Mq * (p3hi + 1) * (p3hi + 7) ||
              Sq * (p3hi + 2) * (p3hi + 8) ≤ 2 * Mq * (p3hi + 1) * (p3hi + 7)
            guard && checkP3Loop Mq Sq 18 6 true true false p3hi 20 lo
      ok && checkTwoSqInner Mq1 Sq1 fuel (q2 + 6)

private def checkTwoSqLoop : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q1 =>
    if LIMIT ≤ M6_0 * q1 * q1 * (q1 + 6) * (q1 + 6) * 103 * 109 then true
    else
      let ok :=
        if !okSq true true q1 then true
        else
          let Mq1 := M6_0 * q1 * q1
          let Sq1 := S6_0 * (q1 * q1 + q1 + 1)
          if 2 * Mq1 ≤ Sq1 then true
          else checkTwoSqInner Mq1 Sq1 40 (q1 + 6)
      ok && checkTwoSqLoop fuel (q1 + 6)

private def checkCubeLoop : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    let Mq := M6_0 * q * q * q
    if LIMIT ≤ Mq * 103 * 109 * 115 then true
    else
      let ok :=
        if !okCube q then true
        else
          let Sq := S6_0 * sigmaPE q 3
          if 2 * Mq ≤ Sq then true
          else checkP2Loop Mq Sq 18 6 true true false 20 25 103
      ok && checkCubeLoop fuel (q + 6)

private lemma ok_d6 : checkAllPrefixes 6 6 103 89 true true false 1 25 40 80 70 = true := by decide +kernel
private lemma ok_d14 : checkAllPrefixes 14 6 97 89 false true false 0 25 50 85 15 = true := by decide +kernel
private lemma ok_d18_v2 : checkAllPrefixes 18 6 103 89 true true false 2 25 50 120 390 = true := by decide +kernel
private lemma ok_d18_v1 : checkAllPrefixes 18 2 83 83 true false true 1 65 120 290 290 = true := by decide +kernel
private lemma ok_2sq : checkTwoSqLoop 20 89 = true := by decide +kernel
private lemma ok_cube : checkCubeLoop 20 103 = true := by decide +kernel

private lemma p3_abundancy_stop_step {M8 S8 step lo p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p3 : lo ≤ p3) (hp34 : p3 + step ≤ p4)
    (hstop : S8 * (lo + 1) * (lo + 1 + step) ≤ 2 * M8 * lo * (lo + step)) :
    S8 * (p3 + 1) * (p4 + 1) ≤ 2 * M8 * p3 * p4 := by
  have h1 : (p3 + 1) * lo ≤ p3 * (lo + 1) := succ_mul_le_of_le hlo_p3
  have h2 : (p4 + 1) * (lo + step) ≤ p4 * (lo + 1 + step) := by
    have := succ_mul_le_of_le (lo := lo + step) (p := p4) (by omega)
    simpa [show lo + step + 1 = lo + 1 + step by omega] using this
  have h12 : (p3 + 1) * (p4 + 1) * (lo * (lo + step)) ≤ p3 * p4 * ((lo + 1) * (lo + 1 + step)) := by
    calc (p3 + 1) * (p4 + 1) * (lo * (lo + step))
        = ((p3 + 1) * lo) * ((p4 + 1) * (lo + step)) := by ring
      _ ≤ (p3 * (lo + 1)) * (p4 * (lo + 1 + step)) := Nat.mul_le_mul h1 h2
      _ = p3 * p4 * ((lo + 1) * (lo + 1 + step)) := by ring
  have hmul : (S8 * (p3 + 1) * (p4 + 1)) * (lo * (lo + step)) ≤
      (2 * M8 * p3 * p4) * (lo * (lo + step)) := by
    calc (S8 * (p3 + 1) * (p4 + 1)) * (lo * (lo + step))
        = S8 * ((p3 + 1) * (p4 + 1) * (lo * (lo + step))) := by ring
      _ ≤ S8 * (p3 * p4 * ((lo + 1) * (lo + 1 + step))) := Nat.mul_le_mul_left S8 h12
      _ = (S8 * (lo + 1) * (lo + 1 + step)) * (p3 * p4) := by ring
      _ ≤ (2 * M8 * lo * (lo + step)) * (p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M8 * p3 * p4) * (lo * (lo + step)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (by omega) (by omega))

private lemma p2_abundancy_stop_step {M7 S7 step lo p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p2 : lo ≤ p2) (hp23 : p2 + step ≤ p3) (hp34 : p3 + step ≤ p4)
    (hstop : S7 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) ≤
      2 * M7 * lo * (lo + step) * (lo + 2 * step)) :
    S7 * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M7 * p2 * p3 * p4 := by
  have h1 : (p2 + 1) * lo ≤ p2 * (lo + 1) := succ_mul_le_of_le hlo_p2
  have h2 : (p3 + 1) * (lo + step) ≤ p3 * (lo + 1 + step) := by
    have := succ_mul_le_of_le (lo := lo + step) (p := p3) (by omega)
    simpa [show lo + step + 1 = lo + 1 + step by omega] using this
  have h3 : (p4 + 1) * (lo + 2 * step) ≤ p4 * (lo + 1 + 2 * step) := by
    have := succ_mul_le_of_le (lo := lo + 2 * step) (p := p4) (by omega)
    simpa [show lo + 2 * step + 1 = lo + 1 + 2 * step by omega] using this
  have h123 : (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + step) * (lo + 2 * step)) ≤
      p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step)) := by
    calc (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + step) * (lo + 2 * step))
        = ((p2 + 1) * lo) * ((p3 + 1) * (lo + step)) * ((p4 + 1) * (lo + 2 * step)) := by ring
      _ ≤ (p2 * (lo + 1)) * (p3 * (lo + 1 + step)) * (p4 * (lo + 1 + 2 * step)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step)) := by ring
  have hmul : (S7 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + step) * (lo + 2 * step)) ≤
      (2 * M7 * p2 * p3 * p4) * (lo * (lo + step) * (lo + 2 * step)) := by
    calc (S7 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + step) * (lo + 2 * step))
        = S7 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + step) * (lo + 2 * step))) := by ring
      _ ≤ S7 * (p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step))) :=
          Nat.mul_le_mul_left S7 h123
      _ = (S7 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step)) * (p2 * p3 * p4) := by ring
      _ ≤ (2 * M7 * lo * (lo + step) * (lo + 2 * step)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M7 * p2 * p3 * p4) * (lo * (lo + step) * (lo + 2 * step)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (mul_pos (by omega) (by omega)) (by omega))

private lemma p1_abundancy_stop_step {M6 S6 step lo p1 p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p1 : lo ≤ p1) (hp12 : p1 + step ≤ p2) (hp23 : p2 + step ≤ p3)
    (hp34 : p3 + step ≤ p4)
    (hstop : S6 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) * (lo + 1 + 3 * step) ≤
      2 * M6 * lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) :
    S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M6 * p1 * p2 * p3 * p4 := by
  have h1 : (p1 + 1) * lo ≤ p1 * (lo + 1) := succ_mul_le_of_le hlo_p1
  have h2 : (p2 + 1) * (lo + step) ≤ p2 * (lo + 1 + step) := by
    have := succ_mul_le_of_le (lo := lo + step) (p := p2) (by omega)
    simpa [show lo + step + 1 = lo + 1 + step by omega] using this
  have h3 : (p3 + 1) * (lo + 2 * step) ≤ p3 * (lo + 1 + 2 * step) := by
    have := succ_mul_le_of_le (lo := lo + 2 * step) (p := p3) (by omega)
    simpa [show lo + 2 * step + 1 = lo + 1 + 2 * step by omega] using this
  have h4 : (p4 + 1) * (lo + 3 * step) ≤ p4 * (lo + 1 + 3 * step) := by
    have := succ_mul_le_of_le (lo := lo + 3 * step) (p := p4) (by omega)
    simpa [show lo + 3 * step + 1 = lo + 1 + 3 * step by omega] using this
  have h1234 : (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) *
      (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) ≤
      p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) * (lo + 1 + 3 * step)) := by
    calc (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) *
            (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step))
        = ((p1 + 1) * lo) * ((p2 + 1) * (lo + step)) * ((p3 + 1) * (lo + 2 * step)) *
            ((p4 + 1) * (lo + 3 * step)) := by ring
      _ ≤ (p1 * (lo + 1)) * (p2 * (lo + 1 + step)) * (p3 * (lo + 1 + 2 * step)) *
            (p4 * (lo + 1 + 3 * step)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) *
            (lo + 1 + 3 * step)) := by ring
  have hmul : (S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
      (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) ≤
      (2 * M6 * p1 * p2 * p3 * p4) * (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) := by
    calc (S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) *
            (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step))
        = S6 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) *
            (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step))) := by ring
      _ ≤ S6 * (p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) *
            (lo + 1 + 3 * step))) := Nat.mul_le_mul_left S6 h1234
      _ = (S6 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) * (lo + 1 + 3 * step)) *
            (p1 * p2 * p3 * p4) := by ring
      _ ≤ (2 * M6 * lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) *
            (p1 * p2 * p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M6 * p1 * p2 * p3 * p4) *
            (lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul
    (mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega))

private lemma smallPrimeOk_of_prime {p : ℕ} (hp : p.Prime) (hp83 : 83 ≤ p) :
    smallPrimeOk p = true := by
  unfold smallPrimeOk
  have hq : ∀ q, 1 < q → q < p → (p % q != 0) = true := fun q h1 h2 =>
    bne_iff_ne.mpr (prime_mod_ne_zero_of_lt hp h1 h2)
  simp only [hq 2 (by decide) (by omega), hq 3 (by decide) (by omega),
    hq 5 (by decide) (by omega), hq 7 (by decide) (by omega),
    hq 11 (by decide) (by omega), hq 13 (by decide) (by omega),
    hq 17 (by decide) (by omega), hq 19 (by decide) (by omega),
    hq 23 (by decide) (by omega), hq 29 (by decide) (by omega),
    hq 31 (by decide) (by omega), hq 37 (by decide) (by omega),
    hq 41 (by decide) (by omega), hq 43 (by decide) (by omega),
    hq 47 (by decide) (by omega), hq 53 (by decide) (by omega),
    hq 59 (by decide) (by omega), hq 61 (by decide) (by omega),
    hq 67 (by decide) (by omega), hq 71 (by decide) (by omega),
    hq 73 (by decide) (by omega), hq 79 (by decide) (by omega), Bool.and_self]

private lemma okLin_of_prime {check7 reqNo3 : Bool} {p : ℕ} (hp : p.Prime) (hp83 : 83 ≤ p)
    (h3 : reqNo3 = true → (p + 1) % 3 ≠ 0) (h7 : check7 = true → (p + 1) % 7 ≠ 0)
    (h19 : (p + 1) % 19 ≠ 0) (h23 : (p + 1) % 23 ≠ 0) (h29 : (p + 1) % 29 ≠ 0)
    (h61 : (p + 1) % 61 ≠ 0) : okLin check7 reqNo3 p = true := by
  unfold okLin
  have hs := smallPrimeOk_of_prime hp hp83
  have hb3 : (!reqNo3 || (p + 1) % 3 != 0) = true := by
    cases reqNo3 <;> simp [bne_iff_ne, h3]
  have hb7 : (!check7 || (p + 1) % 7 != 0) = true := by
    cases check7 <;> simp [bne_iff_ne, h7]
  simp only [hs, hb3, hb7, bne_iff_ne.mpr h19, bne_iff_ne.mpr h23, bne_iff_ne.mpr h29,
    bne_iff_ne.mpr h61, Bool.and_self]

private lemma okSq_of_prime {check7 reqNo3 : Bool} {q : ℕ} (hq : q.Prime) (hq83 : 83 ≤ q)
    (h3 : reqNo3 = true → (q * q + q + 1) % 3 ≠ 0) (h7 : check7 = true → (q * q + q + 1) % 7 ≠ 0)
    (h19 : (q * q + q + 1) % 19 ≠ 0) (h23 : (q * q + q + 1) % 23 ≠ 0)
    (h29 : (q * q + q + 1) % 29 ≠ 0) (h61 : (q * q + q + 1) % 61 ≠ 0) :
    okSq check7 reqNo3 q = true := by
  unfold okSq
  dsimp only
  have hs := smallPrimeOk_of_prime hq hq83
  have hb3 : (!reqNo3 || (q * q + q + 1) % 3 != 0) = true := by
    cases reqNo3 <;> simp [bne_iff_ne, h3]
  have hb7 : (!check7 || (q * q + q + 1) % 7 != 0) = true := by
    cases check7 <;> simp [bne_iff_ne, h7]
  simp only [hs, hb3, hb7, bne_iff_ne.mpr h19, bne_iff_ne.mpr h23, bne_iff_ne.mpr h29,
    bne_iff_ne.mpr h61, Bool.and_self]

private lemma okCube_of_prime {q : ℕ} (hq : q.Prime) (hq83 : 83 ≤ q)
    (h3 : ((q + 1) * (q * q + 1)) % 3 ≠ 0) (h7 : ((q + 1) * (q * q + 1)) % 7 ≠ 0)
    (h19 : ((q + 1) * (q * q + 1)) % 19 ≠ 0) (h23 : ((q + 1) * (q * q + 1)) % 23 ≠ 0)
    (h29 : ((q + 1) * (q * q + 1)) % 29 ≠ 0) (h61 : ((q + 1) * (q * q + 1)) % 61 ≠ 0) :
    okCube q = true := by
  unfold okCube
  dsimp only
  simp only [smallPrimeOk_of_prime hq hq83, bne_iff_ne.mpr h3, bne_iff_ne.mpr h7,
    bne_iff_ne.mpr h19, bne_iff_ne.mpr h23, bne_iff_ne.mpr h29, bne_iff_ne.mpr h61, Bool.and_self]

private lemma checkP3Loop_sound {M8 S8 Delta step p3 p4 p3hi : ℕ} {check7 reqNo3 v3Cap : Bool}
    (hs : step = 2 ∨ step = 6) (hΔ_pos : 1 ≤ Delta)
    (hp3_le_hi : p3 ≤ p3hi)
    (hp3_mod : p3 % step = 1) (hp3_ok : okLin check7 reqNo3 p3 = true)
    (hp34 : p3 + step ≤ p4)
    (hS9_lt : S8 * (p3 + 1) < 2 * (M8 * p3))
    (hv3 : v3Cap = true → S8 * (p3 + 1) % 27 ≠ 0)
    (hEq : S8 * (p3 + 1) * (p4 + 1) = 2 * (M8 * p3) * p4 + Delta) :
    ∀ (fuel lo : ℕ), lo ≤ p3 → lo % step = 1 →
      checkP3Loop M8 S8 Delta step check7 reqNo3 v3Cap p3hi fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkP3Loop] at hok
  | fuel + 1, lo, hlo_le, hlo_mod, hok => by
    unfold checkP3Loop at hok
    have hnot_gt : ¬ (p3hi < lo) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p3
    · subst heq
      have hok1 := hok.1
      simp only [hp3_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hc1 : ¬ (2 * (M8 * lo) ≤ S8 * (lo + 1)) := by omega
      have hcv3 : ¬ (v3Cap = true ∧ (S8 * (lo + 1) % 27 == 0) = true) := fun ⟨hv, hm⟩ =>
        hv3 hv (by simpa using hm)
      simp only [hc1, hcv3, ↓reduceIte] at hok1
      set M9 := M8 * lo
      set S9 := S8 * (lo + 1)
      set D9 := 2 * M9 - S9
      have hD9_eq : D9 * p4 + Delta = S9 := by
        have h1 : S9 * p4 + D9 * p4 = 2 * M9 * p4 := by
          rw [← add_mul]; congr 1; omega
        have h2 : S9 * p4 + S9 = 2 * M9 * p4 + Delta := by
          calc S9 * p4 + S9 = S9 * (p4 + 1) := by ring
            _ = 2 * M9 * p4 + Delta := hEq
        omega
      have hS9_gt : D9 * (lo + step) + (Delta - 1) < S9 := by
        have h1 : D9 * (lo + step) ≤ D9 * p4 := Nat.mul_le_mul_left D9 hp34
        omega
      have hc2 : ¬ (S9 ≤ D9 * (lo + step) + (Delta - 1)) := by omega
      simp only [hc2, ↓reduceIte, bne_iff_ne] at hok1
      exact hok1 (Nat.mod_eq_zero_of_dvd ⟨p4, by omega⟩)
    · have hstep_pos : 0 < step := by rcases hs with rfl | rfl <;> decide
      exact checkP3Loop_sound hs hΔ_pos hp3_le_hi hp3_mod hp3_ok hp34 hS9_lt hv3 hEq
        fuel (lo + step) (add_step_le_of_lt_mod hstep_pos hlo_mod hp3_mod (by omega))
        (by rw [Nat.add_mod_right]; exact hlo_mod) hok.2

private lemma checkP2Loop_sound {M7 S7 Delta step f3 p2 p3 p4 : ℕ} {check7 reqNo3 v3Cap : Bool}
    (hs : step = 2 ∨ step = 6) (hΔ_pos : 1 ≤ Delta)
    (hp2_mod : p2 % step = 1) (hp3_mod : p3 % step = 1)
    (hp2_ok : okLin check7 reqNo3 p2 = true) (hp3_ok : okLin check7 reqNo3 p3 = true)
    (hp23 : p2 + step ≤ p3) (hp34 : p3 + step ≤ p4)
    (hS9_lt : S7 * (p2 + 1) * (p3 + 1) < 2 * (M7 * p2 * p3))
    (hv3_8 : v3Cap = true → S7 * (p2 + 1) % 27 ≠ 0)
    (hv3_9 : v3Cap = true → S7 * (p2 + 1) * (p3 + 1) % 27 ≠ 0)
    (hn_lt : M7 * p2 * p3 * p4 < LIMIT)
    (hEq : S7 * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M7 * p2 * p3) * p4 + Delta) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p2 → lo % step = 1 →
      checkP2Loop M7 S7 Delta step check7 reqNo3 v3Cap f3 fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkP2Loop] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_mod, hok => by
    unfold checkP2Loop at hok
    have hnot_lim : ¬ (LIMIT ≤ M7 * lo * (lo + step) * (lo + 2 * step)) := by
      intro hlim
      have h1 : M7 * lo * (lo + step) * (lo + 2 * step) ≤ M7 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hlo_le) (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S7 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) ≤
        2 * M7 * lo * (lo + step) * (lo + 2 * step)) := by
      intro hstop
      have hab := p2_abundancy_stop_step hlo1 hlo_le hp23 hp34 hstop
      have hassoc : 2 * (M7 * p2 * p3) * p4 = 2 * M7 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc, hΔ_pos]
    simp only [hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p2
    · subst heq
      have hok1 := hok.1
      simp only [hp2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M8 := M7 * lo
      set S8 := S7 * (lo + 1)
      have hS8_lt : S8 < 2 * M8 := deficient_mul_left_a1 hS9_lt
      have hc1 : ¬ (2 * M8 ≤ S8) := by omega
      have hcv3 : ¬ (v3Cap = true ∧ (S8 % 27 == 0) = true) := fun ⟨hv, hm⟩ =>
        hv3_8 hv (by simpa using hm)
      simp only [hc1, hcv3, ↓reduceIte, Bool.and_eq_true] at hok1
      set D8 := 2 * M8 - S8
      set p3lo := alignStep step (max (lo + step) (S8 / D8 + 1))
      set p3hi := min (Nat.sqrt (LIMIT / M8)) ((2 * S8) / D8 + step)
      have hp3_ge_div : S8 / D8 + 1 ≤ p3 := by
        have hSD : S8 < D8 * p3 := by
          have h1 : S8 * p3 + D8 * p3 = 2 * M8 * p3 := by rw [← add_mul]; congr 1; omega
          have h2 : S8 * p3 + S8 < 2 * M8 * p3 := by
            calc S8 * p3 + S8 = S8 * (p3 + 1) := by ring
              _ < 2 * (M8 * p3) := hS9_lt
              _ = 2 * M8 * p3 := by ring
          omega
        have hdiv : D8 * (S8 / D8) ≤ S8 := Nat.mul_div_le S8 D8
        have hlt : S8 / D8 < p3 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv hSD)
        omega
      have hlo_spec := alignStep_spec hs (max_le hp23 hp3_ge_div) hp3_mod
      have hp3_le_hi : p3 ≤ p3hi := by
        by_contra hgt; push Not at hgt
        have hg := hok1.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
        rcases hg with hlim' | hstop'
        · have h1 : M8 * (p3hi + 1) * (p3hi + 1 + step) ≤ M8 * p3 * p4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left M8 hgt) (by omega)
          omega
        · have hab := p3_abundancy_stop_step (M8 := M8) (S8 := S8) (step := step) (lo := p3hi + 1)
            (Nat.succ_pos p3hi) hgt hp34 (by simpa [show p3hi + 1 + 1 = p3hi + 2 by omega,
              show p3hi + 1 + 1 + step = p3hi + 2 + step by omega] using hstop')
          have hassoc : 2 * (M8 * p3) * p4 = 2 * M8 * p3 * p4 := by ring
          linarith only [hab, hEq, hassoc, hΔ_pos]
      exact checkP3Loop_sound hs hΔ_pos hp3_le_hi hp3_mod hp3_ok hp34 hS9_lt hv3_9 hEq
        f3 p3lo hlo_spec.1 hlo_spec.2 hok1.2
    · have hstep_pos : 0 < step := by rcases hs with rfl | rfl <;> decide
      exact checkP2Loop_sound hs hΔ_pos hp2_mod hp3_mod hp2_ok hp3_ok hp23 hp34
        hS9_lt hv3_8 hv3_9 hn_lt hEq fuel (lo + step) (by omega)
        (add_step_le_of_lt_mod hstep_pos hlo_mod hp2_mod (by omega))
        (by rw [Nat.add_mod_right]; exact hlo_mod) hok.2

private lemma checkA1Loop_sound {M6 S6 Delta step f2 f3 p1 p2 p3 p4 : ℕ} {check7 reqNo3 v3Cap : Bool}
    (hs : step = 2 ∨ step = 6) (hΔ_pos : 1 ≤ Delta)
    (hp1_mod : p1 % step = 1) (hp2_mod : p2 % step = 1) (hp3_mod : p3 % step = 1)
    (hp1_ok : okLin check7 reqNo3 p1 = true) (hp2_ok : okLin check7 reqNo3 p2 = true)
    (hp3_ok : okLin check7 reqNo3 p3 = true)
    (hp12 : p1 + step ≤ p2) (hp23 : p2 + step ≤ p3) (hp34 : p3 + step ≤ p4)
    (hS9_lt : S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M6 * p1 * p2 * p3))
    (hv3_7 : v3Cap = true → S6 * (p1 + 1) % 27 ≠ 0)
    (hv3_8 : v3Cap = true → S6 * (p1 + 1) * (p2 + 1) % 27 ≠ 0)
    (hv3_9 : v3Cap = true → S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) % 27 ≠ 0)
    (hn_lt : M6 * p1 * p2 * p3 * p4 < LIMIT)
    (hEq : S6 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M6 * p1 * p2 * p3) * p4 + Delta) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p1 → lo % step = 1 →
      checkA1Loop M6 S6 Delta step check7 reqNo3 v3Cap f2 f3 fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkA1Loop] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_mod, hok => by
    unfold checkA1Loop at hok
    have hnot_lim : ¬ (LIMIT ≤ M6 * lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) := by
      intro hlim
      have h1 : M6 * lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step) ≤ M6 * p1 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hlo_le) (by omega))
          (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S6 * (lo + 1) * (lo + 1 + step) * (lo + 1 + 2 * step) * (lo + 1 + 3 * step) ≤
        2 * M6 * lo * (lo + step) * (lo + 2 * step) * (lo + 3 * step)) := by
      intro hstop
      have hab := p1_abundancy_stop_step hlo1 hlo_le hp12 hp23 hp34 hstop
      have hassoc : 2 * (M6 * p1 * p2 * p3) * p4 = 2 * M6 * p1 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc, hΔ_pos]
    simp only [hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p1
    · subst heq
      have hok1 := hok.1
      simp only [hp1_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M7 := M6 * lo
      set S7 := S6 * (lo + 1)
      have hS8_lt : S7 * (p2 + 1) < 2 * (M7 * p2) := deficient_mul_left_a1 hS9_lt
      have hS7_lt : S7 < 2 * M7 := deficient_mul_left_a1 hS8_lt
      have hc1 : ¬ (2 * M7 ≤ S7) := by omega
      have hcv3 : ¬ (v3Cap = true ∧ (S7 % 27 == 0) = true) := fun ⟨hv, hm⟩ =>
        hv3_7 hv (by simpa using hm)
      simp only [hc1, hcv3, ↓reduceIte] at hok1
      exact checkP2Loop_sound hs hΔ_pos hp2_mod hp3_mod hp2_ok hp3_ok hp23 hp34
        hS9_lt hv3_8 hv3_9 hn_lt hEq f2 (lo + step) (by omega) hp12
        (by rw [Nat.add_mod_right]; exact hlo_mod) hok1
    · have hstep_pos : 0 < step := by rcases hs with rfl | rfl <;> decide
      exact checkA1Loop_sound hs hΔ_pos hp1_mod hp2_mod hp3_mod hp1_ok hp2_ok hp3_ok
        hp12 hp23 hp34 hS9_lt hv3_7 hv3_8 hv3_9 hn_lt hEq fuel (lo + step) (by omega)
        (add_step_le_of_lt_mod hstep_pos hlo_mod hp1_mod (by omega))
        (by rw [Nat.add_mod_right]; exact hlo_mod) hok.2

private lemma checkOneSqLoop_sound {M6 S6 Delta step r1Start f2 f3 q r1 r2 r3 : ℕ}
    {check7 reqNo3 v3Cap : Bool}
    (hs : step = 2 ∨ step = 6) (hΔ_pos : 1 ≤ Delta)
    (hr1Start_pos : 1 ≤ r1Start) (hr1Start_mod : r1Start % step = 1)
    (hq_mod : q % step = if step = 2 then 1 else 5)
    (hr1_mod : r1 % step = 1) (hr2_mod : r2 % step = 1)
    (hq_ok : okSq check7 reqNo3 q = true)
    (hr1_ok : okLin check7 reqNo3 r1 = true) (hr2_ok : okLin check7 reqNo3 r2 = true)
    (hr1_ge : r1Start ≤ r1) (hr12 : r1 + step ≤ r2) (hr23 : r2 + step ≤ r3)
    (hS9_lt : S6 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) < 2 * (M6 * q * q * r1 * r2))
    (hv3_q : v3Cap = true → S6 * (q * q + q + 1) % 27 ≠ 0)
    (hv3_8 : v3Cap = true → S6 * (q * q + q + 1) * (r1 + 1) % 27 ≠ 0)
    (hv3_9 : v3Cap = true → S6 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) % 27 ≠ 0)
    (hn_lt : M6 * q * q * r1 * r2 * r3 < LIMIT)
    (hEq : S6 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) =
      2 * (M6 * q * q * r1 * r2) * r3 + Delta) :
    ∀ (fuel lo : ℕ), lo ≤ q → lo % step = (if step = 2 then 1 else 5) →
      checkOneSqLoop M6 S6 Delta step r1Start check7 reqNo3 v3Cap f2 f3 fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkOneSqLoop] at hok
  | fuel + 1, lo, hlo_le, hlo_mod, hok => by
    unfold checkOneSqLoop at hok
    have hnot_lim : ¬ (LIMIT ≤ M6 * lo * lo * r1Start * (r1Start + step) * (r1Start + 2 * step)) := by
      intro hlim
      have h1 : M6 * lo * lo * r1Start * (r1Start + step) * (r1Start + 2 * step) ≤
          M6 * q * q * r1 * r2 * r3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left M6 hlo_le) hlo_le) hr1_ge) (by omega)) (by omega)
      omega
    simp only [hnot_lim, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = q
    · subst heq
      have hok1 := hok.1
      simp only [hq_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set Mq := M6 * lo * lo
      set Sq := S6 * (lo * lo + lo + 1)
      have hS8_lt : Sq * (r1 + 1) < 2 * (Mq * r1) := deficient_mul_left_a1 hS9_lt
      have hSq_lt : Sq < 2 * Mq := deficient_mul_left_a1 hS8_lt
      have hc1 : ¬ (2 * Mq ≤ Sq) := by omega
      have hcv3 : ¬ (v3Cap = true ∧ (Sq % 27 == 0) = true) := fun ⟨hv, hm⟩ =>
        hv3_q hv (by simpa using hm)
      simp only [hc1, hcv3, ↓reduceIte] at hok1
      exact checkP2Loop_sound hs hΔ_pos hr1_mod hr2_mod hr1_ok hr2_ok hr12 hr23
        hS9_lt hv3_8 hv3_9 hn_lt hEq f2 r1Start hr1Start_pos hr1_ge hr1Start_mod hok1
    · exact checkOneSqLoop_sound hs hΔ_pos hr1Start_pos hr1Start_mod hq_mod hr1_mod hr2_mod
        hq_ok hr1_ok hr2_ok hr1_ge hr12 hr23 hS9_lt hv3_q hv3_8 hv3_9 hn_lt hEq fuel (lo + step)
        (add_step_le_of_lt_mod_q hs hlo_mod hq_mod (by omega))
        (by rw [Nat.add_mod_right]; exact hlo_mod) hok.2

private lemma checkTwoSqInner_sound {Mq1 Sq1 q2 r1 r2 : ℕ}
    (hq2_m6 : q2 % 6 = 5) (hr1_m6 : r1 % 6 = 1)
    (hq2_ok : okSq true true q2 = true) (hr1_ok : okLin true true r1 = true)
    (hr1_103 : 103 ≤ r1) (hr12 : r1 + 6 ≤ r2)
    (hS9_lt : Sq1 * (q2 * q2 + q2 + 1) * (r1 + 1) < 2 * (Mq1 * q2 * q2 * r1))
    (hn_lt : Mq1 * q2 * q2 * r1 * r2 < LIMIT)
    (hEq : Sq1 * (q2 * q2 + q2 + 1) * (r1 + 1) * (r2 + 1) =
      2 * (Mq1 * q2 * q2 * r1) * r2 + 18) :
    ∀ (fuel lo : ℕ), lo ≤ q2 → lo % 6 = 5 → checkTwoSqInner Mq1 Sq1 fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkTwoSqInner] at hok
  | fuel + 1, lo, hlo_le, hlo_m6, hok => by
    unfold checkTwoSqInner at hok
    have hnot_lim : ¬ (LIMIT ≤ Mq1 * lo * lo * 103 * 109) := by
      intro hlim
      have h1 : Mq1 * lo * lo * 103 * 109 ≤ Mq1 * q2 * q2 * r1 * r2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left Mq1 hlo_le) hlo_le)
          hr1_103) (by omega)
      omega
    simp only [hnot_lim, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = q2
    · subst heq
      have hok1 := hok.1
      simp only [hq2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set Mq := Mq1 * lo * lo
      set Sq := Sq1 * (lo * lo + lo + 1)
      have hSq_lt : Sq < 2 * Mq := deficient_mul_left_a1 hS9_lt
      have hc1 : ¬ (2 * Mq ≤ Sq) := by omega
      simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hok1
      set D8 := 2 * Mq - Sq
      set r1lo := alignStep 6 (max 103 (Sq / D8 + 1))
      set p3hi := min (Nat.sqrt (LIMIT / Mq)) ((2 * Sq) / D8 + 6)
      have hr1_ge_div : Sq / D8 + 1 ≤ r1 := by
        have hSD : Sq < D8 * r1 := by
          have h1 : Sq * r1 + D8 * r1 = 2 * Mq * r1 := by rw [← add_mul]; congr 1; omega
          have h2 : Sq * r1 + Sq < 2 * Mq * r1 := by
            calc Sq * r1 + Sq = Sq * (r1 + 1) := by ring
              _ < 2 * (Mq * r1) := hS9_lt
              _ = 2 * Mq * r1 := by ring
          omega
        have hdiv : D8 * (Sq / D8) ≤ Sq := Nat.mul_div_le Sq D8
        have hlt : Sq / D8 < r1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv hSD)
        omega
      have hlo_spec := alignStep_spec (Or.inr rfl) (max_le hr1_103 hr1_ge_div) hr1_m6
      have hr1_le_hi : r1 ≤ p3hi := by
        by_contra hgt; push Not at hgt
        have hg := hok1.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
        rcases hg with hlim' | hstop'
        · have h1 : Mq * (p3hi + 1) * (p3hi + 7) ≤ Mq * r1 * r2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left Mq hgt) (by omega)
          omega
        · have hab := p3_abundancy_stop_step (M8 := Mq) (S8 := Sq) (step := 6) (lo := p3hi + 1)
            (Nat.succ_pos p3hi) hgt hr12 (by simpa [show p3hi + 1 + 1 = p3hi + 2 by omega,
              show p3hi + 1 + 6 = p3hi + 7 by omega, show p3hi + 1 + 1 + 6 = p3hi + 8 by omega] using hstop')
          have hassoc : 2 * (Mq * r1) * r2 = 2 * Mq * r1 * r2 := by ring
          linarith only [hab, hEq, hassoc]
      exact checkP3Loop_sound (Or.inr rfl) (by decide) hr1_le_hi hr1_m6 hr1_ok hr12 hS9_lt
        (fun h => by cases h) hEq 20 r1lo hlo_spec.1 hlo_spec.2 hok1.2
    · exact checkTwoSqInner_sound hq2_m6 hr1_m6 hq2_ok hr1_ok hr1_103 hr12 hS9_lt hn_lt hEq
        fuel (lo + 6) (by omega) (by omega) hok.2

private lemma checkTwoSqLoop_sound {q1 q2 r1 r2 : ℕ}
    (hq1_m6 : q1 % 6 = 5) (hq2_m6 : q2 % 6 = 5) (hr1_m6 : r1 % 6 = 1)
    (hq1_ok : okSq true true q1 = true) (hq2_ok : okSq true true q2 = true)
    (hr1_ok : okLin true true r1 = true)
    (hq12 : q1 + 6 ≤ q2) (hr1_103 : 103 ≤ r1) (hr12 : r1 + 6 ≤ r2)
    (hS9_lt : S6_0 * (q1 * q1 + q1 + 1) * (q2 * q2 + q2 + 1) * (r1 + 1) <
      2 * (M6_0 * q1 * q1 * q2 * q2 * r1))
    (hn_lt : M6_0 * q1 * q1 * q2 * q2 * r1 * r2 < LIMIT)
    (hEq : S6_0 * (q1 * q1 + q1 + 1) * (q2 * q2 + q2 + 1) * (r1 + 1) * (r2 + 1) =
      2 * (M6_0 * q1 * q1 * q2 * q2 * r1) * r2 + 18) :
    ∀ (fuel lo : ℕ), lo ≤ q1 → lo % 6 = 5 → checkTwoSqLoop fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkTwoSqLoop] at hok
  | fuel + 1, lo, hlo_le, hlo_m6, hok => by
    unfold checkTwoSqLoop at hok
    have hnot_lim : ¬ (LIMIT ≤ M6_0 * lo * lo * (lo + 6) * (lo + 6) * 103 * 109) := by
      intro hlim
      have h1 : M6_0 * lo * lo * (lo + 6) * (lo + 6) * 103 * 109 ≤
          M6_0 * q1 * q1 * q2 * q2 * r1 * r2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left M6_0 hlo_le) hlo_le) (by omega)) (by omega)) hr1_103) (by omega)
      omega
    simp only [hnot_lim, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = q1
    · subst heq
      have hok1 := hok.1
      simp only [hq1_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set Mq1 := M6_0 * lo * lo
      set Sq1 := S6_0 * (lo * lo + lo + 1)
      have hSq2_lt : Sq1 * (q2 * q2 + q2 + 1) < 2 * (Mq1 * q2 * q2) := deficient_mul_left_a1 hS9_lt
      have hSq1_lt : Sq1 < 2 * Mq1 := deficient_mul_left_sq hSq2_lt
      have hc1 : ¬ (2 * Mq1 ≤ Sq1) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      exact checkTwoSqInner_sound hq2_m6 hr1_m6 hq2_ok hr1_ok hr1_103 hr12
        hS9_lt hn_lt hEq 40 (lo + 6) hq12 (by omega) hok1
    · exact checkTwoSqLoop_sound hq1_m6 hq2_m6 hr1_m6 hq1_ok hq2_ok hr1_ok hq12 hr1_103 hr12
        hS9_lt hn_lt hEq fuel (lo + 6) (by omega) (by omega) hok.2

private lemma checkCubeLoop_sound {q r1 r2 r3 : ℕ}
    (hq_m6 : q % 6 = 1) (hr1_m6 : r1 % 6 = 1) (hr2_m6 : r2 % 6 = 1)
    (hq_ok : okCube q = true) (hr1_ok : okLin true true r1 = true) (hr2_ok : okLin true true r2 = true)
    (hr1_103 : 103 ≤ r1) (hr12 : r1 + 6 ≤ r2) (hr23 : r2 + 6 ≤ r3)
    (hS9_lt : S6_0 * sigmaPE q 3 * (r1 + 1) * (r2 + 1) < 2 * (M6_0 * q * q * q * r1 * r2))
    (hn_lt : M6_0 * q * q * q * r1 * r2 * r3 < LIMIT)
    (hEq : S6_0 * sigmaPE q 3 * (r1 + 1) * (r2 + 1) * (r3 + 1) =
      2 * (M6_0 * q * q * q * r1 * r2) * r3 + 18) :
    ∀ (fuel lo : ℕ), lo ≤ q → lo % 6 = 1 → checkCubeLoop fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkCubeLoop] at hok
  | fuel + 1, lo, hlo_le, hlo_m6, hok => by
    unfold checkCubeLoop at hok
    have hnot_lim : ¬ (LIMIT ≤ M6_0 * lo * lo * lo * 103 * 109 * 115) := by
      intro hlim
      have h1 : M6_0 * lo * lo * lo * 103 * 109 * 115 ≤ M6_0 * q * q * q * r1 * r2 * r3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left M6_0 hlo_le) hlo_le) hlo_le) hr1_103) (by omega)) (by omega)
      omega
    simp only [hnot_lim, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = q
    · subst heq
      have hok1 := hok.1
      simp only [hq_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set Mq := M6_0 * lo * lo * lo
      set Sq := S6_0 * sigmaPE lo 3
      have hS8_lt : Sq * (r1 + 1) < 2 * (Mq * r1) := deficient_mul_left_a1 hS9_lt
      have hSq_lt : Sq < 2 * Mq := deficient_mul_left_a1 hS8_lt
      have hc1 : ¬ (2 * Mq ≤ Sq) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      exact checkP2Loop_sound (Or.inr rfl) (by decide) hr1_m6 hr2_m6 hr1_ok hr2_ok hr12 hr23
        hS9_lt (fun h => by cases h) (fun h => by cases h) hn_lt hEq 25 103 (by norm_num)
        hr1_103 (by decide) hok1
    · exact checkCubeLoop_sound hq_m6 hr1_m6 hr2_m6 hq_ok hr1_ok hr2_ok hr1_103 hr12 hr23
        hS9_lt hn_lt hEq fuel (lo + 6) (by omega) (by omega) hok.2

private lemma extract_prefix_loops {Delta step p1Start qStart v3Need f1 f2 f3 fq e19 e23 e29 e61 : ℕ}
    {check7 reqNo3 v3Cap : Bool}
    (hok : checkAllPrefixes Delta step p1Start qStart check7 reqNo3 v3Cap v3Need f1 f2 f3 fq = true)
    (he19_1 : 1 ≤ e19) (he19_4 : e19 ≤ 4) (he23_1 : 1 ≤ e23) (he23_4 : e23 ≤ 4)
    (he29_1 : 1 ≤ e29) (he29_4 : e29 ≤ 4) (he61_1 : 1 ≤ e61) (he61_3 : e61 ≤ 3)
    (hlim : ¬ LIMIT ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * 83 * 89 * 97 * 101)
    (hS6_lt : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61))
    (h19 : (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 19 ≠ 0)
    (h23 : (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 23 ≠ 0)
    (h29 : (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 29 ≠ 0)
    (h61 : (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 61 ≠ 0)
    (h7 : check7 = true → (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 7 ≠ 0)
    (hv0 : v3Need = 0 → (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 3 ≠ 0)
    (hv1 : v3Need = 1 → (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 3 = 0 ∧
      (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 9 ≠ 0)
    (hv2 : v3Need = 2 → (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 9 = 0 ∧
      (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) % 27 ≠ 0) :
    checkA1Loop (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61)
      (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61)
      Delta step check7 reqNo3 v3Cap f2 f3 f1 p1Start = true ∧
    checkOneSqLoop (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61)
      (40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61)
      Delta step p1Start check7 reqNo3 v3Cap f2 f3 fq qStart = true := by
  unfold checkAllPrefixes at hok
  have h1 := List.all_eq_true.mp hok e19 (mem_range'_of_le he19_1 (Nat.lt_succ_of_le he19_4))
  have h2 := List.all_eq_true.mp h1 e23 (mem_range'_of_le he23_1 (Nat.lt_succ_of_le he23_4))
  have h3 := List.all_eq_true.mp h2 e29 (mem_range'_of_le he29_1 (Nat.lt_succ_of_le he29_4))
  have h4 := List.all_eq_true.mp h3 e61 (mem_range'_of_le he61_1 (Nat.lt_succ_of_le he61_3))
  set M6 := 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61
  set S6 := 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61
  have hc2 : ¬ (2 * M6 ≤ S6) := by omega
  have hc3 : (S6 % 19 == 0 || S6 % 23 == 0 || S6 % 29 == 0 || S6 % 61 == 0) = false := by
    simp [beq_eq_false_iff_ne, h19, h23, h29, h61]
  have hc7 : (check7 && (S6 % 7 == 0)) = false := by
    cases check7 <;> simp [beq_eq_false_iff_ne, h7]
  have hcv0 : (v3Need == 0 && (S6 % 3 == 0)) = false := by
    by_cases h : v3Need = 0
    · simp [h, beq_eq_false_iff_ne, hv0 h]
    · simp [beq_eq_false_iff_ne.mpr h]
  have hcv1 : (v3Need == 1 && (S6 % 3 != 0 || S6 % 9 == 0)) = false := by
    by_cases h : v3Need = 1
    · have ⟨ha, hb⟩ := hv1 h; simp [h, beq_eq_false_iff_ne, ha, hb]
    · simp [beq_eq_false_iff_ne.mpr h]
  have hcv2 : (v3Need == 2 && (S6 % 9 != 0 || S6 % 27 == 0)) = false := by
    by_cases h : v3Need = 2
    · have ⟨ha, hb⟩ := hv2 h; simp [h, beq_eq_false_iff_ne, ha, hb]
    · simp [beq_eq_false_iff_ne.mpr h]
  simp only [hlim, hc2, hc3, hc7, hcv0, hcv1, hcv2, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at h4
  exact h4

private lemma not_three_dvd_S6_kill {e19 e23 e29 e61 : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29) (he61 : 1 ≤ e61)
    (hlim : ¬ LIMIT ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * 83 * 89 * 97 * 101)
    (h3 : ¬ 3 ∣ 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61)
    (h7 : ¬ 7 ∣ 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61) : False := by
  have h3_23 : ¬ 3 ∣ sigmaPE 23 e23 := fun h => h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h7_23 : ¬ 7 ∣ sigmaPE 23 e23 := fun h => h7 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h3_29 : ¬ 3 ∣ sigmaPE 29 e29 := fun h => h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have he23_ev : e23 % 2 = 0 := even_exp_of_not_three_dvd_mod2 (by decide) h3_23
  have he29_ev : e29 % 2 = 0 := even_exp_of_not_three_dvd_mod2 (by decide) h3_29
  have he23_4 : 4 ≤ e23 := by
    by_contra hlt; push Not at hlt
    have h2 : e23 = 2 := by omega
    subst h2; exact h7_23 (by norm_num [sigmaPE])
  have he29_2 : 2 ≤ e29 := by omega
  have h19p : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
  have h23p : 23 ^ 4 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_4
  have h29p : 29 ^ 2 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) he29_2
  have h61p : 61 ≤ 61 ^ e61 := Nat.le_self_pow (by omega) 61
  have hM6 : 27 * 7 * 19 * 23 ^ 4 * 29 ^ 2 * 61 ≤ 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7) h19p) h23p) h29p) h61p
  have hbig : LIMIT ≤ 27 * 7 * 19 * 23 ^ 4 * 29 ^ 2 * 61 * 83 * 89 * 97 * 101 := by norm_num [LIMIT]
  exact hlim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6)))))

private lemma dispatch_a1_or_1sq
    {M6 S6 Delta step p1Start qStart f1 f2 f3 fq p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    {check7 reqNo3 v3Cap : Bool}
    (hs : step = 2 ∨ step = 6) (hΔ_pos : 1 ≤ Delta)
    (hp1Start_pos : 1 ≤ p1Start) (hp1Start_mod : p1Start % step = 1)
    (hqStart_mod : qStart % step = if step = 2 then 1 else 5)
    (hstep_req : step = 6 → reqNo3 = true)
    (hstart_lin : ∀ {p : ℕ}, p.Prime → 83 ≤ p → p % step = 1 → (check7 = true → (p + 1) % 7 ≠ 0) → p1Start ≤ p)
    (hstart_sq : ∀ {q : ℕ}, 83 ≤ q → q % step = (if step = 2 then 1 else 5) → (q * q + q + 1) % 19 ≠ 0 → qStart ≤ q)
    (hok_a1 : checkA1Loop M6 S6 Delta step check7 reqNo3 v3Cap f2 f3 f1 p1Start = true)
    (hok_sq : checkOneSqLoop M6 S6 Delta step p1Start check7 reqNo3 v3Cap f2 f3 fq qStart = true)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_83 : 83 ≤ p1) (hp12_lt : p1 < p2) (hp23_lt : p2 < p3) (hp34_lt : p3 < p4)
    (hn_lt : M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hn_eq : n = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = S6 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq_Δ : S = 2 * n + Delta)
    (hdef9 : S6 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : S6 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (M6 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (h27_ndS : v3Cap = true → ¬ 27 ∣ S)
    (h3_p1 : reqNo3 = true → ¬ 3 ∣ sigmaPE p1 a1) (h3_p2 : reqNo3 = true → ¬ 3 ∣ sigmaPE p2 a2)
    (h3_p3 : reqNo3 = true → ¬ 3 ∣ sigmaPE p3 a3) (h3_p4 : reqNo3 = true → ¬ 3 ∣ sigmaPE p4 a4)
    (h7_p1 : check7 = true → sigmaPE p1 a1 % 7 ≠ 0) (h7_p2 : check7 = true → sigmaPE p2 a2 % 7 ≠ 0)
    (h7_p3 : check7 = true → sigmaPE p3 a3 % 7 ≠ 0) (h7_p4 : check7 = true → sigmaPE p4 a4 % 7 ≠ 0)
    (h19_p1 : sigmaPE p1 a1 % 19 ≠ 0) (h19_p2 : sigmaPE p2 a2 % 19 ≠ 0)
    (h19_p3 : sigmaPE p3 a3 % 19 ≠ 0) (h19_p4 : sigmaPE p4 a4 % 19 ≠ 0)
    (h23_p1 : sigmaPE p1 a1 % 23 ≠ 0) (h23_p2 : sigmaPE p2 a2 % 23 ≠ 0)
    (h23_p3 : sigmaPE p3 a3 % 23 ≠ 0) (h23_p4 : sigmaPE p4 a4 % 23 ≠ 0)
    (h29_p1 : sigmaPE p1 a1 % 29 ≠ 0) (h29_p2 : sigmaPE p2 a2 % 29 ≠ 0)
    (h29_p3 : sigmaPE p3 a3 % 29 ≠ 0) (h29_p4 : sigmaPE p4 a4 % 29 ≠ 0)
    (h61_p1 : sigmaPE p1 a1 % 61 ≠ 0) (h61_p2 : sigmaPE p2 a2 % 61 ≠ 0)
    (h61_p3 : sigmaPE p3 a3 % 61 ≠ 0) (h61_p4 : sigmaPE p4 a4 % 61 ≠ 0)
    (hcases : (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2)) : False := by
  have hstep_pos : 0 < step := by rcases hs with rfl | rfl <;> decide
  have hmod_lin : ∀ {p : ℕ}, p.Prime → 83 ≤ p → (reqNo3 = true → ¬ 3 ∣ p + 1) → p % step = 1 := by
    intro p hp hp83 h3
    rcases hs with rfl | rfl
    · have h2 := prime_mod_ne_zero_of_lt (q := 2) hp (by decide) (by omega)
      omega
    · exact mod6_eq_one_of_prime hp (by omega) (h3 (hstep_req rfl))
  have hmod_sq : ∀ {q : ℕ}, q.Prime → 83 ≤ q → (reqNo3 = true → ¬ 3 ∣ q * q + q + 1) →
      q % step = (if step = 2 then 1 else 5) := by
    intro q hq hq83 h3
    rcases hs with rfl | rfl
    · simp only [↓reduceIte]
      have h2 := prime_mod_ne_zero_of_lt (q := 2) hq (by decide) (by omega)
      omega
    · simp only [show ¬ (6 = 2) by decide, ↓reduceIte]
      exact mod6_eq_five_of_prime_sq hq (by omega) (h3 (hstep_req rfl))
  have hv3_of_dvd : ∀ {x : ℕ}, x ∣ S → v3Cap = true → x % 27 ≠ 0 := fun hxd hv hm =>
    h27_ndS hv (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hxd)
  have h3mod : ∀ {x : ℕ}, (reqNo3 = true → ¬ 3 ∣ x) → (reqNo3 = true → x % 3 ≠ 0) :=
    fun h hr hm => h hr (Nat.dvd_of_mod_eq_zero hm)
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [sigmaPE, pow_one, one_mul] at hn_lt hn_eq hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3
    simp only [sigmaPE, one_mul] at h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
    have hm1 := hmod_lin hp1_p hp1_83 h3_p1
    have hm2 := hmod_lin hp2_p (by omega) h3_p2
    have hm3 := hmod_lin hp3_p (by omega) h3_p3
    have hm4 := hmod_lin hp4_p (by omega) h3_p4
    exact checkA1Loop_sound hs hΔ_pos hm1 hm2 hm3
      (okLin_of_prime hp1_p hp1_83 (h3mod h3_p1) h7_p1 h19_p1 h23_p1 h29_p1 h61_p1)
      (okLin_of_prime hp2_p (by omega) (h3mod h3_p2) h7_p2 h19_p2 h23_p2 h29_p2 h61_p2)
      (okLin_of_prime hp3_p (by omega) (h3mod h3_p3) h7_p3 h19_p3 h23_p3 h29_p3 h61_p3)
      (add_step_le_of_lt_mod hstep_pos hm1 hm2 hp12_lt)
      (add_step_le_of_lt_mod hstep_pos hm2 hm3 hp23_lt)
      (add_step_le_of_lt_mod hstep_pos hm3 hm4 hp34_lt)
      hdef9
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨p4 + 1, by ring⟩))
      hn_lt (by rw [← hsig_eq, hS_eq_Δ, hn_eq]; ring)
      f1 p1Start hp1Start_pos (hstart_lin hp1_p hp1_83 hm1 h7_p1) hp1Start_mod hok_a1
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_lt hn_eq hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3
    simp only [sigmaPE, one_mul] at h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
    have hq_alg : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef9 h3_p1 h7_p1 h19_p1 h23_p1 h29_p1 h61_p1
    have hmq := hmod_sq hp1_p hp1_83 h3_p1
    have hm1 := hmod_lin hp2_p (by omega) h3_p2
    have hm2 := hmod_lin hp3_p (by omega) h3_p3
    have hm3 := hmod_lin hp4_p (by omega) h3_p4
    exact checkOneSqLoop_sound hs hΔ_pos hp1Start_pos hp1Start_mod hmq hm1 hm2
      (okSq_of_prime hp1_p hp1_83 (h3mod h3_p1) h7_p1 h19_p1 h23_p1 h29_p1 h61_p1)
      (okLin_of_prime hp2_p (by omega) (h3mod h3_p2) h7_p2 h19_p2 h23_p2 h29_p2 h61_p2)
      (okLin_of_prime hp3_p (by omega) (h3mod h3_p3) h7_p3 h19_p3 h23_p3 h29_p3 h61_p3)
      (hstart_lin hp2_p (by omega) hm1 h7_p2)
      (add_step_le_of_lt_mod hstep_pos hm1 hm2 hp23_lt)
      (add_step_le_of_lt_mod hstep_pos hm2 hm3 hp34_lt)
      (by simpa [show M6 * (p1 * p1) * p2 * p3 = M6 * p1 * p1 * p2 * p3 by ring] using hdef9)
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨p4 + 1, by ring⟩))
      (by simpa [show M6 * (p1 * p1) * p2 * p3 * p4 = M6 * p1 * p1 * p2 * p3 * p4 by ring] using hn_lt)
      (by rw [← hsig_eq, hS_eq_Δ, hn_eq]; ring)
      fq qStart (hstart_sq hp1_83 hmq h19_p1) hqStart_mod hok_sq
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_lt hn_eq hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3
    simp only [sigmaPE, one_mul] at h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
    have hq_alg : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef9 h3_p2 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2
    have hmq := hmod_sq hp2_p (by omega) h3_p2
    have hm1 := hmod_lin hp1_p hp1_83 h3_p1
    have hm2 := hmod_lin hp3_p (by omega) h3_p3
    have hm3 := hmod_lin hp4_p (by omega) h3_p4
    exact checkOneSqLoop_sound hs hΔ_pos hp1Start_pos hp1Start_mod hmq hm1 hm2
      (okSq_of_prime hp2_p (by omega) (h3mod h3_p2) h7_p2 h19_p2 h23_p2 h29_p2 h61_p2)
      (okLin_of_prime hp1_p hp1_83 (h3mod h3_p1) h7_p1 h19_p1 h23_p1 h29_p1 h61_p1)
      (okLin_of_prime hp3_p (by omega) (h3mod h3_p3) h7_p3 h19_p3 h23_p3 h29_p3 h61_p3)
      (hstart_lin hp1_p hp1_83 hm1 h7_p1)
      (add_step_le_of_lt_mod hstep_pos hm1 hm2 (by omega))
      (add_step_le_of_lt_mod hstep_pos hm2 hm3 hp34_lt)
      (by rw [show S6 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) =
            S6 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) by ring,
          show M6 * p2 * p2 * p1 * p3 = M6 * p1 * (p2 * p2) * p3 by ring]; exact hdef9)
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p1 + 1) * (p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p3 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨p4 + 1, by ring⟩))
      (by rw [show M6 * p2 * p2 * p1 * p3 * p4 = M6 * p1 * (p2 * p2) * p3 * p4 by ring]; exact hn_lt)
      (by calc S6 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + Delta := hS_eq_Δ
            _ = 2 * (M6 * p2 * p2 * p1 * p3) * p4 + Delta := by rw [hn_eq]; ring)
      fq qStart (hstart_sq (by omega) hmq h19_p2) hqStart_mod hok_sq
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_lt hn_eq hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3
    simp only [sigmaPE, one_mul] at h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
    have hq_alg : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef9 h3_p3 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3
    have hmq := hmod_sq hp3_p (by omega) h3_p3
    have hm1 := hmod_lin hp1_p hp1_83 h3_p1
    have hm2 := hmod_lin hp2_p (by omega) h3_p2
    have hm3 := hmod_lin hp4_p (by omega) h3_p4
    exact checkOneSqLoop_sound hs hΔ_pos hp1Start_pos hp1Start_mod hmq hm1 hm2
      (okSq_of_prime hp3_p (by omega) (h3mod h3_p3) h7_p3 h19_p3 h23_p3 h29_p3 h61_p3)
      (okLin_of_prime hp1_p hp1_83 (h3mod h3_p1) h7_p1 h19_p1 h23_p1 h29_p1 h61_p1)
      (okLin_of_prime hp2_p (by omega) (h3mod h3_p2) h7_p2 h19_p2 h23_p2 h29_p2 h61_p2)
      (hstart_lin hp1_p hp1_83 hm1 h7_p1)
      (add_step_le_of_lt_mod hstep_pos hm1 hm2 hp12_lt)
      (add_step_le_of_lt_mod hstep_pos hm2 hm3 (by omega))
      (by rw [show S6 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) =
            S6 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) by ring,
          show M6 * p3 * p3 * p1 * p2 = M6 * p1 * p2 * (p3 * p3) by ring]; exact hdef9)
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p1 + 1) * (p2 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p2 + 1) * (p4 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨p4 + 1, by ring⟩))
      (by rw [show M6 * p3 * p3 * p1 * p2 * p4 = M6 * p1 * p2 * (p3 * p3) * p4 by ring]; exact hn_lt)
      (by calc S6 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + Delta := hS_eq_Δ
            _ = 2 * (M6 * p3 * p3 * p1 * p2) * p4 + Delta := by rw [hn_eq]; ring)
      fq qStart (hstart_sq (by omega) hmq h19_p3) hqStart_mod hok_sq
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_lt hn_eq hsig_eq hdef_no3 h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p4 h19_p1 h19_p2 h19_p4 h23_p1 h23_p2 h23_p4
    simp only [sigmaPE, one_mul] at h29_p1 h29_p2 h29_p4 h61_p1 h61_p2 h61_p4
    have hq_alg : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef_no3 h3_p4 h7_p4 h19_p4 h23_p4 h29_p4 h61_p4
    have hmq := hmod_sq hp4_p (by omega) h3_p4
    have hm1 := hmod_lin hp1_p hp1_83 h3_p1
    have hm2 := hmod_lin hp2_p (by omega) h3_p2
    have hm3 := hmod_lin hp3_p (by omega) h3_p3
    exact checkOneSqLoop_sound hs hΔ_pos hp1Start_pos hp1Start_mod hmq hm1 hm2
      (okSq_of_prime hp4_p (by omega) (h3mod h3_p4) h7_p4 h19_p4 h23_p4 h29_p4 h61_p4)
      (okLin_of_prime hp1_p hp1_83 (h3mod h3_p1) h7_p1 h19_p1 h23_p1 h29_p1 h61_p1)
      (okLin_of_prime hp2_p (by omega) (h3mod h3_p2) h7_p2 h19_p2 h23_p2 h29_p2 h61_p2)
      (hstart_lin hp1_p hp1_83 hm1 h7_p1)
      (add_step_le_of_lt_mod hstep_pos hm1 hm2 hp12_lt)
      (add_step_le_of_lt_mod hstep_pos hm2 hm3 hp23_lt)
      (by rw [show S6 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) =
            S6 * (p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) by ring,
          show M6 * p4 * p4 * p1 * p2 = M6 * p1 * p2 * (p4 * p4) by ring]; exact hdef_no3)
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p1 + 1) * (p2 + 1) * (p3 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨(p2 + 1) * (p3 + 1), by ring⟩))
      (hv3_of_dvd (by rw [hsig_eq]; exact ⟨p3 + 1, by ring⟩))
      (by rw [show M6 * p4 * p4 * p1 * p2 * p3 = M6 * p1 * p2 * p3 * (p4 * p4) by ring]; exact hn_lt)
      (by calc S6 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + Delta := hS_eq_Δ
            _ = 2 * (M6 * p4 * p4 * p1 * p2) * p3 + Delta := by rw [hn_eq]; ring)
      fq qStart (hstart_sq (by omega) hmq h19_p4) hqStart_mod hok_sq

private lemma dispatch_2sq
    {q1 q2 r1 r2 : ℕ}
    (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hr1_p : r1.Prime) (hr2_p : r2.Prime)
    (hq1_83 : 83 ≤ q1) (hr1_83 : 83 ≤ r1) (hq12_lt : q1 < q2) (hr12_lt : r1 < r2)
    (h3_q1 : ¬ 3 ∣ q1 * q1 + q1 + 1) (h3_q2 : ¬ 3 ∣ q2 * q2 + q2 + 1)
    (h3_r1 : ¬ 3 ∣ r1 + 1) (h3_r2 : ¬ 3 ∣ r2 + 1)
    (h7_q1 : (q1 * q1 + q1 + 1) % 7 ≠ 0) (h19_q1 : (q1 * q1 + q1 + 1) % 19 ≠ 0)
    (h23_q1 : (q1 * q1 + q1 + 1) % 23 ≠ 0) (h29_q1 : (q1 * q1 + q1 + 1) % 29 ≠ 0)
    (h61_q1 : (q1 * q1 + q1 + 1) % 61 ≠ 0)
    (h7_q2 : (q2 * q2 + q2 + 1) % 7 ≠ 0) (h19_q2 : (q2 * q2 + q2 + 1) % 19 ≠ 0)
    (h23_q2 : (q2 * q2 + q2 + 1) % 23 ≠ 0) (h29_q2 : (q2 * q2 + q2 + 1) % 29 ≠ 0)
    (h61_q2 : (q2 * q2 + q2 + 1) % 61 ≠ 0)
    (h7_r1 : (r1 + 1) % 7 ≠ 0) (h19_r1 : (r1 + 1) % 19 ≠ 0) (h23_r1 : (r1 + 1) % 23 ≠ 0)
    (h29_r1 : (r1 + 1) % 29 ≠ 0) (h61_r1 : (r1 + 1) % 61 ≠ 0)
    (hS9_lt : S6_0 * (q1 * q1 + q1 + 1) * (q2 * q2 + q2 + 1) * (r1 + 1) <
      2 * (M6_0 * q1 * q1 * q2 * q2 * r1))
    (hn_lt : M6_0 * q1 * q1 * q2 * q2 * r1 * r2 < LIMIT)
    (hEq : S6_0 * (q1 * q1 + q1 + 1) * (q2 * q2 + q2 + 1) * (r1 + 1) * (r2 + 1) =
      2 * (M6_0 * q1 * q1 * q2 * q2 * r1) * r2 + 18) : False := by
  have hq1_m6 : q1 % 6 = 5 := mod6_eq_five_of_prime_sq hq1_p (by omega) h3_q1
  have hq2_m6 : q2 % 6 = 5 := mod6_eq_five_of_prime_sq hq2_p (by omega) h3_q2
  have hr1_m6 : r1 % 6 = 1 := mod6_eq_one_of_prime hr1_p (by omega) h3_r1
  have hr2_m6 : r2 % 6 = 1 := mod6_eq_one_of_prime hr2_p (by omega) h3_r2
  have h3m : ∀ {x : ℕ}, ¬ 3 ∣ x → x % 3 ≠ 0 := fun h hm => h (Nat.dvd_of_mod_eq_zero hm)
  exact checkTwoSqLoop_sound hq1_m6 hq2_m6 hr1_m6
    (okSq_of_prime hq1_p hq1_83 (fun _ => h3m h3_q1) (fun _ => h7_q1) h19_q1 h23_q1 h29_q1 h61_q1)
    (okSq_of_prime hq2_p (by omega) (fun _ => h3m h3_q2) (fun _ => h7_q2) h19_q2 h23_q2 h29_q2 h61_q2)
    (okLin_of_prime hr1_p hr1_83 (fun _ => h3m h3_r1) (fun _ => h7_r1) h19_r1 h23_r1 h29_r1 h61_r1)
    (by omega) (ge_103_of_m6_nd7 hr1_p hr1_83 hr1_m6 h7_r1) (by omega)
    hS9_lt hn_lt hEq 20 89 (ge_89_of_sq_nd19 hq1_83 hq1_m6 h19_q1) (by decide) ok_2sq

private lemma dispatch_cube
    {q r1 r2 r3 : ℕ}
    (hq_p : q.Prime) (hr1_p : r1.Prime) (hr2_p : r2.Prime) (hr3_p : r3.Prime)
    (hq_83 : 83 ≤ q) (hr1_83 : 83 ≤ r1) (hr12_lt : r1 < r2) (hr23_lt : r2 < r3)
    (h3_q : ¬ 3 ∣ sigmaPE q 3) (h7_q : sigmaPE q 3 % 7 ≠ 0) (h19_q : sigmaPE q 3 % 19 ≠ 0)
    (h23_q : sigmaPE q 3 % 23 ≠ 0) (h29_q : sigmaPE q 3 % 29 ≠ 0) (h61_q : sigmaPE q 3 % 61 ≠ 0)
    (h3_r1 : ¬ 3 ∣ r1 + 1) (h3_r2 : ¬ 3 ∣ r2 + 1) (h3_r3 : ¬ 3 ∣ r3 + 1)
    (h7_r1 : (r1 + 1) % 7 ≠ 0) (h19_r1 : (r1 + 1) % 19 ≠ 0) (h23_r1 : (r1 + 1) % 23 ≠ 0)
    (h29_r1 : (r1 + 1) % 29 ≠ 0) (h61_r1 : (r1 + 1) % 61 ≠ 0)
    (h7_r2 : (r2 + 1) % 7 ≠ 0) (h19_r2 : (r2 + 1) % 19 ≠ 0) (h23_r2 : (r2 + 1) % 23 ≠ 0)
    (h29_r2 : (r2 + 1) % 29 ≠ 0) (h61_r2 : (r2 + 1) % 61 ≠ 0)
    (hS9_lt : S6_0 * sigmaPE q 3 * (r1 + 1) * (r2 + 1) < 2 * (M6_0 * q * q * q * r1 * r2))
    (hn_lt : M6_0 * q * q * q * r1 * r2 * r3 < LIMIT)
    (hEq : S6_0 * sigmaPE q 3 * (r1 + 1) * (r2 + 1) * (r3 + 1) =
      2 * (M6_0 * q * q * q * r1 * r2) * r3 + 18) : False := by
  have hfac : sigmaPE q 3 = (q + 1) * (q * q + 1) := by simp [sigmaPE]; ring
  rw [hfac] at h3_q h7_q h19_q h23_q h29_q h61_q
  have h3_q1 : ¬ 3 ∣ q + 1 := fun h => h3_q (dvd_mul_of_dvd_left h _)
  have h7_q1 : (q + 1) % 7 ≠ 0 := fun hm => h7_q (Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) _))
  have hq_m6 : q % 6 = 1 := mod6_eq_one_of_prime hq_p (by omega) h3_q1
  have hr1_m6 : r1 % 6 = 1 := mod6_eq_one_of_prime hr1_p (by omega) h3_r1
  have hr2_m6 : r2 % 6 = 1 := mod6_eq_one_of_prime hr2_p (by omega) h3_r2
  have hr3_m6 : r3 % 6 = 1 := mod6_eq_one_of_prime hr3_p (by omega) h3_r3
  have h3m : ∀ {x : ℕ}, ¬ 3 ∣ x → x % 3 ≠ 0 := fun h hm => h (Nat.dvd_of_mod_eq_zero hm)
  exact checkCubeLoop_sound hq_m6 hr1_m6 hr2_m6
    (okCube_of_prime hq_p hq_83 (h3m h3_q) h7_q h19_q h23_q h29_q h61_q)
    (okLin_of_prime hr1_p hr1_83 (fun _ => h3m h3_r1) (fun _ => h7_r1) h19_r1 h23_r1 h29_r1 h61_r1)
    (okLin_of_prime hr2_p (by omega) (fun _ => h3m h3_r2) (fun _ => h7_r2) h19_r2 h23_r2 h29_r2 h61_r2)
    (ge_103_of_m6_nd7 hr1_p hr1_83 hr1_m6 h7_r1) (by omega) (by omega)
    hS9_lt hn_lt hEq 20 103 (ge_103_of_m6_nd7 hq_p hq_83 hq_m6 h7_q1) (by decide) ok_cube

private lemma exists_ge2_of_ne_1111 {e19 e23 e29 e61 : ℕ}
    (h19 : 1 ≤ e19) (h23 : 1 ≤ e23) (h29 : 1 ≤ e29) (h61 : 1 ≤ e61)
    (hne : ¬ (e19 = 1 ∧ e23 = 1 ∧ e29 = 1 ∧ e61 = 1)) :
    2 ≤ e19 ∨ 2 ≤ e23 ∨ 2 ≤ e29 ∨ 2 ≤ e61 := by omega

private lemma exp_cases_1111_of_lt {M6 p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hM6_ge0 : M6_0 ≤ M6)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt' : M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 2 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 2) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 2) ∨
    (a1 = 3 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 3 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 3 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 3) := by
  have hno_pow4 : ∀ {x ax y1 ay1 y2 ay2 y3 ay3 : ℕ},
      83 ≤ x → 83 ≤ y1 → 89 ≤ y2 → 97 ≤ y3 → 4 ≤ ax →
      1 ≤ ay1 → 1 ≤ ay2 → 1 ≤ ay3 →
      M6 * x ^ ax * y1 ^ ay1 * y2 ^ ay2 * y3 ^ ay3 < LIMIT → False :=
    fun hx hy1 hy2 hy3 hax hay1 hay2 hay3 hlt =>
      size_kill_4 hM6_ge0 hx hy1 hy2 hy3 (by decide) (by decide) (by decide) (by decide)
        hax hay1 hay2 hay3 (by norm_num [LIMIT, M6_0]) hlt
  have hno_3sq : ∀ {x1 ax1 x2 ax2 x3 ax3 y ay : ℕ},
      83 ≤ x1 → 89 ≤ x2 → 97 ≤ x3 → 83 ≤ y →
      2 ≤ ax1 → 2 ≤ ax2 → 2 ≤ ax3 → 1 ≤ ay →
      M6 * x1 ^ ax1 * x2 ^ ax2 * x3 ^ ax3 * y ^ ay < LIMIT → False :=
    fun hx1 hx2 hx3 hy hax1 hax2 hax3 hay hlt =>
      size_kill_4 hM6_ge0 hx1 hx2 hx3 hy (by decide) (by decide) (by decide) (by decide)
        hax1 hax2 hax3 hay (by norm_num [LIMIT, M6_0]) hlt
  have hno_csq : ∀ {x1 ax1 x2 ax2 y1 ay1 y2 ay2 : ℕ},
      83 ≤ x1 → 83 ≤ x2 → 83 ≤ y1 → 89 ≤ y2 →
      3 ≤ ax1 → 2 ≤ ax2 → 1 ≤ ay1 → 1 ≤ ay2 →
      M6 * x1 ^ ax1 * x2 ^ ax2 * y1 ^ ay1 * y2 ^ ay2 < LIMIT → False :=
    fun hx1 hx2 hy1 hy2 hax1 hax2 hay1 hay2 hlt =>
      size_kill_4 hM6_ge0 hx1 hx2 hy1 hy2 (by decide) (by decide) (by decide) (by decide)
        hax1 hax2 hay1 hay2 (by norm_num [LIMIT, M6_0]) hlt
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt; push Not at hgt
    exact hno_pow4 (x := p1) (ax := a1) (y1 := p2) (y2 := p3) (y3 := p4) hp1_83 (by omega) (by omega) (by omega) hgt ha2 ha3 ha4 hn_lt'
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt; push Not at hgt
    exact hno_pow4 (x := p2) (ax := a2) (y1 := p1) (y2 := p3) (y3 := p4) (by omega) hp1_83 (by omega) (by omega) hgt ha1 ha3 ha4
      (by rw [show M6 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt; push Not at hgt
    exact hno_pow4 (x := p3) (ax := a3) (y1 := p1) (y2 := p2) (y3 := p4) (by omega) hp1_83 hp2_89 (by omega) hgt ha1 ha2 ha4
      (by rw [show M6 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have ha4_le3 : a4 ≤ 3 := by
    by_contra hgt; push Not at hgt
    exact hno_pow4 (x := p4) (ax := a4) (y1 := p1) (y2 := p2) (y3 := p3) (by omega) hp1_83 hp2_89 hp3_97 hgt ha1 ha2 ha3
      (by rw [show M6 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hn3sq : ¬ (2 ≤ a1 ∧ 2 ≤ a2 ∧ 2 ≤ a3) ∧ ¬ (2 ≤ a1 ∧ 2 ≤ a2 ∧ 2 ≤ a4) ∧
      ¬ (2 ≤ a1 ∧ 2 ≤ a3 ∧ 2 ≤ a4) ∧ ¬ (2 ≤ a2 ∧ 2 ≤ a3 ∧ 2 ≤ a4) := by
    refine ⟨fun ⟨h1, h2, h3⟩ => hno_3sq (x1 := p1) (x2 := p2) (x3 := p3) (y := p4) hp1_83 hp2_89 hp3_97 (by omega) h1 h2 h3 ha4 hn_lt',
      fun ⟨h1, h2, h4⟩ => hno_3sq (x1 := p1) (x2 := p2) (x3 := p4) (y := p3) hp1_83 hp2_89 (by omega) (by omega) h1 h2 h4 ha3
        (by rw [show M6 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt'),
      fun ⟨h1, h3, h4⟩ => hno_3sq (x1 := p1) (x2 := p3) (x3 := p4) (y := p2) hp1_83 (by omega) (by omega) (by omega) h1 h3 h4 ha2
        (by rw [show M6 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 * p2 ^ a2 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt'),
      fun ⟨h2, h3, h4⟩ => hno_3sq (x1 := p2) (x2 := p3) (x3 := p4) (y := p1) (by omega) (by omega) (by omega) hp1_83 h2 h3 h4 ha1
        (by rw [show M6 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p1 ^ a1 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')⟩
  have hncsq : (a1 = 3 → a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∧ (a2 = 3 → a1 = 1 ∧ a3 = 1 ∧ a4 = 1) ∧
      (a3 = 3 → a1 = 1 ∧ a2 = 1 ∧ a4 = 1) ∧ (a4 = 3 → a1 = 1 ∧ a2 = 1 ∧ a3 = 1) := by
    refine ⟨fun h1 => ⟨?_, ?_, ?_⟩, fun h2 => ⟨?_, ?_, ?_⟩, fun h3 => ⟨?_, ?_, ?_⟩, fun h4 => ⟨?_, ?_, ?_⟩⟩
    · by_contra h; exact hno_csq (x1 := p1) (ax1 := a1) (x2 := p2) (ax2 := a2) (y1 := p3) (y2 := p4) hp1_83 (by omega) (by omega) (by omega) (by omega) (by omega) ha3 ha4 hn_lt'
    · by_contra h; exact hno_csq (x1 := p1) (ax1 := a1) (x2 := p3) (ax2 := a3) (y1 := p2) (y2 := p4) hp1_83 (by omega) (by omega) (by omega) (by omega) (by omega) ha2 ha4
        (by rw [show M6 * p1 ^ a1 * p3 ^ a3 * p2 ^ a2 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p1) (ax1 := a1) (x2 := p4) (ax2 := a4) (y1 := p2) (y2 := p3) hp1_83 (by omega) (by omega) (by omega) (by omega) (by omega) ha2 ha3
        (by rw [show M6 * p1 ^ a1 * p4 ^ a4 * p2 ^ a2 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p2) (ax1 := a2) (x2 := p1) (ax2 := a1) (y1 := p3) (y2 := p4) (by omega) hp1_83 (by omega) (by omega) (by omega) (by omega) ha3 ha4
        (by rw [show M6 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p2) (ax1 := a2) (x2 := p3) (ax2 := a3) (y1 := p1) (y2 := p4) (by omega) (by omega) hp1_83 (by omega) (by omega) (by omega) ha1 ha4
        (by rw [show M6 * p2 ^ a2 * p3 ^ a3 * p1 ^ a1 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p2) (ax1 := a2) (x2 := p4) (ax2 := a4) (y1 := p1) (y2 := p3) (by omega) (by omega) hp1_83 (by omega) (by omega) (by omega) ha1 ha3
        (by rw [show M6 * p2 ^ a2 * p4 ^ a4 * p1 ^ a1 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p3) (ax1 := a3) (x2 := p1) (ax2 := a1) (y1 := p2) (y2 := p4) (by omega) hp1_83 (by omega) (by omega) (by omega) (by omega) ha2 ha4
        (by rw [show M6 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p3) (ax1 := a3) (x2 := p2) (ax2 := a2) (y1 := p1) (y2 := p4) (by omega) (by omega) hp1_83 (by omega) (by omega) (by omega) ha1 ha4
        (by rw [show M6 * p3 ^ a3 * p2 ^ a2 * p1 ^ a1 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p3) (ax1 := a3) (x2 := p4) (ax2 := a4) (y1 := p1) (y2 := p2) (by omega) (by omega) hp1_83 hp2_89 (by omega) (by omega) ha1 ha2
        (by rw [show M6 * p3 ^ a3 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p4) (ax1 := a4) (x2 := p1) (ax2 := a1) (y1 := p2) (y2 := p3) (by omega) hp1_83 (by omega) (by omega) (by omega) (by omega) ha2 ha3
        (by rw [show M6 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p4) (ax1 := a4) (x2 := p2) (ax2 := a2) (y1 := p1) (y2 := p3) (by omega) (by omega) hp1_83 (by omega) (by omega) (by omega) ha1 ha3
        (by rw [show M6 * p4 ^ a4 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
    · by_contra h; exact hno_csq (x1 := p4) (ax1 := a4) (x2 := p3) (ax2 := a3) (y1 := p1) (y2 := p2) (by omega) (by omega) hp1_83 hp2_89 (by omega) (by omega) ha1 ha2
        (by rw [show M6 * p4 ^ a4 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  exact exp_cases_1111 ha1 ha2 ha3 ha4 ha1_le3 ha2_le3 ha3_le3 ha4_le3 hn3sq hncsq

private lemma exp_cases_other_of_lt {M6 p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hM6_ge19 : 19 * M6_0 ≤ M6)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt' : M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by
  have hno_cube_other : ∀ {x ax y1 ay1 y2 ay2 y3 ay3 : ℕ},
      83 ≤ x → 83 ≤ y1 → 89 ≤ y2 → 97 ≤ y3 → 3 ≤ ax →
      1 ≤ ay1 → 1 ≤ ay2 → 1 ≤ ay3 →
      M6 * x ^ ax * y1 ^ ay1 * y2 ^ ay2 * y3 ^ ay3 < LIMIT → False :=
    fun hx hy1 hy2 hy3 hax hay1 hay2 hay3 hlt =>
      size_kill_4 hM6_ge19 hx hy1 hy2 hy3 (by decide) (by decide) (by decide) (by decide)
        hax hay1 hay2 hay3 (by norm_num [LIMIT, M6_0]) hlt
  have hno_2sq_other : ∀ {x1 ax1 x2 ax2 y1 ay1 y2 ay2 : ℕ},
      83 ≤ x1 → 89 ≤ x2 → 83 ≤ y1 → 89 ≤ y2 →
      2 ≤ ax1 → 2 ≤ ax2 → 1 ≤ ay1 → 1 ≤ ay2 →
      M6 * x1 ^ ax1 * x2 ^ ax2 * y1 ^ ay1 * y2 ^ ay2 < LIMIT → False :=
    fun hx1 hx2 hy1 hy2 hax1 hax2 hay1 hay2 hlt =>
      size_kill_4 hM6_ge19 hx1 hx2 hy1 hy2 (by decide) (by decide) (by decide) (by decide)
        hax1 hax2 hay1 hay2 (by norm_num [LIMIT, M6_0]) hlt
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt; push Not at hgt
    exact hno_cube_other (x := p1) (ax := a1) (y1 := p2) (y2 := p3) (y3 := p4) hp1_83 (by omega) (by omega) (by omega) hgt ha2 ha3 ha4 hn_lt'
  have ha2_le2 : a2 ≤ 2 := by
    by_contra hgt; push Not at hgt
    exact hno_cube_other (x := p2) (ax := a2) (y1 := p1) (y2 := p3) (y3 := p4) (by omega) hp1_83 (by omega) (by omega) hgt ha1 ha3 ha4
      (by rw [show M6 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have ha3_le2 : a3 ≤ 2 := by
    by_contra hgt; push Not at hgt
    exact hno_cube_other (x := p3) (ax := a3) (y1 := p1) (y2 := p2) (y3 := p4) (by omega) hp1_83 hp2_89 (by omega) hgt ha1 ha2 ha4
      (by rw [show M6 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have ha4_le2 : a4 ≤ 2 := by
    by_contra hgt; push Not at hgt
    exact hno_cube_other (x := p4) (ax := a4) (y1 := p1) (y2 := p2) (y3 := p3) (by omega) hp1_83 hp2_89 hp3_97 hgt ha1 ha2 ha3
      (by rw [show M6 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hnot12 : ¬ (2 ≤ a1 ∧ 2 ≤ a2) := fun ⟨h1, h2⟩ =>
    hno_2sq_other (x1 := p1) (x2 := p2) (y1 := p3) (y2 := p4) hp1_83 hp2_89 (by omega) (by omega) h1 h2 ha3 ha4 hn_lt'
  have hnot13 : ¬ (2 ≤ a1 ∧ 2 ≤ a3) := fun ⟨h1, h3⟩ =>
    hno_2sq_other (x1 := p1) (x2 := p3) (y1 := p2) (y2 := p4) hp1_83 (by omega) (by omega) (by omega) h1 h3 ha2 ha4
      (by rw [show M6 * p1 ^ a1 * p3 ^ a3 * p2 ^ a2 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hnot14 : ¬ (2 ≤ a1 ∧ 2 ≤ a4) := fun ⟨h1, h4⟩ =>
    hno_2sq_other (x1 := p1) (x2 := p4) (y1 := p2) (y2 := p3) hp1_83 (by omega) (by omega) (by omega) h1 h4 ha2 ha3
      (by rw [show M6 * p1 ^ a1 * p4 ^ a4 * p2 ^ a2 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hnot23 : ¬ (2 ≤ a2 ∧ 2 ≤ a3) := fun ⟨h2, h3⟩ =>
    hno_2sq_other (x1 := p2) (x2 := p3) (y1 := p1) (y2 := p4) (by omega) (by omega) hp1_83 (by omega) h2 h3 ha1 ha4
      (by rw [show M6 * p2 ^ a2 * p3 ^ a3 * p1 ^ a1 * p4 ^ a4 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hnot24 : ¬ (2 ≤ a2 ∧ 2 ≤ a4) := fun ⟨h2, h4⟩ =>
    hno_2sq_other (x1 := p2) (x2 := p4) (y1 := p1) (y2 := p3) (by omega) (by omega) hp1_83 (by omega) h2 h4 ha1 ha3
      (by rw [show M6 * p2 ^ a2 * p4 ^ a4 * p1 ^ a1 * p3 ^ a3 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  have hnot34 : ¬ (2 ≤ a3 ∧ 2 ≤ a4) := fun ⟨h3, h4⟩ =>
    hno_2sq_other (x1 := p3) (x2 := p4) (y1 := p1) (y2 := p2) (by omega) (by omega) hp1_83 hp2_89 h3 h4 ha1 ha2
      (by rw [show M6 * p3 ^ a3 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring]; exact hn_lt')
  exact exp_cases_other ha1 ha2 ha3 ha4 ha1_le2 ha2_le2 ha3_le2 ha4_le2
    hnot12 hnot13 hnot14 hnot23 hnot24 hnot34

private lemma delta_contradiction
    {e19 e23 e29 e61 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29) (he61 : 1 ≤ e61)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (hp12_lt : p1 < p2) (hp23_lt : p2 < p3) (hp34_lt : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hdef9 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (hdef_no2 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4))
    (hΔ : S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 ∨ S - 2 * n = 18)
    (hAb : 2 * n < S) : False := by
  set M6 := 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61
  set S6 := 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61
  have hn_lt' : M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by rwa [← hn_eq]
  have hp1_pow : 83 ≤ p1 ^ a1 := le_trans hp1_83 (Nat.le_self_pow (by omega) p1)
  have hp2_pow : 89 ≤ p2 ^ a2 := le_trans hp2_89 (Nat.le_self_pow (by omega) p2)
  have hp3_pow : 97 ≤ p3 ^ a3 := le_trans hp3_97 (Nat.le_self_pow (by omega) p3)
  have hp4_pow : 101 ≤ p4 ^ a4 := le_trans hp4_101 (Nat.le_self_pow (by omega) p4)
  have hM6_lim : ¬ LIMIT ≤ M6 * 83 * 89 * 97 * 101 := fun hlim => by
    have hprod : M6 * 83 * 89 * 97 * 101 ≤ M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hp1_pow)
        hp2_pow) hp3_pow) hp4_pow
    exact not_le_of_gt hn_lt' (le_trans hlim hprod)
  have hM6_ge0 : M6_0 ≤ M6 := by
    have h19p : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
    have h23p : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
    have h29p : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
    have h61p : 61 ≤ 61 ^ e61 := Nat.le_self_pow (by omega) 61
    calc M6_0 = 27 * 7 * 19 * 23 * 29 * 61 := by norm_num [M6_0]
      _ ≤ M6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (27 * 7) h19p) h23p) h29p) h61p
  have he19_le4 : e19 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hM6' : 27 * 7 * 19 ^ 5 * 23 * 29 * 61 ≤ M6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
        (Nat.pow_le_pow_right (by decide) hgt)) (Nat.le_self_pow (by omega) 23))
        (Nat.le_self_pow (by omega) 29)) (Nat.le_self_pow (by omega) 61)
    have hbig : LIMIT ≤ 27 * 7 * 19 ^ 5 * 23 * 29 * 61 * 83 * 89 * 97 * 101 := by norm_num [LIMIT]
    exact hM6_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6')))))
  have he23_le4 : e23 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hM6' : 27 * 7 * 19 * 23 ^ 5 * 29 * 61 ≤ M6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
        (Nat.le_self_pow (by omega) 19)) (Nat.pow_le_pow_right (by decide) hgt))
        (Nat.le_self_pow (by omega) 29)) (Nat.le_self_pow (by omega) 61)
    have hbig : LIMIT ≤ 27 * 7 * 19 * 23 ^ 5 * 29 * 61 * 83 * 89 * 97 * 101 := by norm_num [LIMIT]
    exact hM6_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6')))))
  have he29_le4 : e29 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hM6' : 27 * 7 * 19 * 23 * 29 ^ 5 * 61 ≤ M6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
        (Nat.le_self_pow (by omega) 19)) (Nat.le_self_pow (by omega) 23))
        (Nat.pow_le_pow_right (by decide) hgt)) (Nat.le_self_pow (by omega) 61)
    have hbig : LIMIT ≤ 27 * 7 * 19 * 23 * 29 ^ 5 * 61 * 83 * 89 * 97 * 101 := by norm_num [LIMIT]
    exact hM6_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6')))))
  have he61_le3 : e61 ≤ 3 := by
    by_contra hgt; push Not at hgt
    have hM6' : 27 * 7 * 19 * 23 * 29 * 61 ^ 4 ≤ M6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
        (Nat.le_self_pow (by omega) 19)) (Nat.le_self_pow (by omega) 23))
        (Nat.le_self_pow (by omega) 29)) (Nat.pow_le_pow_right (by decide) hgt)
    have hbig : LIMIT ≤ 27 * 7 * 19 * 23 * 29 * 61 ^ 4 * 83 * 89 * 97 * 101 := by norm_num [LIMIT]
    exact hM6_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM6')))))
  have hS6_lt : S6 < 2 * M6 := by
    have h1 := deficient_mul_left_pow (M := M6 * p1 ^ a1 * p2 ^ a2)
      (S := S6 * sigmaPE p1 a1 * sigmaPE p2 a2) hdef9
    have h2 := deficient_mul_left_pow (M := M6 * p1 ^ a1) (S := S6 * sigmaPE p1 a1) h1
    exact deficient_mul_left_pow h2
  have hnot_dvd_S_of : ∀ {q Δ0 : ℕ}, q ∣ n → S = 2 * n + Δ0 → ¬ q ∣ Δ0 → ¬ q ∣ S := by
    intro q Δ0 hqn hEq hqΔ hqS
    rw [hEq] at hqS
    exact hqΔ ((Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp hqS)
  have h27_dvd_n : 27 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ⟨7, by norm_num⟩ _) _) _) _) _) _) _) _
  have h9_dvd_n : 9 ∣ n := dvd_trans ⟨3, by norm_num⟩ h27_dvd_n
  have h3_dvd_n : 3 ∣ n := dvd_trans ⟨3, by norm_num⟩ h9_dvd_n
  have h7_dvd_n : 7 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ⟨27, by norm_num⟩ _) _) _) _) _) _) _) _
  have h19_dvd_n : 19 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 19 (by omega)) _) _) _) _) _) _) _) _
  have h23_dvd_n : 23 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _) _) _) _) _) _) _
  have h29_dvd_n : 29 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 29 (by omega)) _) _) _) _) _) _
  have h61_dvd_n : 61 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 61 (by omega)) _) _) _) _) _
  have hnot_dvd_S_all : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ 6 → ¬ q ∣ 14 → ¬ q ∣ 18 → ¬ q ∣ S := by
    intro q hqn h2 h6 h14 h18
    rcases hΔ with h | h | h | h
    · exact hnot_dvd_S_of hqn (eq_add_of_sub_eq_of_lt hAb h) h2
    · exact hnot_dvd_S_of hqn (eq_add_of_sub_eq_of_lt hAb h) h6
    · exact hnot_dvd_S_of hqn (eq_add_of_sub_eq_of_lt hAb h) h14
    · exact hnot_dvd_S_of hqn (eq_add_of_sub_eq_of_lt hAb h) h18
  have h27_ndS : ¬ 27 ∣ S := hnot_dvd_S_all h27_dvd_n (by decide) (by decide) (by decide) (by decide)
  have h19_ndS : ¬ 19 ∣ S := hnot_dvd_S_all h19_dvd_n (by decide) (by decide) (by decide) (by decide)
  have h23_ndS : ¬ 23 ∣ S := hnot_dvd_S_all h23_dvd_n (by decide) (by decide) (by decide) (by decide)
  have h29_ndS : ¬ 29 ∣ S := hnot_dvd_S_all h29_dvd_n (by decide) (by decide) (by decide) (by decide)
  have h61_ndS : ¬ 61 ∣ S := hnot_dvd_S_all h61_dvd_n (by decide) (by decide) (by decide) (by decide)
  have hndvd_fac : ∀ {q a b : ℕ}, ¬ q ∣ a * b → ¬ q ∣ a ∧ ¬ q ∣ b := fun h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha _), fun hb => h (dvd_mul_of_dvd_right hb _)⟩
  have hS6_dvd_S : S6 ∣ S := by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl S6) _) _) _) _
  have h19_S6 : S6 % 19 ≠ 0 := fun h => h19_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS6_dvd_S)
  have h23_S6 : S6 % 23 ≠ 0 := fun h => h23_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS6_dvd_S)
  have h29_S6 : S6 % 29 ≠ 0 := fun h => h29_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS6_dvd_S)
  have h61_S6 : S6 % 61 ≠ 0 := fun h => h61_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS6_dvd_S)
  have htail_mod : ∀ {q : ℕ}, ¬ q ∣ S →
      sigmaPE p1 a1 % q ≠ 0 ∧ sigmaPE p2 a2 % q ≠ 0 ∧ sigmaPE p3 a3 % q ≠ 0 ∧ sigmaPE p4 a4 % q ≠ 0 := by
    intro q hqS
    rw [hsig_eq] at hqS
    have h4 := (hndvd_fac hqS).2
    have hr3 := (hndvd_fac hqS).1
    have h3 := (hndvd_fac hr3).2
    have h2 := (hndvd_fac (hndvd_fac hr3).1).2
    have h1 := (hndvd_fac (hndvd_fac (hndvd_fac hr3).1).1).2
    exact ⟨fun hm => h1 (Nat.dvd_of_mod_eq_zero hm), fun hm => h2 (Nat.dvd_of_mod_eq_zero hm),
      fun hm => h3 (Nat.dvd_of_mod_eq_zero hm), fun hm => h4 (Nat.dvd_of_mod_eq_zero hm)⟩
  obtain ⟨h19_p1, h19_p2, h19_p3, h19_p4⟩ := htail_mod h19_ndS
  obtain ⟨h23_p1, h23_p2, h23_p3, h23_p4⟩ := htail_mod h23_ndS
  obtain ⟨h29_p1, h29_p2, h29_p3, h29_p4⟩ := htail_mod h29_ndS
  obtain ⟨h61_p1, h61_p2, h61_p3, h61_p4⟩ := htail_mod h61_ndS
  have hp2_83 : 83 ≤ p2 := le_trans (by decide) hp2_89
  have hp3_83 : 83 ≤ p3 := le_trans (by decide) hp3_97
  have hp4_83 : 83 ≤ p4 := le_trans (by decide) hp4_101
  have hp13_lt : p1 < p3 := lt_trans hp12_lt hp23_lt
  have hp14_lt : p1 < p4 := lt_trans hp13_lt hp34_lt
  have hp24_lt : p2 < p4 := lt_trans hp23_lt hp34_lt
  by_cases h1111 : e19 = 1 ∧ e23 = 1 ∧ e29 = 1 ∧ e61 = 1
  · rcases h1111 with ⟨rfl, rfl, rfl, rfl⟩
    have hM6_eq0 : M6 = M6_0 := by dsimp only [M6]; norm_num [M6_0]
    have hS6_eq0 : S6 = S6_0 := by dsimp only [S6]; norm_num [sigmaPE, S6_0]
    have h9_S6 : 9 ∣ S6 := by rw [hS6_eq0]; exact ⟨31744000, by norm_num [S6_0]⟩
    have h9_S : 9 ∣ S := dvd_trans h9_S6 hS6_dvd_S
    have hS_eq_18 : S = 2 * n + 18 := by
      rcases hΔ with h2 | h6 | h14 | h18
      · exact absurd h9_S (hnot_dvd_S_of h9_dvd_n (eq_add_of_sub_eq_of_lt hAb h2) (by decide))
      · exact absurd h9_S (hnot_dvd_S_of h9_dvd_n (eq_add_of_sub_eq_of_lt hAb h6) (by decide))
      · exact absurd h9_S (hnot_dvd_S_of h9_dvd_n (eq_add_of_sub_eq_of_lt hAb h14) (by decide))
      · exact eq_add_of_sub_eq_of_lt hAb h18
    have h7_ndS : ¬ 7 ∣ S := hnot_dvd_S_of h7_dvd_n hS_eq_18 (by decide)
    obtain ⟨h7_p1, h7_p2, h7_p3, h7_p4⟩ := htail_mod h7_ndS
    have h3_nd_tail : ∀ {x : ℕ}, S6 * x ∣ S → ¬ 3 ∣ x := fun {x} hS6x h3x => by
      rcases h9_S6 with ⟨k, hk⟩; rcases h3x with ⟨m, hm⟩
      exact h27_ndS (dvd_trans ⟨k * m, by rw [hk, hm]; ring⟩ hS6x)
    have h3_p1 : ¬ 3 ∣ sigmaPE p1 a1 := h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩)
    have h3_p2 : ¬ 3 ∣ sigmaPE p2 a2 := h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩)
    have h3_p3 : ¬ 3 ∣ sigmaPE p3 a3 := h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩)
    have h3_p4 : ¬ 3 ∣ sigmaPE p4 a4 := h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
    have hcases := exp_cases_1111_of_lt hM6_ge0 hp1_83 hp2_89 hp3_97 hp4_101 ha1 ha2 ha3 ha4 hn_lt'
    obtain ⟨hok_a1, hok_sq⟩ := extract_prefix_loops ok_d18_v2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hM6_lim hS6_lt h19_S6 h23_S6 h29_S6 h61_S6
      (fun _ => fun hm => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S))
      (fun h => by cases h) (fun h => by cases h)
      (fun _ => ⟨Nat.mod_eq_zero_of_dvd h9_S6, fun hm => h27_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S)⟩)
    rcases hcases with h5 | h5 | h5 | h5 | h5 | h2_12 | h2_13 | h2_14 | h2_23 | h2_24 | h2_34 |
        hc1 | hc2 | hc3 | hc4
    · exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq_18
        hdef9 hdef_no3 (fun h => by cases h) (fun _ => h3_p1) (fun _ => h3_p2) (fun _ => h3_p3)
        (fun _ => h3_p4) (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 (Or.inl h5)
    · exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq_18
        hdef9 hdef_no3 (fun h => by cases h) (fun _ => h3_p1) (fun _ => h3_p2) (fun _ => h3_p3)
        (fun _ => h3_p4) (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 (Or.inr (Or.inl h5))
    · exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq_18
        hdef9 hdef_no3 (fun h => by cases h) (fun _ => h3_p1) (fun _ => h3_p2) (fun _ => h3_p3)
        (fun _ => h3_p4) (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 (Or.inr (Or.inr (Or.inl h5)))
    · exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq_18
        hdef9 hdef_no3 (fun h => by cases h) (fun _ => h3_p1) (fun _ => h3_p2) (fun _ => h3_p3)
        (fun _ => h3_p4) (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq_18
        hdef9 hdef_no3 (fun h => by cases h) (fun _ => h3_p1) (fun _ => h3_p2) (fun _ => h3_p3)
        (fun _ => h3_p4) (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 (Or.inr (Or.inr (Or.inr (Or.inr h5))))
    · rcases h2_12 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3 h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
      have hq1 : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
      have hq2 : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
      simp only [hq1, hq2] at hsig_eq hdef9 h3_p1 h3_p2 h7_p1 h7_p2 h19_p1 h19_p2 h23_p1 h23_p2 h29_p1 h29_p2 h61_p1 h61_p2
      exact dispatch_2sq hp1_p hp2_p hp3_p hp4_p hp1_83 hp3_83 hp12_lt hp34_lt h3_p1 h3_p2 h3_p3 h3_p4
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3
        (by rw [show M6_0 * p1 * p1 * p2 * p2 * p3 = M6_0 * (p1 * p1) * (p2 * p2) * p3 by ring]; exact hdef9)
        (by rw [show M6_0 * p1 * p1 * p2 * p2 * p3 * p4 = M6_0 * (p1 * p1) * (p2 * p2) * p3 * p4 by ring]; exact hn_lt')
        (by rw [← hsig_eq, hS_eq_18, hn_eq]; ring)
    · rcases h2_13 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3 h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
      have hq1 : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
      have hq3 : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
      simp only [hq1, hq3] at hsig_eq hdef9 h3_p1 h3_p3 h7_p1 h7_p3 h19_p1 h19_p3 h23_p1 h23_p3 h29_p1 h29_p3 h61_p1 h61_p3
      exact dispatch_2sq hp1_p hp3_p hp2_p hp4_p hp1_83 hp2_83 hp13_lt hp24_lt h3_p1 h3_p3 h3_p2 h3_p4
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2
        (by rw [show S6_0 * (p1 * p1 + p1 + 1) * (p3 * p3 + p3 + 1) * (p2 + 1) =
              S6_0 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) by ring,
            show M6_0 * p1 * p1 * p3 * p3 * p2 = M6_0 * (p1 * p1) * p2 * (p3 * p3) by ring]; exact hdef9)
        (by rw [show M6_0 * p1 * p1 * p3 * p3 * p2 * p4 = M6_0 * (p1 * p1) * p2 * (p3 * p3) * p4 by ring]; exact hn_lt')
        (by calc S6_0 * (p1 * p1 + p1 + 1) * (p3 * p3 + p3 + 1) * (p2 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p1 * p1 * p3 * p3 * p2) * p4 + 18 := by rw [hn_eq]; ring)
    · rcases h2_14 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef_no3; rw [hS6_eq0] at hsig_eq hdef_no3
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef_no3 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p4 h19_p1 h19_p2 h19_p4 h23_p1 h23_p2 h23_p4 h29_p1 h29_p2 h29_p4 h61_p1 h61_p2 h61_p4
      have hq1 : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
      have hq4 : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
      simp only [hq1, hq4] at hsig_eq hdef_no3 h3_p1 h3_p4 h7_p1 h7_p4 h19_p1 h19_p4 h23_p1 h23_p4 h29_p1 h29_p4 h61_p1 h61_p4
      exact dispatch_2sq hp1_p hp4_p hp2_p hp3_p hp1_83 hp2_83 hp14_lt hp23_lt h3_p1 h3_p4 h3_p2 h3_p3
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p4 h19_p4 h23_p4 h29_p4 h61_p4 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2
        (by rw [show S6_0 * (p1 * p1 + p1 + 1) * (p4 * p4 + p4 + 1) * (p2 + 1) =
              S6_0 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) by ring,
            show M6_0 * p1 * p1 * p4 * p4 * p2 = M6_0 * (p1 * p1) * p2 * (p4 * p4) by ring]; exact hdef_no3)
        (by rw [show M6_0 * p1 * p1 * p4 * p4 * p2 * p3 = M6_0 * (p1 * p1) * p2 * p3 * (p4 * p4) by ring]; exact hn_lt')
        (by calc S6_0 * (p1 * p1 + p1 + 1) * (p4 * p4 + p4 + 1) * (p2 + 1) * (p3 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p1 * p1 * p4 * p4 * p2) * p3 + 18 := by rw [hn_eq]; ring)
    · rcases h2_23 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef9 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h19_p1 h19_p2 h19_p3 h23_p1 h23_p2 h23_p3 h29_p1 h29_p2 h29_p3 h61_p1 h61_p2 h61_p3
      have hq2 : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
      have hq3 : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
      simp only [hq2, hq3] at hsig_eq hdef9 h3_p2 h3_p3 h7_p2 h7_p3 h19_p2 h19_p3 h23_p2 h23_p3 h29_p2 h29_p3 h61_p2 h61_p3
      exact dispatch_2sq hp2_p hp3_p hp1_p hp4_p hp2_83 hp1_83 hp23_lt hp14_lt h3_p2 h3_p3 h3_p1 h3_p4
        h7_p2 h19_p2 h23_p2 h29_p2 h61_p2 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3 h7_p1 h19_p1 h23_p1 h29_p1 h61_p1
        (by rw [show S6_0 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p1 + 1) =
              S6_0 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) by ring,
            show M6_0 * p2 * p2 * p3 * p3 * p1 = M6_0 * p1 * (p2 * p2) * (p3 * p3) by ring]; exact hdef9)
        (by rw [show M6_0 * p2 * p2 * p3 * p3 * p1 * p4 = M6_0 * p1 * (p2 * p2) * (p3 * p3) * p4 by ring]; exact hn_lt')
        (by calc S6_0 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p1 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p2 * p2 * p3 * p3 * p1) * p4 + 18 := by rw [hn_eq]; ring)
    · rcases h2_24 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef_no3; rw [hS6_eq0] at hsig_eq hdef_no3
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef_no3 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p4 h19_p1 h19_p2 h19_p4 h23_p1 h23_p2 h23_p4 h29_p1 h29_p2 h29_p4 h61_p1 h61_p2 h61_p4
      have hq2 : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
      have hq4 : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
      simp only [hq2, hq4] at hsig_eq hdef_no3 h3_p2 h3_p4 h7_p2 h7_p4 h19_p2 h19_p4 h23_p2 h23_p4 h29_p2 h29_p4 h61_p2 h61_p4
      exact dispatch_2sq hp2_p hp4_p hp1_p hp3_p hp2_83 hp1_83 hp24_lt hp13_lt h3_p2 h3_p4 h3_p1 h3_p3
        h7_p2 h19_p2 h23_p2 h29_p2 h61_p2 h7_p4 h19_p4 h23_p4 h29_p4 h61_p4 h7_p1 h19_p1 h23_p1 h29_p1 h61_p1
        (by rw [show S6_0 * (p2 * p2 + p2 + 1) * (p4 * p4 + p4 + 1) * (p1 + 1) =
              S6_0 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p4 * p4 + p4 + 1) by ring,
            show M6_0 * p2 * p2 * p4 * p4 * p1 = M6_0 * p1 * (p2 * p2) * (p4 * p4) by ring]; exact hdef_no3)
        (by rw [show M6_0 * p2 * p2 * p4 * p4 * p1 * p3 = M6_0 * p1 * (p2 * p2) * p3 * (p4 * p4) by ring]; exact hn_lt')
        (by calc S6_0 * (p2 * p2 + p2 + 1) * (p4 * p4 + p4 + 1) * (p1 + 1) * (p3 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p2 * p2 * p4 * p4 * p1) * p3 + 18 := by rw [hn_eq]; ring)
    · rcases h2_34 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef_no2; rw [hS6_eq0] at hsig_eq hdef_no2
      simp only [sigmaPE, pow_one, one_mul, pow_two] at hn_eq hn_lt' hsig_eq hdef_no2 h3_p1 h3_p2 h3_p3 h3_p4
      simp only [sigmaPE, one_mul] at h7_p1 h7_p3 h7_p4 h19_p1 h19_p3 h19_p4 h23_p1 h23_p3 h23_p4 h29_p1 h29_p3 h29_p4 h61_p1 h61_p3 h61_p4
      have hq3 : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
      have hq4 : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
      simp only [hq3, hq4] at hsig_eq hdef_no2 h3_p3 h3_p4 h7_p3 h7_p4 h19_p3 h19_p4 h23_p3 h23_p4 h29_p3 h29_p4 h61_p3 h61_p4
      exact dispatch_2sq hp3_p hp4_p hp1_p hp2_p hp3_83 hp1_83 hp34_lt hp12_lt h3_p3 h3_p4 h3_p1 h3_p2
        h7_p3 h19_p3 h23_p3 h29_p3 h61_p3 h7_p4 h19_p4 h23_p4 h29_p4 h61_p4 h7_p1 h19_p1 h23_p1 h29_p1 h61_p1
        (by rw [show S6_0 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p1 + 1) =
              S6_0 * (p1 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) by ring,
            show M6_0 * p3 * p3 * p4 * p4 * p1 = M6_0 * p1 * (p3 * p3) * (p4 * p4) by ring]; exact hdef_no2)
        (by rw [show M6_0 * p3 * p3 * p4 * p4 * p1 * p2 = M6_0 * p1 * p2 * (p3 * p3) * (p4 * p4) by ring]; exact hn_lt')
        (by calc S6_0 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p3 * p3 * p4 * p4 * p1) * p2 + 18 := by rw [hn_eq]; ring)
    · rcases hc1 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      have h1s : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]
      simp only [h1s, pow_one] at hn_eq hn_lt' hsig_eq hdef9 h3_p2 h3_p3 h3_p4 h7_p2 h7_p3 h19_p2 h19_p3 h23_p2 h23_p3 h29_p2 h29_p3 h61_p2 h61_p3
      exact dispatch_cube hp1_p hp2_p hp3_p hp4_p hp1_83 hp2_83 hp23_lt hp34_lt
        h3_p1 h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h3_p2 h3_p3 h3_p4
        h7_p2 h19_p2 h23_p2 h29_p2 h61_p2 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3
        (by rw [show M6_0 * p1 * p1 * p1 * p2 * p3 = M6_0 * p1 ^ 3 * p2 * p3 by ring]; exact hdef9)
        (by rw [show M6_0 * p1 * p1 * p1 * p2 * p3 * p4 = M6_0 * p1 ^ 3 * p2 * p3 * p4 by ring]; exact hn_lt')
        (by rw [← hsig_eq, hS_eq_18, hn_eq]; ring)
    · rcases hc2 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      have h1s : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]
      simp only [h1s, pow_one] at hn_eq hn_lt' hsig_eq hdef9 h3_p1 h3_p3 h3_p4 h7_p1 h7_p3 h19_p1 h19_p3 h23_p1 h23_p3 h29_p1 h29_p3 h61_p1 h61_p3
      exact dispatch_cube hp2_p hp1_p hp3_p hp4_p hp2_83 hp1_83 hp13_lt hp34_lt
        h3_p2 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2 h3_p1 h3_p3 h3_p4
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3
        (by rw [show S6_0 * sigmaPE p2 3 * (p1 + 1) * (p3 + 1) = S6_0 * (p1 + 1) * sigmaPE p2 3 * (p3 + 1) by ring,
            show M6_0 * p2 * p2 * p2 * p1 * p3 = M6_0 * p1 * p2 ^ 3 * p3 by ring]; exact hdef9)
        (by rw [show M6_0 * p2 * p2 * p2 * p1 * p3 * p4 = M6_0 * p1 * p2 ^ 3 * p3 * p4 by ring]; exact hn_lt')
        (by calc S6_0 * sigmaPE p2 3 * (p1 + 1) * (p3 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p2 * p2 * p2 * p1 * p3) * p4 + 18 := by rw [hn_eq]; ring)
    · rcases hc3 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef9; rw [hS6_eq0] at hsig_eq hdef9
      have h1s : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]
      simp only [h1s, pow_one] at hn_eq hn_lt' hsig_eq hdef9 h3_p1 h3_p2 h3_p4 h7_p1 h7_p2 h19_p1 h19_p2 h23_p1 h23_p2 h29_p1 h29_p2 h61_p1 h61_p2
      exact dispatch_cube hp3_p hp1_p hp2_p hp4_p hp3_83 hp1_83 hp12_lt hp24_lt
        h3_p3 h7_p3 h19_p3 h23_p3 h29_p3 h61_p3 h3_p1 h3_p2 h3_p4
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2
        (by rw [show S6_0 * sigmaPE p3 3 * (p1 + 1) * (p2 + 1) = S6_0 * (p1 + 1) * (p2 + 1) * sigmaPE p3 3 by ring,
            show M6_0 * p3 * p3 * p3 * p1 * p2 = M6_0 * p1 * p2 * p3 ^ 3 by ring]; exact hdef9)
        (by rw [show M6_0 * p3 * p3 * p3 * p1 * p2 * p4 = M6_0 * p1 * p2 * p3 ^ 3 * p4 by ring]; exact hn_lt')
        (by calc S6_0 * sigmaPE p3 3 * (p1 + 1) * (p2 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p3 * p3 * p3 * p1 * p2) * p4 + 18 := by rw [hn_eq]; ring)
    · rcases hc4 with ⟨rfl, rfl, rfl, rfl⟩
      rw [hM6_eq0] at hn_eq hn_lt' hdef_no3; rw [hS6_eq0] at hsig_eq hdef_no3
      have h1s : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]
      simp only [h1s, pow_one] at hn_eq hn_lt' hsig_eq hdef_no3 h3_p1 h3_p2 h3_p3 h7_p1 h7_p2 h19_p1 h19_p2 h23_p1 h23_p2 h29_p1 h29_p2 h61_p1 h61_p2
      exact dispatch_cube hp4_p hp1_p hp2_p hp3_p hp4_83 hp1_83 hp12_lt hp23_lt
        h3_p4 h7_p4 h19_p4 h23_p4 h29_p4 h61_p4 h3_p1 h3_p2 h3_p3
        h7_p1 h19_p1 h23_p1 h29_p1 h61_p1 h7_p2 h19_p2 h23_p2 h29_p2 h61_p2
        (by rw [show S6_0 * sigmaPE p4 3 * (p1 + 1) * (p2 + 1) = S6_0 * (p1 + 1) * (p2 + 1) * sigmaPE p4 3 by ring,
            show M6_0 * p4 * p4 * p4 * p1 * p2 = M6_0 * p1 * p2 * p4 ^ 3 by ring]; exact hdef_no3)
        (by rw [show M6_0 * p4 * p4 * p4 * p1 * p2 * p3 = M6_0 * p1 * p2 * p3 * p4 ^ 3 by ring]; exact hn_lt')
        (by calc S6_0 * sigmaPE p4 3 * (p1 + 1) * (p2 + 1) * (p3 + 1) = S := by rw [hsig_eq]; ring
              _ = 2 * n + 18 := hS_eq_18
              _ = 2 * (M6_0 * p4 * p4 * p4 * p1 * p2) * p3 + 18 := by rw [hn_eq]; ring)
  · have hM6_ge19 : 19 * M6_0 ≤ M6 := by
      have hge2 := exists_ge2_of_ne_1111 he19 he23 he29 he61 h1111
      have h19p : 19 ≤ 19 ^ e19 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19
      have h23p : 23 ≤ 23 ^ e23 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23
      have h29p : 29 ≤ 29 ^ e29 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29
      have h61p : 61 ≤ 61 ^ e61 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he61) 61
      rcases hge2 with h | h | h | h
      · calc 19 * M6_0 = 27 * 7 * 19 ^ 2 * 23 * 29 * 61 := by norm_num [M6_0]
          _ ≤ M6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
              (Nat.pow_le_pow_right (by decide) h)) h23p) h29p) h61p
      · calc 19 * M6_0 ≤ 27 * 7 * 19 * 23 ^ 2 * 29 * 61 := by norm_num [M6_0]
          _ ≤ M6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
              h19p) (Nat.pow_le_pow_right (by decide) h)) h29p) h61p
      · calc 19 * M6_0 ≤ 27 * 7 * 19 * 23 * 29 ^ 2 * 61 := by norm_num [M6_0]
          _ ≤ M6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
              h19p) h23p) (Nat.pow_le_pow_right (by decide) h)) h61p
      · calc 19 * M6_0 ≤ 27 * 7 * 19 * 23 * 29 * 61 ^ 2 := by norm_num [M6_0]
          _ ≤ M6 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
              h19p) h23p) h29p) (Nat.pow_le_pow_right (by decide) h)
    have hcases5 := exp_cases_other_of_lt hM6_ge19 hp1_83 hp2_89 hp3_97 hp4_101 ha1 ha2 ha3 ha4 hn_lt'
    rcases hΔ with h2 | h6 | h14 | h18
    · have hS_eq : S = 2 * n + 2 := eq_add_of_sub_eq_of_lt hAb h2
      have h3_ndS : ¬ 3 ∣ S := hnot_dvd_S_of h3_dvd_n hS_eq (by decide)
      have h7_ndS : ¬ 7 ∣ S := hnot_dvd_S_of h7_dvd_n hS_eq (by decide)
      exact not_three_dvd_S6_kill he19 he23 he29 he61 hM6_lim
        (fun h => h3_ndS (dvd_trans h hS6_dvd_S)) (fun h => h7_ndS (dvd_trans h hS6_dvd_S))
    · have hS_eq : S = 2 * n + 6 := eq_add_of_sub_eq_of_lt hAb h6
      have h9_ndS : ¬ 9 ∣ S := hnot_dvd_S_of h9_dvd_n hS_eq (by decide)
      have h7_ndS : ¬ 7 ∣ S := hnot_dvd_S_of h7_dvd_n hS_eq (by decide)
      obtain ⟨h7_p1, h7_p2, h7_p3, h7_p4⟩ := htail_mod h7_ndS
      have h3_S6 : 3 ∣ S6 := by
        by_contra h3nd
        exact not_three_dvd_S6_kill he19 he23 he29 he61 hM6_lim h3nd (fun h => h7_ndS (dvd_trans h hS6_dvd_S))
      have h3_nd_tail : ∀ {x : ℕ}, S6 * x ∣ S → ¬ 3 ∣ x := fun {x} hS6x h3x => by
        rcases h3_S6 with ⟨k, hk⟩; rcases h3x with ⟨m, hm⟩
        exact h9_ndS (dvd_trans ⟨k * m, by rw [hk, hm]; ring⟩ hS6x)
      obtain ⟨hok_a1, hok_sq⟩ := extract_prefix_loops ok_d6 he19 he19_le4 he23 he23_le4
        he29 he29_le4 he61 he61_le3 hM6_lim hS6_lt h19_S6 h23_S6 h29_S6 h61_S6
        (fun _ => fun hm => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S))
        (fun h => by cases h)
        (fun _ => ⟨Nat.mod_eq_zero_of_dvd h3_S6, fun hm => h9_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S)⟩)
        (fun h => by cases h)
      exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq
        hdef9 hdef_no3 (fun h => by cases h)
        (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩))
        (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩))
        (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩))
        (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩))
        (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 hcases5
    · have hS_eq : S = 2 * n + 14 := eq_add_of_sub_eq_of_lt hAb h14
      have h3_ndS : ¬ 3 ∣ S := hnot_dvd_S_of h3_dvd_n hS_eq (by decide)
      obtain ⟨h3m1, h3m2, h3m3, h3m4⟩ := htail_mod h3_ndS
      obtain ⟨hok_a1, hok_sq⟩ := extract_prefix_loops ok_d14 he19 he19_le4 he23 he23_le4
        he29 he29_le4 he61 he61_le3 hM6_lim hS6_lt h19_S6 h23_S6 h29_S6 h61_S6
        (fun h => by cases h)
        (fun _ => fun hm => h3_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S))
        (fun h => by cases h) (fun h => by cases h)
      exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
        (fun _ => rfl) (fun hp hp83 hm _ => ge_97_of_m6 hp hp83 hm)
        (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq
        hdef9 hdef_no3 (fun h => by cases h)
        (fun _ hd => h3m1 (Nat.mod_eq_zero_of_dvd hd))
        (fun _ hd => h3m2 (Nat.mod_eq_zero_of_dvd hd))
        (fun _ hd => h3m3 (Nat.mod_eq_zero_of_dvd hd))
        (fun _ hd => h3m4 (Nat.mod_eq_zero_of_dvd hd))
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
        h61_p1 h61_p2 h61_p3 h61_p4 hcases5
    · have hS_eq : S = 2 * n + 18 := eq_add_of_sub_eq_of_lt hAb h18
      have h7_ndS : ¬ 7 ∣ S := hnot_dvd_S_of h7_dvd_n hS_eq (by decide)
      obtain ⟨h7_p1, h7_p2, h7_p3, h7_p4⟩ := htail_mod h7_ndS
      have h3_S6 : 3 ∣ S6 := by
        by_contra h3nd
        exact not_three_dvd_S6_kill he19 he23 he29 he61 hM6_lim h3nd (fun h => h7_ndS (dvd_trans h hS6_dvd_S))
      by_cases h9_S6 : 9 ∣ S6
      · have h3_nd_tail : ∀ {x : ℕ}, S6 * x ∣ S → ¬ 3 ∣ x := fun {x} hS6x h3x => by
          rcases h9_S6 with ⟨k, hk⟩; rcases h3x with ⟨m, hm⟩
          exact h27_ndS (dvd_trans ⟨k * m, by rw [hk, hm]; ring⟩ hS6x)
        obtain ⟨hok_a1, hok_sq⟩ := extract_prefix_loops ok_d18_v2 he19 he19_le4 he23 he23_le4
          he29 he29_le4 he61 he61_le3 hM6_lim hS6_lt h19_S6 h23_S6 h29_S6 h61_S6
          (fun _ => fun hm => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S))
          (fun h => by cases h) (fun h => by cases h)
          (fun _ => ⟨Nat.mod_eq_zero_of_dvd h9_S6, fun hm => h27_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S)⟩)
        exact dispatch_a1_or_1sq (Or.inr rfl) (by decide) (by norm_num) (by decide) (by decide)
          (fun _ => rfl) (fun hp hp83 hm h7 => ge_103_of_m6_nd7 hp hp83 hm (h7 rfl))
          (fun hq83 hm h19 => ge_89_of_sq_nd19 hq83 (by simpa using hm) h19) hok_a1 hok_sq
          hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq
          hdef9 hdef_no3 (fun h => by cases h)
          (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩))
          (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩))
          (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩))
          (fun _ => h3_nd_tail (by rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩))
          (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
          h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
          h61_p1 h61_p2 h61_p3 h61_p4 hcases5
      · obtain ⟨hok_a1, hok_sq⟩ := extract_prefix_loops ok_d18_v1 he19 he19_le4 he23 he23_le4
          he29 he29_le4 he61 he61_le3 hM6_lim hS6_lt h19_S6 h23_S6 h29_S6 h61_S6
          (fun _ => fun hm => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS6_dvd_S))
          (fun h => by cases h)
          (fun _ => ⟨Nat.mod_eq_zero_of_dvd h3_S6, fun hm => h9_S6 (Nat.dvd_of_mod_eq_zero hm)⟩)
          (fun h => by cases h)
        exact dispatch_a1_or_1sq (Or.inl rfl) (by decide) (by norm_num) (by decide) (by decide)
          (fun h => by cases h) (fun _ hp83 _ _ => hp83) (fun hq83 _ _ => hq83) hok_a1 hok_sq
          hp1_p hp2_p hp3_p hp4_p hp1_83 hp12_lt hp23_lt hp34_lt hn_lt' hn_eq hsig_eq hS_eq
          hdef9 hdef_no3 (fun _ => h27_ndS)
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          (fun _ => h7_p1) (fun _ => h7_p2) (fun _ => h7_p3) (fun _ => h7_p4)
          h19_p1 h19_p2 h19_p3 h19_p4 h23_p1 h23_p2 h23_p3 h23_p4 h29_p1 h29_p2 h29_p3 h29_p4
          h61_p1 h61_p2 h61_p3 h61_p4 hcases5

/- ### Part 5: Assembly into the exact H2 declaration -/

private lemma tail_bounds {p1 p2 p3 p4 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_83 : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) :
    83 ≤ p1 ∧ 89 ≤ p2 ∧ 97 ≤ p3 ∧ 101 ≤ p4 := by
  rcases ho2 with ⟨k2, hk2⟩
  rcases ho3 with ⟨k3, hk3⟩
  rcases ho4 with ⟨k4, hk4⟩
  have h89 : 89 ≤ p2 := by
    by_contra h; push Not at h
    have hcases : p2 = 85 ∨ p2 = 87 := by omega
    rcases hcases with rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 85) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 87) hp2_p
  have h97 : 97 ≤ p3 := by
    by_contra h; push Not at h
    have hcases : p3 = 91 ∨ p3 = 93 ∨ p3 = 95 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 91) hp3_p
    · exact (by norm_num : ¬ Nat.Prime 93) hp3_p
    · exact (by norm_num : ¬ Nat.Prime 95) hp3_p
  have h101 : 101 ≤ p4 := by
    by_contra h; push Not at h
    have : p4 = 99 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 99) hp4_p
  exact ⟨hp1_83, h89, h97, h101⟩

private lemma core_contradiction
    {e19 e23 e29 e61 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29) (he61 : 1 ≤ e61)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_83 : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef9 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (hdef_no2 : 40 * 8 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * sigmaPE 61 e61 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * 61 ^ e61 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4)) : False := by
  obtain ⟨hp1_83', hp2_89, hp3_97, hp4_101⟩ :=
    tail_bounds hp2_p hp3_p hp4_p ho2 ho3 ho4 hp1_83 hp12 hp23 hp34
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hdelta := delta_eq_2_6_14_18 he19 he23 he29 he61 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_83' hp2_89 hp3_97 hp4_101 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hS_eq hweird hdef9
  exact delta_contradiction he19 he23 he29 he61 hp1_p hp2_p hp3_p hp4_p
    hp1_83' hp2_89 hp3_97 hp4_101 (by omega) (by omega) (by omega)
    ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hdef9 hdef_no3 hdef_no2 hdelta hAb

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ ⟨hallp, hpw⟩ n hn_lt hweird hdef
  rcases xs with _ | ⟨⟨q0, e0⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q1, e1⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q2, e2⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q3, e3⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q4, e4⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨⟨q5, e5⟩, xs6⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs6 with _ | ⟨_, _⟩
  swap
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, List.foldr_cons, List.foldr_nil] at hxs hys
  rcases hxs with ⟨⟨_, hq0, _, he0⟩, ⟨_, hq1, _, he1⟩, ⟨_, hq2, he2, _⟩,
    ⟨_, hq3, he3, _⟩, ⟨_, hq4, he4, _⟩, ⟨_, hq5, he5, _⟩, _⟩
  have he0' : e0 = 3 := (he0 True.intro).symm
  have he1' : e1 = 1 := (he1 True.intro).symm
  subst hq0 hq1 hq2 hq3 hq4 hq5 he0' he1'
  rcases hys with ⟨hp1_83, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2, hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, _⟩
  let L10 : List (ℕ × ℕ) :=
    [(3, 3), (7, 1), (19, e2), (23, e3), (29, e4), (61, e5)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  have hsig_raw := sum_divisors_pair_list L10 hpw hallp
  have hn_map : n = (L10.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_eq : n = 27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_map]; dsimp only [L10]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hS_eq : ∑ d ∈ n.divisors, d =
      40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_map, hsig_raw]; dsimp only [L10]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, sigmaPE]
    ring
  have hdef9 : 40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    let L9 : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e2), (23, e3), (29, e4), (61, e5), (p1, a1), (p2, a2), (p3, a3)]
    have hL9_pw : L9.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L9, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL9_p : ∀ x ∈ L9, x.1.Prime := by
      intro x hx
      simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    let m9 := (L9.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm9_eq : m9 = 27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [m9, L9]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm9_pos : 0 < m9 := by
      rw [hm9_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
        (pow_pos hp3_p.pos _)
    have hm9_lt : m9 < n := by
      have hp4_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega : 1 < p4) (Nat.le_self_pow (by omega) p4)
      have hn_mul : n = m9 * p4 ^ a4 := by rw [hn_eq, hm9_eq]
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm9_pos hp4_gt1
    have hm9_dvd : m9 ∣ n := ⟨p4 ^ a4, by rw [hn_eq, hm9_eq]⟩
    have hm9_def := hdef m9 (Nat.mem_properDivisors.mpr ⟨hm9_dvd, hm9_lt⟩)
    unfold Nat.Deficient at hm9_def
    have hsplit : ∑ d ∈ m9.divisors, d = (∑ d ∈ m9.properDivisors, d) + m9 := by
      have hh : ∑ d ∈ m9.divisors, d = ∑ d ∈ insert m9 m9.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm9_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig9 : ∑ d ∈ m9.divisors, d =
        40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [sum_divisors_pair_list L9 hL9_pw hL9_p]
      dsimp only [L9]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm9_eq, ← hsig9]; omega
  have hdef_no3 : 40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4) := by
    let L9b : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e2), (23, e3), (29, e4), (61, e5), (p1, a1), (p2, a2), (p4, a4)]
    have hL9b_pw : L9b.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L9b, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL9b_p : ∀ x ∈ L9b, x.1.Prime := by
      intro x hx
      simp only [L9b, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp4_p
    let m9b := (L9b.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm9b_eq : m9b = 27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 := by
      dsimp only [m9b, L9b]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm9b_pos : 0 < m9b := by
      rw [hm9b_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
        (pow_pos hp4_p.pos _)
    have hm9b_lt : m9b < n := by
      have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega : 1 < p3) (Nat.le_self_pow (by omega) p3)
      have hn_mul : n = m9b * p3 ^ a3 := by rw [hn_eq, hm9b_eq]; ring
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm9b_pos hp3_gt1
    have hm9b_dvd : m9b ∣ n := ⟨p3 ^ a3, by rw [hn_eq, hm9b_eq]; ring⟩
    have hm9b_def := hdef m9b (Nat.mem_properDivisors.mpr ⟨hm9b_dvd, hm9b_lt⟩)
    unfold Nat.Deficient at hm9b_def
    have hsplit : ∑ d ∈ m9b.divisors, d = (∑ d ∈ m9b.properDivisors, d) + m9b := by
      have hh : ∑ d ∈ m9b.divisors, d = ∑ d ∈ insert m9b m9b.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm9b_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig9b : ∑ d ∈ m9b.divisors, d =
        40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 := by
      rw [sum_divisors_pair_list L9b hL9b_pw hL9b_p]
      dsimp only [L9b]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm9b_eq, ← hsig9b]; omega
  have hdef_no2 : 40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4) := by
    let L9c : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e2), (23, e3), (29, e4), (61, e5), (p1, a1), (p3, a3), (p4, a4)]
    have hL9c_pw : L9c.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L9c, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL9c_p : ∀ x ∈ L9c, x.1.Prime := by
      intro x hx
      simp only [L9c, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp3_p
      · exact hp4_p
    let m9c := (L9c.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm9c_eq : m9c = 27 * 7 * 19 ^ e2 * 23 ^ e3 * 29 ^ e4 * 61 ^ e5 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [m9c, L9c]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm9c_pos : 0 < m9c := by
      rw [hm9c_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp3_p.pos _))
        (pow_pos hp4_p.pos _)
    have hm9c_lt : m9c < n := by
      have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega : 1 < p2) (Nat.le_self_pow (by omega) p2)
      have hn_mul : n = m9c * p2 ^ a2 := by rw [hn_eq, hm9c_eq]; ring
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm9c_pos hp2_gt1
    have hm9c_dvd : m9c ∣ n := ⟨p2 ^ a2, by rw [hn_eq, hm9c_eq]; ring⟩
    have hm9c_def := hdef m9c (Nat.mem_properDivisors.mpr ⟨hm9c_dvd, hm9c_lt⟩)
    unfold Nat.Deficient at hm9c_def
    have hsplit : ∑ d ∈ m9c.divisors, d = (∑ d ∈ m9c.properDivisors, d) + m9c := by
      have hh : ∑ d ∈ m9c.divisors, d = ∑ d ∈ insert m9c m9c.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm9c_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig9c : ∑ d ∈ m9c.divisors, d =
        40 * 8 * sigmaPE 19 e2 * sigmaPE 23 e3 * sigmaPE 29 e4 * sigmaPE 61 e5 *
        sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [sum_divisors_pair_list L9c hL9c_pw hL9c_p]
      dsimp only [L9c]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm9c_eq, ← hsig9c]; omega
  exact core_contradiction he2 he3 he4 he5 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_83 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq rfl hS_eq hweird hdef9 hdef_no3 hdef_no2

end Erdos470TenPrimeCut83H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  Erdos470TenPrimeCut83H2.h2_proof

