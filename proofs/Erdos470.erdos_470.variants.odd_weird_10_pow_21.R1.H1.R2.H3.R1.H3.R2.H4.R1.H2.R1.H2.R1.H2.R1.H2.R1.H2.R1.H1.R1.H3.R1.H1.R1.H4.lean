import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of H4 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 4, false), (7, 2, false), (13, 2, true), (23, 1, false)] 85 4 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_..._R1_H3_R1_H1_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  three-variable AM-GM pruning, and kernel-certified small-excess search framework from
  earlier checked bdolan02 Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 89 <= p1, 97 <= p2, 101 <= p3, 103 <= p4. Proper-divisor
   deficiency of M7 gives 51 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 670761 = 3^4 * 7^2 * 13^2 cover [7, 14] and [19, 591371].
   Residue lifts across 3^(e3 - 4) (using divisors of 49) and 7^(e7 - 2) (using divisors of 1053)
   followed by prime-power lifts across 23^e23, p1^a1, p2^a2, p3^a3, p4^a4 unconditionally cover
   [19, U] with 670761 * U = 591371 * n > 670761 * Delta, eliminating every Delta >= 19.
3. Since 3 | 183 = sigma(13^2) and 3 | n, we have 3 | Delta. If all variable exponents were even
   then n >= 670761 * 23^2 * 89^2 * 97^2 * 101^2 * 103^2 > 10^21, so 2 | sigma(n) and hence
   6 | Delta. Direct coverage of [7, 14] on 670761 kills Delta = 12, leaving Delta in {6, 18}.
4. For Delta in {6, 18}, none of 7, 13, 23, 27 divide sigma(n). If 9 does not divide S4
   (which includes all of Delta = 6), then e7 >= 3 and e23 >= 4, so p1 * p2 * p3 <= 195^3 and
   3-variable AM-GM forces M7 abundant. Thus 9 | S4, Delta = 18, and 3, 7, 13, 23 do not divide
   sigma(p_i^a_i) for any tail prime.
5. If e7 = 2 then 3 does not divide sigma(23^e23), forcing e23 >= 4 and a_i = 1 by size.
   If e7 >= 3, 3-variable AM-GM eliminates any two a_i >= 2 (B = 145) and any a_i >= 3 (B = 171).
   The remaining squarefree (a_i = 1) and single-square (one a_i = 2) tail patterns are
   exhaustively eliminated across 4 <= e3 <= 16, 2 <= e7 <= 8, 1 <= e23 <= 5 by six
   kernel-verified shards.
-/

namespace Erdos470EightPrimeCut85H4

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

private lemma sigmaPE_ratio_mono_add (p e : ℕ) :
    ∀ d : ℕ, sigmaPE p e * p ^ (e + d) ≤ sigmaPE p (e + d) * p ^ e
  | 0 => by simp
  | d + 1 => by
    have ih := sigmaPE_ratio_mono_add p e d
    have hstep : sigmaPE p (e + d) * p ≤ sigmaPE p (e + d + 1) := by
      rw [sigmaPE]; exact Nat.le_succ _
    calc sigmaPE p e * p ^ (e + (d + 1))
        = (sigmaPE p e * p ^ (e + d)) * p := by rw [← add_assoc, pow_succ]; ring
      _ ≤ (sigmaPE p (e + d) * p ^ e) * p := Nat.mul_le_mul_right p ih
      _ = (sigmaPE p (e + d) * p) * p ^ e := by ring
      _ ≤ sigmaPE p (e + d + 1) * p ^ e := Nat.mul_le_mul_right _ hstep

private lemma sigmaPE_ratio_mono {p e1 e2 : ℕ} (h : e1 ≤ e2) :
    sigmaPE p e1 * p ^ e2 ≤ sigmaPE p e2 * p ^ e1 := by
  have heq : e2 = e1 + (e2 - e1) := (Nat.add_sub_of_le h).symm
  rw [heq]
  exact sigmaPE_ratio_mono_add p e1 (e2 - e1)

private lemma sigmaPE_ge_mul_succ {p e : ℕ} (he : 1 ≤ e) :
    p ^ (e - 1) * (p + 1) ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega, sigmaPE_split]
  have hpk : p ^ k ≤ sigmaPE p k := pow_le_sigmaPE p k
  have : p ^ k * (p + 1) = p ^ (k + 1) + p ^ k := by rw [pow_succ]; ring
  omega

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

private lemma sigmaPE_mod_two_of_odd {p : ℕ} (ho : Odd p) :
    ∀ e : ℕ, sigmaPE p e % 2 = (e + 1) % 2
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    have ih := sigmaPE_mod_two_of_odd ho e
    rcases ho with ⟨k, rfl⟩
    rw [sigmaPE, Nat.add_mod, Nat.mul_mod, ih]
    have hk : (2 * k + 1) % 2 = 1 := by omega
    rw [hk]
    have h1 : ((e + 1) % 2 * 1 % 2 + 1 % 2) % 2 = ((e + 1) % 2 + 1) % 2 := by omega
    rw [h1]; omega

private lemma even_sigmaPE_of_odd_exp {p e : ℕ} (ho : Odd p) (he : e % 2 = 1) :
    2 ∣ sigmaPE p e := by
  have h := sigmaPE_mod_two_of_odd ho e
  exact Nat.dvd_of_mod_eq_zero (by omega)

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

private lemma two_le_of_pos_even {e : ℕ} (h1 : 1 ≤ e) (h2 : e % 2 = 0) : 2 ≤ e := by omega

private lemma even_exp_of_not_two_dvd {p e : ℕ} (ho : Odd p) (hnd : ¬ 2 ∣ sigmaPE p e) :
    e % 2 = 0 :=
  (Nat.mod_two_eq_zero_or_one e).resolve_right fun h => hnd (even_sigmaPE_of_odd_exp ho h)

private lemma even_exp_of_not_three_dvd_mod2 {p e : ℕ} (hp : p % 3 = 2) (hnd : ¬ 3 ∣ sigmaPE p e) :
    e % 2 = 0 :=
  (Nat.mod_two_eq_zero_or_one e).resolve_right fun h => hnd (three_dvd_sigmaPE_of_mod2_odd hp h)

private lemma amgm3 (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have h1 : (0 : ℤ) ≤ ((a : ℤ) + b + 7 * c) * ((a : ℤ) - b) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have h2 : (0 : ℤ) ≤ ((b : ℤ) + c + 7 * a) * ((b : ℤ) - c) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have h3 : (0 : ℤ) ≤ ((c : ℤ) + a + 7 * b) * ((c : ℤ) - a) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * a * b * c) =
      ((a : ℤ) + b + 7 * c) * ((a : ℤ) - b) ^ 2 +
      ((b : ℤ) + c + 7 * a) * ((b : ℤ) - c) ^ 2 +
      ((c : ℤ) + a + 7 * b) * ((c : ℤ) - a) ^ 2 := by ring
  linarith only [h1, h2, h3, hid]

private lemma nat_le_of_sq_le {x y : ℕ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hgt; push Not at hgt
  exact not_le_of_gt (Nat.pow_lt_pow_left hgt (by decide)) h

private lemma nat_le_of_pow_three_le {x y : ℕ} (h : x ^ 3 ≤ y ^ 3) : x ≤ y := by
  by_contra hgt; push Not at hgt
  exact not_le_of_gt (Nat.pow_lt_pow_left hgt (by decide)) h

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

private lemma ge_109_of_v2 {p : ℕ} (hp : p.Prime) (hp89 : 89 ≤ p) (hm6 : p % 6 = 1)
    (h7 : (p + 1) % 7 ≠ 0) (h13 : (p + 1) % 13 ≠ 0) : 109 ≤ p := by
  by_contra hlt; push Not at hlt
  have hcases : p = 91 ∨ p = 97 ∨ p = 103 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime 91) hp
  · exact h7 (by decide)
  · exact h13 (by decide)

private lemma exp_cases_of_le2_not_two {a1 a2 a3 a4 : ℕ}
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (u1 : a1 ≤ 2) (u2 : a2 ≤ 2) (u3 : a3 ≤ 2) (u4 : a4 ≤ 2)
    (n12 : ¬ (2 ≤ a1 ∧ 2 ≤ a2)) (n13 : ¬ (2 ≤ a1 ∧ 2 ≤ a3)) (n14 : ¬ (2 ≤ a1 ∧ 2 ≤ a4))
    (n23 : ¬ (2 ≤ a2 ∧ 2 ≤ a3)) (n24 : ¬ (2 ≤ a2 ∧ 2 ≤ a4)) (n34 : ¬ (2 ≤ a3 ∧ 2 ≤ a4)) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by omega

private lemma add6_le_of_lt_mod6 {x y : ℕ} (hx : x % 6 = 1) (hy : y % 6 = 1) (hlt : x < y) :
    x + 6 ≤ y := by omega

private lemma add6_le_of_lt_mod6_five {x y : ℕ} (hx : x % 6 = 5) (hy : y % 6 = 5) (hlt : x < y) :
    x + 6 ≤ y := by omega

/- ### Part 2: Proper-divisor interval coverage on 670761 = 81 * 49 * 169 and lifting -/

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

private def divList670761Prop : List ℕ :=
  [223587, 95823, 74529, 51597, 31941, 24843, 17199, 13689, 10647, 8281,
   7371, 5733, 4563, 3969, 3549, 2457, 1911, 1521, 1323, 1183, 1053,
   819, 637, 567, 507, 441, 351, 273, 189, 169, 147, 117, 91, 81, 63, 49,
   39, 27, 21, 13, 9, 7, 3, 1]

private lemma divList670761Prop_nodup : divList670761Prop.Nodup := by decide

private lemma divList670761Prop_sub : ∀ d ∈ divList670761Prop, d ∣ 670761 ∧ d < 670761 := by decide

private lemma cov_7_14 : coversInterval divList670761Prop 7 14 = true := by decide +kernel

private lemma cov_19_591371 : coversInterval divList670761Prop 19 591371 = true := by decide +kernel

private lemma cover_670761_7_14 :
    ∀ t, 7 ≤ t → t ≤ 14 → ∃ T ⊆ (670761 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList670761Prop_nodup cov_7_14 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList670761Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private lemma cover_670761_19_591371 :
    ∀ t, 19 ≤ t → t ≤ 591371 → ∃ T ⊆ (670761 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList670761Prop_nodup cov_19_591371 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList670761Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private def res3F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | _ => {1, 7}

private def res7F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {9}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {3, 9}
  | _ => {13}

private lemma res3F_spec : ∀ r < 3,
    (∀ d ∈ res3F r, d ∣ 49 ∧ d < 49 ∧ ¬ 3 ∣ d) ∧
    (∑ d ∈ res3F r, d) ≤ 8 ∧ (∑ d ∈ res3F r, d) % 3 = r := by decide

private lemma res7F_spec : ∀ r < 7,
    (∀ d ∈ res7F r, d ∣ 1053 ∧ d < 1053 ∧ ¬ 7 ∣ d) ∧
    (∑ d ∈ res7F r, d) ≤ 13 ∧ (∑ d ∈ res7F r, d) % 7 = r := by decide

/- ### Part 3: Unconditional elimination of Delta >= 19 and reduction to Delta in {6, 18} -/

private lemma delta_eq_6_or_18
    {e3 e7 e23 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he23 : 1 ≤ e23)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_89 : 89 ≤ p1) (hp2_97 : 97 ≤ p2) (hp3_101 : 101 ≤ p3) (hp4_103 : 103 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef7 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    S - 2 * n = 6 ∨ S - 2 * n = 18 := by
  have hM3_eq : 3 ^ e3 * 7 ^ e7 * 169 = 670761 * 3 ^ (e3 - 4) * 7 ^ (e7 - 2) := by
    have h3s : 3 ^ e3 = 3 ^ 4 * 3 ^ (e3 - 4) := by rw [← pow_add, Nat.add_sub_of_le he3]
    have h7s : 7 ^ e7 = 7 ^ 2 * 7 ^ (e7 - 2) := by rw [← pow_add, Nat.add_sub_of_le he7]
    rw [h3s, h7s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (pow_pos (by decide) _) (pow_pos (by decide) _)) (by norm_num))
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
  have h51Δ : 51 * Δ < n := by
    have h4 : sigmaPE p4 a4 * 102 < p4 ^ a4 * 103 :=
      sigmaPE_lt_inf_ge p4 103 (by decide) hp4_103 a4
    have hS7_pos : 0 < sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      have hpos : ∀ p e, 0 < sigmaPE p e := fun p e => by
        cases e with
        | zero => simp [sigmaPE]
        | succ k => rw [sigmaPE]; omega
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (hpos 3 e3) (hpos 7 e7)) (by norm_num)) (hpos 23 e23))
        (hpos p1 a1)) (hpos p2 a2)) (hpos p3 a3)
    have h102S : 102 * S < 206 * n := by
      calc 102 * S
          = (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE p4 a4 * 102) := by
              rw [hsig_eq]; ring
        _ < (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (p4 ^ a4 * 103) :=
              Nat.mul_lt_mul_of_pos_left h4 hS7_pos
        _ < (2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) *
              (p4 ^ a4 * 103) :=
              Nat.mul_lt_mul_of_pos_right hdef7 (mul_pos (pow_pos hp4_p.pos _) (by norm_num))
        _ = 206 * n := by rw [hn_eq]; ring
    omega
  have h3pow_ge : 1 ≤ 3 ^ (e3 - 4) := Nat.one_le_pow _ _ (by decide)
  have h7pow_ge : 1 ≤ 7 ^ (e7 - 2) := Nat.one_le_pow _ _ (by decide)
  have hM3_ge : 670761 ≤ 3 ^ e3 * 7 ^ e7 * 169 := by
    rw [hM3_eq]
    calc 670761 = 670761 * 1 * 1 := by ring
      _ ≤ 670761 * 3 ^ (e3 - 4) * 7 ^ (e7 - 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 670761 h3pow_ge) h7pow_ge
  have h23_ge : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
  have hp1_pow_ge : 89 ≤ p1 ^ a1 := le_trans hp1_89 (Nat.le_self_pow (by omega) p1)
  have hp2_pow_ge : 97 ≤ p2 ^ a2 := le_trans hp2_97 (Nat.le_self_pow (by omega) p2)
  have hp3_pow_ge : 101 ≤ p3 ^ a3 := le_trans hp3_101 (Nat.le_self_pow (by omega) p3)
  have hp4_pow_ge : 103 ≤ p4 ^ a4 := le_trans hp4_103 (Nat.le_self_pow (by omega) p4)
  have hM4_ge : 15427503 ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 := by
    calc 15427503 = 670761 * 23 := by norm_num
      _ ≤ (3 ^ e3 * 7 ^ e7 * 169) * 23 ^ e23 := Nat.mul_le_mul hM3_ge h23_ge
  have hM5_ge : 1373047767 ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 := by
    calc 1373047767 = 15427503 * 89 := by norm_num
      _ ≤ (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23) * p1 ^ a1 := Nat.mul_le_mul hM4_ge hp1_pow_ge
  have hM6_ge : 133185633399 ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 := by
    calc 133185633399 = 1373047767 * 97 := by norm_num
      _ ≤ (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1) * p2 ^ a2 := Nat.mul_le_mul hM5_ge hp2_pow_ge
  have hM7_ge : 13451748973299 ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 13451748973299 = 133185633399 * 101 := by norm_num
      _ ≤ (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
          Nat.mul_le_mul hM6_ge hp3_pow_ge
  have hp1_ub : p1 ≤ 2835 := by
    by_contra hgt; push Not at hgt
    have h1 : 2836 ≤ p1 ^ a1 := le_trans hgt (Nat.le_self_pow (by omega) p1)
    have h2 : 2838 ≤ p2 ^ a2 := le_trans (by omega : 2838 ≤ p2) (Nat.le_self_pow (by omega) p2)
    have h3 : 2840 ≤ p3 ^ a3 := le_trans (by omega : 2840 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have h4 : 2842 ≤ p4 ^ a4 := le_trans (by omega : 2842 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 15427503 * 2836 * 2838 * 2840 * 2842 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM4_ge h1) h2) h3) h4
    have hbig : LIMIT ≤ 15427503 * 2836 * 2838 * 2840 * 2842 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp2_ub : p2 ≤ 8996 := by
    by_contra hgt; push Not at hgt
    have h2 : 8997 ≤ p2 ^ a2 := le_trans hgt (Nat.le_self_pow (by omega) p2)
    have h3 : 8999 ≤ p3 ^ a3 := le_trans (by omega : 8999 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have h4 : 9001 ≤ p4 ^ a4 := le_trans (by omega : 9001 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 1373047767 * 8997 * 8999 * 9001 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h2) h3) h4
    have hbig : LIMIT ≤ 1373047767 * 8997 * 8999 * 9001 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp3_ub : p3 ≤ 86650 := by
    by_contra hgt; push Not at hgt
    have h3 : 86651 ≤ p3 ^ a3 := le_trans hgt (Nat.le_self_pow (by omega) p3)
    have h4 : 86653 ≤ p4 ^ a4 := le_trans (by omega : 86653 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 133185633399 * 86651 * 86653 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hM6_ge h3) h4
    have hbig : LIMIT ≤ 133185633399 * 86651 * 86653 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hp4_ub : p4 ≤ 74339775 := by
    by_contra hgt; push Not at hgt
    have h4 : 74339776 ≤ p4 ^ a4 := le_trans hgt (Nat.le_self_pow (by omega) p4)
    have hprod : 13451748973299 * 74339776 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul hM7_ge h4
    have hbig : LIMIT ≤ 13451748973299 * 74339776 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hΔ_lt_19 : Δ < 19 := by
    by_contra hge19; push Not at hge19
    have hcov_m1 := cover_mul_res_pow res3F (by decide : 0 < 3) (by norm_num : 0 < 670761)
      (⟨13689, by norm_num⟩ : 49 ∣ 670761) (by norm_num : 19 * 3 + 8 ≤ 591371)
      res3F_spec cover_670761_19_591371 (e3 - 4)
    set M1 := 670761 * 3 ^ (e3 - 4)
    set U1 := 591371 * 3 ^ (e3 - 4)
    have hM1_pos : 0 < M1 := mul_pos (by norm_num) (pow_pos (by decide) _)
    have hU1_ge : 591371 ≤ U1 := Nat.le_mul_of_pos_right 591371 (pow_pos (by decide) _)
    have hcov_m2 := cover_mul_res_pow res7F (by decide : 0 < 7) hM1_pos
      (dvd_mul_of_dvd_left (⟨637, by norm_num⟩ : 1053 ∣ 670761) _) (by omega : 19 * 7 + 13 ≤ U1)
      res7F_spec hcov_m1 (e7 - 2)
    set M3 := 3 ^ e3 * 7 ^ e7 * 169
    set U3 := U1 * 7 ^ (e7 - 2)
    have hcov_M3 : ∀ t, 19 ≤ t → t ≤ U3 → ∃ T ⊆ M3.properDivisors, ∑ d ∈ T, d = t := by
      simpa [M3, M1, hM3_eq] using hcov_m2
    have hM3_pos : 0 < M3 := by omega
    have hU3_ge : 591371 ≤ U3 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide) _))
    have h3p : Nat.Prime 3 := by decide
    have h7p : Nat.Prime 7 := by decide
    have h13p : Nat.Prime 13 := by decide
    have h23p : Nat.Prime 23 := by decide
    have h169_eq : (169 : ℕ) = 13 ^ 2 := by norm_num
    have hndvd_M3 : ∀ {q : ℕ}, q.Prime → 13 < q → ¬ q ∣ M3 := fun hqp h13q => by
      dsimp only [M3]; rw [h169_eq]
      exact prime_not_dvd_mul hqp (prime_not_dvd_mul hqp
        (prime_not_dvd_pow_of_lt hqp h3p (by omega))
        (prime_not_dvd_pow_of_lt hqp h7p (by omega)))
        (prime_not_dvd_pow_of_lt hqp h13p h13q)
    have hcov_M4 := cover_mul_prime_pow hM3_pos (by decide : 2 ≤ 23) he23 (by decide : 1 ≤ 19)
      (hndvd_M3 h23p (by decide)) (by omega : 19 + 23 * 19 ≤ U3 + 1) hcov_M3
    set M4 := M3 * 23 ^ e23
    set U4 := U3 * 23 ^ e23
    have hM4_pos : 0 < M4 := mul_pos hM3_pos (pow_pos (by decide) _)
    have hU4_ge : 13601533 ≤ U4 := by
      calc 13601533 = 591371 * 23 := by norm_num
        _ ≤ U3 * 23 ^ e23 := Nat.mul_le_mul hU3_ge h23_ge
    have hndvd_M4 : ∀ {q : ℕ}, q.Prime → 23 < q → ¬ q ∣ M4 := fun hqp h23q =>
      prime_not_dvd_mul hqp (hndvd_M3 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp h23p h23q)
    have hcov_M5 := cover_mul_prime_pow hM4_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 19)
      (hndvd_M4 hp1_p (by omega)) (by omega : 19 + p1 * 19 ≤ U4 + 1) hcov_M4
    set M5 := M4 * p1 ^ a1
    set U5 := U4 * p1 ^ a1
    have hM5_pos : 0 < M5 := mul_pos hM4_pos (pow_pos hp1_p.pos _)
    have hU5_ge : 1210536437 ≤ U5 := by
      calc 1210536437 = 13601533 * 89 := by norm_num
        _ ≤ U4 * p1 ^ a1 := Nat.mul_le_mul hU4_ge hp1_pow_ge
    have hndvd_M5 : ∀ {q : ℕ}, q.Prime → p1 < q → ¬ q ∣ M5 := fun hqp hp1q =>
      prime_not_dvd_mul hqp (hndvd_M4 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp hp1_p hp1q)
    have hcov_M6 := cover_mul_prime_pow hM5_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 19)
      (hndvd_M5 hp2_p (by omega)) (by omega : 19 + p2 * 19 ≤ U5 + 1) hcov_M5
    set M6 := M5 * p2 ^ a2
    set U6 := U5 * p2 ^ a2
    have hM6_pos : 0 < M6 := mul_pos hM5_pos (pow_pos hp2_p.pos _)
    have hU6_ge : 117422034389 ≤ U6 := by
      calc 117422034389 = 1210536437 * 97 := by norm_num
        _ ≤ U5 * p2 ^ a2 := Nat.mul_le_mul hU5_ge hp2_pow_ge
    have hndvd_M6 : ∀ {q : ℕ}, q.Prime → p2 < q → ¬ q ∣ M6 := fun hqp hp2q =>
      prime_not_dvd_mul hqp (hndvd_M5 hqp (by omega)) (prime_not_dvd_pow_of_lt hqp hp2_p hp2q)
    have hcov_M7 := cover_mul_prime_pow hM6_pos (by omega : 2 ≤ p3) ha3 (by decide : 1 ≤ 19)
      (hndvd_M6 hp3_p (by omega)) (by omega : 19 + p3 * 19 ≤ U6 + 1) hcov_M6
    set M7 := M6 * p3 ^ a3
    set U7 := U6 * p3 ^ a3
    have hM7_pos : 0 < M7 := mul_pos hM6_pos (pow_pos hp3_p.pos _)
    have hU7_ge : 11859625473289 ≤ U7 := by
      calc 11859625473289 = 117422034389 * 101 := by norm_num
        _ ≤ U6 * p3 ^ a3 := Nat.mul_le_mul hU6_ge hp3_pow_ge
    have hndvd_M7 : ¬ p4 ∣ M7 :=
      prime_not_dvd_mul hp4_p (hndvd_M6 hp4_p (by omega)) (prime_not_dvd_pow_of_lt hp4_p hp3_p (by omega))
    have hcov_n := cover_mul_prime_pow hM7_pos (by omega : 2 ≤ p4) ha4 (by decide : 1 ≤ 19)
      hndvd_M7 (by omega : 19 + p4 * 19 ≤ U7 + 1) hcov_M7
    set U8 := U7 * p4 ^ a4
    have hU8_eq : 670761 * U8 = 591371 * n := by
      have h1 : 670761 * U3 = 591371 * M3 := by
        rw [hM3_eq]; dsimp only [U3, U1, M1]; ring
      calc 670761 * U8
          = (670761 * U3) * (23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
              dsimp only [U8, U7, U6, U5, U4]; ring
        _ = (591371 * M3) * (23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by rw [h1]
        _ = 591371 * n := by dsimp only [M3]; rw [hn_eq]; ring
    have hΔ_le_U8 : Δ ≤ U8 := by
      have hmul : 670761 * Δ ≤ 670761 * U8 := by
        calc 670761 * Δ ≤ (51 * 591371) * Δ := Nat.mul_le_mul_right Δ (by norm_num)
          _ = 591371 * (51 * Δ) := by ring
          _ ≤ 591371 * n := Nat.mul_le_mul_left 591371 (le_of_lt h51Δ)
          _ = 670761 * U8 := hU8_eq.symm
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
    have hM7p4 : M7 * p4 ^ a4 = n := by
      dsimp only [M7, M6, M5, M4, M3]; rw [hn_eq]
    obtain ⟨T, hTsub, hTsum⟩ := hcov_n Δ hge19 hΔ_le_U8
    rw [hM7p4] at hTsub
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rwa [hS_eq]) hTsub (by rwa [hS_eq]))
  have h3_dvd_Δ : 3 ∣ Δ := by
    have h3_S : 3 ∣ S := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨61, by norm_num⟩ _) _) _) _) _) _
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self 3 (by omega)) _) _) _) _) _) _) _
    exact Nat.dvd_sub h3_S (dvd_mul_of_dvd_right h3_n 2)
  have h2_dvd_Δ : 2 ∣ Δ := by
    have h2_S : 2 ∣ S := by
      by_contra h2nd
      have hnd_fac : ∀ {a b : ℕ}, ¬ 2 ∣ a * b → ¬ 2 ∣ a ∧ ¬ 2 ∣ b := fun h =>
        ⟨fun ha => h (dvd_mul_of_dvd_left ha _), fun hb => h (dvd_mul_of_dvd_right hb _)⟩
      rw [hsig_eq] at h2nd
      have hnd_p4 := (hnd_fac h2nd).2
      have hnd_r3 := (hnd_fac h2nd).1
      have hnd_p3 := (hnd_fac hnd_r3).2
      have hnd_r2 := (hnd_fac hnd_r3).1
      have hnd_p2 := (hnd_fac hnd_r2).2
      have hnd_r1 := (hnd_fac hnd_r2).1
      have hnd_p1 := (hnd_fac hnd_r1).2
      have hnd_23 := (hnd_fac (hnd_fac hnd_r1).1).2
      have he23_ge2 : 2 ≤ e23 :=
        two_le_of_pos_even he23 (even_exp_of_not_two_dvd (by decide : Odd 23) hnd_23)
      have ha1_ge2 : 2 ≤ a1 := two_le_of_pos_even ha1 (even_exp_of_not_two_dvd ho1 hnd_p1)
      have ha2_ge2 : 2 ≤ a2 := two_le_of_pos_even ha2 (even_exp_of_not_two_dvd ho2 hnd_p2)
      have ha3_ge2 : 2 ≤ a3 := two_le_of_pos_even ha3 (even_exp_of_not_two_dvd ho3 hnd_p3)
      have ha4_ge2 : 2 ≤ a4 := two_le_of_pos_even ha4 (even_exp_of_not_two_dvd ho4 hnd_p4)
      have h23sq : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_ge2
      have hp1sq : 89 ^ 2 ≤ p1 ^ a1 :=
        le_trans (Nat.pow_le_pow_left hp1_89 2) (Nat.pow_le_pow_right (by omega) ha1_ge2)
      have hp2sq : 97 ^ 2 ≤ p2 ^ a2 :=
        le_trans (Nat.pow_le_pow_left hp2_97 2) (Nat.pow_le_pow_right (by omega) ha2_ge2)
      have hp3sq : 101 ^ 2 ≤ p3 ^ a3 :=
        le_trans (Nat.pow_le_pow_left hp3_101 2) (Nat.pow_le_pow_right (by omega) ha3_ge2)
      have hp4sq : 103 ^ 2 ≤ p4 ^ a4 :=
        le_trans (Nat.pow_le_pow_left hp4_103 2) (Nat.pow_le_pow_right (by omega) ha4_ge2)
      have hprod : 670761 * 23 ^ 2 * 89 ^ 2 * 97 ^ 2 * 101 ^ 2 * 103 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul hM3_ge h23sq) hp1sq) hp2sq) hp3sq) hp4sq
      have hbig : LIMIT ≤ 670761 * 23 ^ 2 * 89 ^ 2 * 97 ^ 2 * 101 ^ 2 * 103 ^ 2 := by
        norm_num [LIMIT]
      exact not_le_of_gt hn_lt (le_trans hbig hprod)
    exact Nat.dvd_sub h2_S ⟨n, rfl⟩
  have h670_dvd_n : 670761 ∣ n := by
    rw [hn_eq, hM3_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 670761) _) _) _) _) _) _) _
  have hsub_670 : (670761 : ℕ).properDivisors ⊆ n.properDivisors :=
    properDivisors_subset_of_dvd hn_pos h670_dvd_n
  have hnot_7_14 : ¬ (7 ≤ Δ ∧ Δ ≤ 14) := fun ⟨hlo, hhi⟩ => by
    obtain ⟨T, hT, hTsum⟩ := cover_670761_7_14 Δ hlo hhi
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rwa [hS_eq])
      (Finset.Subset.trans hT hsub_670) (by rwa [hS_eq]))
  rcases h2_dvd_Δ with ⟨k2, hk2⟩
  rcases h3_dvd_Δ with ⟨k3, hk3⟩
  omega

/- ### Part 4: AM-GM pruning and kernel-certified elimination for Delta in {6, 18} -/

private def M4A : ℕ := 1313945003007
private def S4A : ℕ := 2591271289200
private def M4B : ℕ := 107992521
private def S4B : ℕ := 212572800

private lemma amgm3_def_kill {M S M_lo S_lo B q1 aq1 q2 aq2 q3 aq3 : ℕ}
    (hB : 1 ≤ B) (hMlo : 0 < M_lo)
    (ha1 : 1 ≤ aq1) (ha2 : 1 ≤ aq2) (ha3 : 1 ≤ aq3)
    (hratio : S_lo * M ≤ S * M_lo)
    (hP : q1 * q2 * q3 ≤ B ^ 3)
    (hconst : 2 * M_lo * B ^ 2 ≤ S_lo * (B ^ 2 + 3 * B + 3))
    (hdef : S * sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3 <
      2 * (M * q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3)) : False := by
  set P := q1 * q2 * q3
  have hsum2 : 3 * P ≤ B * (q1 * q2 + q1 * q3 + q2 * q3) := by
    apply nat_le_of_pow_three_le
    have ham := amgm3 (q1 * q2) (q1 * q3) (q2 * q3)
    have hprod_eq : 27 * (q1 * q2) * (q1 * q3) * (q2 * q3) = 27 * P ^ 2 := by dsimp only [P]; ring
    rw [hprod_eq] at ham
    calc (3 * P) ^ 3 = 27 * P ^ 2 * P := by ring
      _ ≤ 27 * P ^ 2 * B ^ 3 := Nat.mul_le_mul_left _ hP
      _ = B ^ 3 * (27 * P ^ 2) := by ring
      _ ≤ B ^ 3 * (q1 * q2 + q1 * q3 + q2 * q3) ^ 3 := Nat.mul_le_mul_left _ ham
      _ = (B * (q1 * q2 + q1 * q3 + q2 * q3)) ^ 3 := by ring
  have hsum1 : 3 * P ≤ B ^ 2 * (q1 + q2 + q3) := by
    apply nat_le_of_pow_three_le
    have ham := amgm3 q1 q2 q3
    have hprod_eq : 27 * q1 * q2 * q3 = 27 * P := by dsimp only [P]; ring
    rw [hprod_eq] at ham
    have hP2_le : P ^ 2 ≤ (B ^ 3) ^ 2 := Nat.pow_le_pow_left hP 2
    calc (3 * P) ^ 3 = 27 * P * P ^ 2 := by ring
      _ ≤ 27 * P * (B ^ 3) ^ 2 := Nat.mul_le_mul_left _ hP2_le
      _ = (B ^ 2) ^ 3 * (27 * P) := by ring
      _ ≤ (B ^ 2) ^ 3 * (q1 + q2 + q3) ^ 3 := Nat.mul_le_mul_left _ ham
      _ = (B ^ 2 * (q1 + q2 + q3)) ^ 3 := by ring
  have hlin : (B ^ 2 + 3 * B + 3) * P ≤ B ^ 2 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    have hexp : B ^ 2 * ((q1 + 1) * (q2 + 1) * (q3 + 1)) =
        B ^ 2 * P + B * (B * (q1 * q2 + q1 * q3 + q2 * q3)) + B ^ 2 * (q1 + q2 + q3) + B ^ 2 := by
      dsimp only [P]; ring
    have h2' : B * (3 * P) ≤ B * (B * (q1 * q2 + q1 * q3 + q2 * q3)) := Nat.mul_le_mul_left B hsum2
    have hL : (B ^ 2 + 3 * B + 3) * P = B ^ 2 * P + B * (3 * P) + 3 * P := by ring
    omega
  have hpow1 : q1 ^ (aq1 - 1) * q1 = q1 ^ aq1 := by rw [← pow_succ, Nat.sub_add_cancel ha1]
  have hpow2 : q2 ^ (aq2 - 1) * q2 = q2 ^ aq2 := by rw [← pow_succ, Nat.sub_add_cancel ha2]
  have hpow3 : q3 ^ (aq3 - 1) * q3 = q3 ^ aq3 := by rw [← pow_succ, Nat.sub_add_cancel ha3]
  have hsig_lift : (B ^ 2 + 3 * B + 3) * (q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3) ≤
      B ^ 2 * (sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3) := by
    have hmul := Nat.mul_le_mul_left (q1 ^ (aq1 - 1) * q2 ^ (aq2 - 1) * q3 ^ (aq3 - 1)) hlin
    have hs1 := sigmaPE_ge_mul_succ (p := q1) (e := aq1) ha1
    have hs2 := sigmaPE_ge_mul_succ (p := q2) (e := aq2) ha2
    have hs3 := sigmaPE_ge_mul_succ (p := q3) (e := aq3) ha3
    calc (B ^ 2 + 3 * B + 3) * (q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3)
        = (B ^ 2 + 3 * B + 3) * ((q1 ^ (aq1 - 1) * q1) * (q2 ^ (aq2 - 1) * q2) * (q3 ^ (aq3 - 1) * q3)) := by
            rw [hpow1, hpow2, hpow3]
      _ = q1 ^ (aq1 - 1) * q2 ^ (aq2 - 1) * q3 ^ (aq3 - 1) * ((B ^ 2 + 3 * B + 3) * P) := by
            dsimp only [P]; ring
      _ ≤ q1 ^ (aq1 - 1) * q2 ^ (aq2 - 1) * q3 ^ (aq3 - 1) * (B ^ 2 * ((q1 + 1) * (q2 + 1) * (q3 + 1))) := hmul
      _ = B ^ 2 * ((q1 ^ (aq1 - 1) * (q1 + 1)) * (q2 ^ (aq2 - 1) * (q2 + 1)) * (q3 ^ (aq3 - 1) * (q3 + 1))) := by ring
      _ ≤ B ^ 2 * (sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3)
  have hge : 2 * (M * q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3) * (M_lo * B ^ 2) ≤
      (S * sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3) * (M_lo * B ^ 2) := by
    calc 2 * (M * q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3) * (M_lo * B ^ 2)
        = (2 * M_lo * B ^ 2) * (M * (q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3)) := by ring
      _ ≤ (S_lo * (B ^ 2 + 3 * B + 3)) * (M * (q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3)) :=
          Nat.mul_le_mul_right _ hconst
      _ = (S_lo * M) * ((B ^ 2 + 3 * B + 3) * (q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3)) := by ring
      _ ≤ (S * M_lo) * (B ^ 2 * (sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3)) :=
          Nat.mul_le_mul hratio hsig_lift
      _ = (S * sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3) * (M_lo * B ^ 2) := by ring
  have hlt : (S * sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE q3 aq3) * (M_lo * B ^ 2) <
      2 * (M * q1 ^ aq1 * q2 ^ aq2 * q3 ^ aq3) * (M_lo * B ^ 2) :=
    Nat.mul_lt_mul_of_pos_right hdef (mul_pos hMlo (pow_pos (by omega) 2))
  exact not_le_of_gt hlt hge

private lemma M4_ratio_mono {e3 e7 e23 e3' e7' e23' : ℕ}
    (h3 : e3 ≤ e3') (h7 : e7 ≤ e7') (h23 : e23 ≤ e23') :
    (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) * (3 ^ e3' * 7 ^ e7' * 169 * 23 ^ e23') ≤
    (sigmaPE 3 e3' * sigmaPE 7 e7' * 183 * sigmaPE 23 e23') * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23) := by
  have hr3 := sigmaPE_ratio_mono (p := 3) h3
  have hr7 := sigmaPE_ratio_mono (p := 7) h7
  have hr23 := sigmaPE_ratio_mono (p := 23) h23
  calc (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) * (3 ^ e3' * 7 ^ e7' * 169 * 23 ^ e23')
      = (183 * 169) * ((sigmaPE 3 e3 * 3 ^ e3') * (sigmaPE 7 e7 * 7 ^ e7') * (sigmaPE 23 e23 * 23 ^ e23')) := by ring
    _ ≤ (183 * 169) * ((sigmaPE 3 e3' * 3 ^ e3) * (sigmaPE 7 e7' * 7 ^ e7) * (sigmaPE 23 e23' * 23 ^ e23)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hr3 hr7) hr23)
    _ = (sigmaPE 3 e3' * sigmaPE 7 e7' * 183 * sigmaPE 23 e23') * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23) := by ring

private lemma not_nine_dvd_S4_kill
    {e3 e7 e23 p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he23 : 1 ≤ e23)
    (hp4_103 : 103 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hdef7 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (h7_ndS4 : ¬ 7 ∣ sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23)
    (h9_ndS4 : ¬ 9 ∣ sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) : False := by
  have h3_nd7 : ¬ 3 ∣ sigmaPE 7 e7 := fun ⟨k, hk⟩ => h9_ndS4 ⟨sigmaPE 3 e3 * k * 61 * sigmaPE 23 e23, by rw [hk]; ring⟩
  have h3_nd23 : ¬ 3 ∣ sigmaPE 23 e23 := fun ⟨k, hk⟩ => h9_ndS4 ⟨sigmaPE 3 e3 * sigmaPE 7 e7 * 61 * k, by rw [hk]; ring⟩
  have h7_nd23 : ¬ 7 ∣ sigmaPE 23 e23 := fun h => h7_ndS4 (dvd_mul_of_dvd_right h _)
  have he7_ge3 : 3 ≤ e7 := by
    by_contra hlt; push Not at hlt
    have h2 : e7 = 2 := by omega
    subst h2; exact h3_nd7 (by norm_num [sigmaPE])
  have he23_ev : e23 % 2 = 0 := even_exp_of_not_three_dvd_mod2 (by decide) h3_nd23
  have he23_ge4 : 4 ≤ e23 := by
    by_contra hlt; push Not at hlt
    have h2 : e23 = 2 := by omega
    subst h2; exact h7_nd23 (by norm_num [sigmaPE])
  set M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
  set S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
  have hM4A_le : M4A ≤ M4 := by
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    have h7p : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7_ge3
    have h23p : 23 ^ 4 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_ge4
    calc M4A = 3 ^ 4 * 7 ^ 3 * 169 * 23 ^ 4 := by norm_num [M4A]
      _ ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
  have hratio : S4A * M4 ≤ S4 * M4A := by
    have hr := M4_ratio_mono he3 he7_ge3 he23_ge4
    have hS4A : sigmaPE 3 4 * sigmaPE 7 3 * 183 * sigmaPE 23 4 = S4A := by norm_num [sigmaPE, S4A]
    have hM4A : 3 ^ 4 * 7 ^ 3 * 169 * 23 ^ 4 = M4A := by norm_num [M4A]
    rwa [hS4A, hM4A] at hr
  have hP_le : p1 * p2 * p3 ≤ 195 ^ 3 := by
    by_contra hgt; push Not at hgt
    have hp1' : p1 ≤ p1 ^ a1 := Nat.le_self_pow (by omega) p1
    have hp2' : p2 ≤ p2 ^ a2 := Nat.le_self_pow (by omega) p2
    have hp3' : p3 ≤ p3 ^ a3 := Nat.le_self_pow (by omega) p3
    have hp4' : 103 ≤ p4 ^ a4 := le_trans hp4_103 (Nat.le_self_pow (by omega) p4)
    have hprod : M4A * 195 ^ 3 * 103 ≤ M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc M4A * 195 ^ 3 * 103 ≤ M4 * (p1 * p2 * p3) * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul hM4A_le (le_of_lt hgt)) hp4'
        _ ≤ M4 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M4 (Nat.mul_le_mul (Nat.mul_le_mul hp1' hp2') hp3'))
        _ = M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hbig : LIMIT ≤ M4A * 195 ^ 3 * 103 := by norm_num [LIMIT, M4A]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  exact amgm3_def_kill (B := 195) (by norm_num) (by norm_num [M4A]) ha1 ha2 ha3 hratio hP_le
    (by norm_num [M4A, S4A]) hdef7

private lemma two_sq_kill
    {M4 S4 q1 aq1 q2 aq2 r1 ar1 r2 ar2 : ℕ}
    (hr12 : r1 < r2)
    (haq1 : 2 ≤ aq1) (haq2 : 2 ≤ aq2) (har1 : 1 ≤ ar1) (har2 : 1 ≤ ar2)
    (hM4B_le : M4B ≤ M4) (hratio : S4B * M4 ≤ S4 * M4B)
    (hn_lt : M4 * q1 ^ aq1 * q2 ^ aq2 * r1 ^ ar1 * r2 ^ ar2 < LIMIT)
    (hdef : S4 * sigmaPE q1 aq1 * sigmaPE q2 aq2 * sigmaPE r1 ar1 <
      2 * (M4 * q1 ^ aq1 * q2 ^ aq2 * r1 ^ ar1)) : False := by
  have hP_le : q1 * q2 * r1 ≤ 145 ^ 3 := by
    have hq1 : q1 ^ 2 ≤ q1 ^ aq1 := by
      rcases Nat.eq_zero_or_pos q1 with rfl | hpos
      · simp
      · exact Nat.pow_le_pow_right hpos haq1
    have hq2 : q2 ^ 2 ≤ q2 ^ aq2 := by
      rcases Nat.eq_zero_or_pos q2 with rfl | hpos
      · simp
      · exact Nat.pow_le_pow_right hpos haq2
    have hr1' : r1 ≤ r1 ^ ar1 := Nat.le_self_pow (by omega) r1
    have hr2' : r1 ≤ r2 ^ ar2 := le_trans (by omega : r1 ≤ r2) (Nat.le_self_pow (by omega) r2)
    have hsq : M4B * (q1 * q2 * r1) ^ 2 < M4B * (145 ^ 3) ^ 2 := by
      have h1 : M4B * (q1 * q2 * r1) ^ 2 ≤ M4 * q1 ^ aq1 * q2 ^ aq2 * r1 ^ ar1 * r2 ^ ar2 := by
        calc M4B * (q1 * q2 * r1) ^ 2
            = M4B * q1 ^ 2 * q2 ^ 2 * r1 * r1 := by ring
          _ ≤ M4 * q1 ^ aq1 * q2 ^ aq2 * r1 ^ ar1 * r2 ^ ar2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM4B_le hq1) hq2) hr1') hr2'
      have hbig : LIMIT ≤ M4B * (145 ^ 3) ^ 2 := by norm_num [LIMIT, M4B]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hn_lt hbig)
    exact nat_le_of_sq_le (le_of_lt (Nat.lt_of_mul_lt_mul_left hsq))
  exact amgm3_def_kill (B := 145) (by norm_num) (by norm_num [M4B]) (by omega) (by omega) har1
    hratio hP_le (by norm_num [M4B, S4B]) hdef

private lemma cube_kill
    {M4 S4 q aq r1 ar1 r2 ar2 r3 ar3 : ℕ}
    (hq_89 : 89 ≤ q) (hr12 : r1 < r2) (hr23 : r2 < r3)
    (haq : 3 ≤ aq) (har1 : 1 ≤ ar1) (har2 : 1 ≤ ar2) (har3 : 1 ≤ ar3)
    (hM4B_le : M4B ≤ M4) (hratio : S4B * M4 ≤ S4 * M4B)
    (hn_lt : M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 < LIMIT)
    (hdef : S4 * sigmaPE q aq * sigmaPE r1 ar1 * sigmaPE r2 ar2 <
      2 * (M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2)) : False := by
  have hr1_le : r1 ≤ 235 := by
    by_contra hgt; push Not at hgt
    have hq3 : 89 ^ 3 ≤ q ^ aq :=
      le_trans (Nat.pow_le_pow_left hq_89 3) (Nat.pow_le_pow_right (by omega) haq)
    have h1 : 236 ≤ r1 ^ ar1 := le_trans hgt (Nat.le_self_pow (by omega) r1)
    have h2 : 236 ≤ r2 ^ ar2 := le_trans (by omega : 236 ≤ r2) (Nat.le_self_pow (by omega) r2)
    have h3 : 236 ≤ r3 ^ ar3 := le_trans (by omega : 236 ≤ r3) (Nat.le_self_pow (by omega) r3)
    have hprod : M4B * 89 ^ 3 * 236 * 236 * 236 ≤ M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM4B_le hq3) h1) h2) h3
    have hbig : LIMIT ≤ M4B * 89 ^ 3 * 236 * 236 * 236 := by norm_num [LIMIT, M4B]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hP_le : q * r1 * r2 ≤ 171 ^ 3 := by
    have hq3 : q ^ 3 ≤ q ^ aq := Nat.pow_le_pow_right (by omega) haq
    have hr1' : r1 ≤ r1 ^ ar1 := Nat.le_self_pow (by omega) r1
    have hr2' : r2 ≤ r2 ^ ar2 := Nat.le_self_pow (by omega) r2
    have hr3' : r2 ≤ r3 ^ ar3 := le_trans (by omega : r2 ≤ r3) (Nat.le_self_pow (by omega) r3)
    have hsq : (M4B * 89) * (q * r1 * r2) ^ 2 < (M4B * 89) * (171 ^ 3) ^ 2 := by
      have h1 : 89 * (q * r1 * r2) ^ 2 ≤ 235 * (q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3) := by
        calc 89 * (q * r1 * r2) ^ 2
            ≤ q * (q * r1 * r2) ^ 2 := Nat.mul_le_mul_right _ hq_89
          _ = r1 * (q ^ 3 * r1 * r2 * r2) := by ring
          _ ≤ 235 * (q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3) :=
              Nat.mul_le_mul hr1_le
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq3 hr1') hr2') hr3')
      have h2 : (M4B * 89) * (q * r1 * r2) ^ 2 ≤
          235 * (M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3) := by
        calc (M4B * 89) * (q * r1 * r2) ^ 2
            = M4B * (89 * (q * r1 * r2) ^ 2) := by ring
          _ ≤ M4 * (235 * (q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3)) := Nat.mul_le_mul hM4B_le h1
          _ = 235 * (M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3) := by ring
      have h3 : 235 * (M4 * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3) < 235 * LIMIT :=
        Nat.mul_lt_mul_of_pos_left hn_lt (by norm_num)
      have hbig : 235 * LIMIT ≤ (M4B * 89) * (171 ^ 3) ^ 2 := by norm_num [LIMIT, M4B]
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le h3 hbig)
    exact nat_le_of_sq_le (le_of_lt (Nat.lt_of_mul_lt_mul_left hsq))
  exact amgm3_def_kill (B := 171) (by norm_num) (by norm_num [M4B]) (by omega) har1 har2
    hratio hP_le (by norm_num [M4B, S4B]) hdef

private def okCandV2 (x : ℕ) : Bool :=
  x % 6 == 1 &&
  x % 5 != 0 && x % 7 != 0 && x % 11 != 0 && x % 13 != 0 &&
  x % 17 != 0 && x % 19 != 0 && x % 23 != 0 && x % 29 != 0 && x % 31 != 0 &&
  (x + 1) % 7 != 0 && (x + 1) % 13 != 0 && (x + 1) % 23 != 0

private def okCandQ2 (q : ℕ) : Bool :=
  let s := q * q + q + 1
  q % 6 == 5 &&
  q % 5 != 0 && q % 7 != 0 && q % 11 != 0 && q % 13 != 0 &&
  q % 17 != 0 && q % 19 != 0 && q % 23 != 0 && q % 29 != 0 && q % 31 != 0 &&
  s % 7 != 0 && s % 13 != 0 && s % 23 != 0

private def align6_1 (x : ℕ) : ℕ :=
  let r := x % 6
  if r ≤ 1 then x + (1 - r) else x + (7 - r)

private lemma align6_1_spec {x p : ℕ} (hxp : x ≤ p) (hp6 : p % 6 = 1) :
    align6_1 x ≤ p ∧ align6_1 x % 6 = 1 := by
  unfold align6_1
  dsimp only
  split_ifs <;> omega

private def checkP3Loop (M6 S6 p3hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p3 =>
    if p3hi < p3 then true
    else
      let ok :=
        if !okCandV2 p3 then true
        else
          let M7 := M6 * p3
          let S7 := S6 * (p3 + 1)
          if 2 * M7 ≤ S7 then true
          else
            let D7 := 2 * M7 - S7
            if S7 ≤ D7 * (p3 + 6) + 17 then true
            else (S7 - 18) % D7 != 0
      ok && checkP3Loop M6 S6 p3hi fuel (p3 + 6)

private def checkP2Loop (M5 S5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if LIMIT ≤ M5 * p2 * (p2 + 6) * (p2 + 12) then true
    else if S5 * (p2 + 1) * (p2 + 7) * (p2 + 13) ≤ 2 * M5 * p2 * (p2 + 6) * (p2 + 12) then true
    else
      let ok :=
        if !okCandV2 p2 then true
        else
          let M6 := M5 * p2
          let S6 := S5 * (p2 + 1)
          if 2 * M6 ≤ S6 then true
          else
            let D6 := 2 * M6 - S6
            let lo := align6_1 (max (p2 + 6) (S6 / D6 + 1))
            let p3hi := min (Nat.sqrt (LIMIT / M6)) ((2 * S6) / D6 + 6)
            let guard :=
              LIMIT ≤ M6 * (p3hi + 1) * (p3hi + 7) ||
              S6 * (p3hi + 2) * (p3hi + 8) ≤ 2 * M6 * (p3hi + 1) * (p3hi + 7)
            guard && checkP3Loop M6 S6 p3hi 900 lo
      ok && checkP2Loop M5 S5 fuel (p2 + 6)

private def checkA1Loop (M4 S4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p1 =>
    if LIMIT ≤ M4 * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) then true
    else if S4 * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) ≤
      2 * M4 * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) then true
    else
      let ok :=
        if !okCandV2 p1 then true
        else
          let M5 := M4 * p1
          let S5 := S4 * (p1 + 1)
          if 2 * M5 ≤ S5 then true
          else checkP2Loop M5 S5 190 (p1 + 6)
      ok && checkA1Loop M4 S4 fuel (p1 + 6)

private def checkOneSqLoop (M4 S4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    let Mq := M4 * q * q
    if LIMIT ≤ Mq * 109 * 115 * 121 then true
    else
      let ok :=
        if !okCandQ2 q then true
        else
          let Sq := S4 * (q * q + q + 1)
          if 2 * Mq ≤ Sq then true
          else checkP2Loop Mq Sq 190 109
      ok && checkOneSqLoop M4 S4 fuel (q + 6)

private def checkPrefixA1 (e3 : ℕ) : Bool :=
  (List.range' 2 7).all fun e7 =>
    (List.range' 1 5).all fun e23 =>
      let M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
      let S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
      if LIMIT ≤ M4 * 89 * 97 * 101 * 103 then true
      else if 2 * M4 ≤ S4 then true
      else if S4 % 7 == 0 || S4 % 13 == 0 || S4 % 23 == 0 then true
      else if S4 % 9 != 0 || S4 % 27 == 0 then true
      else checkA1Loop M4 S4 60 109

private def checkPrefixSq (e3 : ℕ) : Bool :=
  (List.range' 2 7).all fun e7 =>
    (List.range' 1 5).all fun e23 =>
      let M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
      let S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
      if LIMIT ≤ M4 * 89 * 97 * 101 * 103 then true
      else if 2 * M4 ≤ S4 then true
      else if S4 % 7 == 0 || S4 % 13 == 0 || S4 % 23 == 0 then true
      else if S4 % 9 != 0 || S4 % 27 == 0 then true
      else checkOneSqLoop M4 S4 420 89

private lemma ok_a1_e4 : checkPrefixA1 4 = true := by decide +kernel
private lemma ok_sq_e4 : checkPrefixSq 4 = true := by decide +kernel
private lemma ok_a1_e6 : checkPrefixA1 6 = true := by decide +kernel
private lemma ok_a1_e7 : checkPrefixA1 7 = true := by decide +kernel
private lemma ok_a1_rest : ([5, 8, 9, 10, 11, 12, 13, 14, 15, 16]).all checkPrefixA1 = true := by
  decide +kernel
private lemma ok_sq_rest : (List.range' 5 12).all checkPrefixSq = true := by decide +kernel

private lemma checkPrefixA1_all {e3 : ℕ} (h4 : 4 ≤ e3) (h16 : e3 ≤ 16) :
    checkPrefixA1 e3 = true := by
  by_cases hc4 : e3 = 4
  · subst hc4; exact ok_a1_e4
  · by_cases hc6 : e3 = 6
    · subst hc6; exact ok_a1_e6
    · by_cases hc7 : e3 = 7
      · subst hc7; exact ok_a1_e7
      · have hmem : e3 ∈ ([5, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        exact List.all_eq_true.mp ok_a1_rest e3 hmem

private lemma mem_range'_of_le : ∀ {s n x : ℕ}, s ≤ x → x < s + n → x ∈ List.range' s n
  | _, 0, _, h1, h2 => by omega
  | s, n + 1, x, h1, h2 => by
    simp only [List.range', List.mem_cons]
    by_cases hx : x = s
    · exact Or.inl hx
    · exact Or.inr (mem_range'_of_le (by omega) (by omega))

private lemma checkPrefixSq_all {e3 : ℕ} (h4 : 4 ≤ e3) (h16 : e3 ≤ 16) :
    checkPrefixSq e3 = true := by
  by_cases hc4 : e3 = 4
  · subst hc4; exact ok_sq_e4
  · have hmem : e3 ∈ List.range' 5 12 := mem_range'_of_le (by omega) (by omega)
    exact List.all_eq_true.mp ok_sq_rest e3 hmem

private lemma p3_abundancy_stop_a1 {M6 S6 lo p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p3 : lo ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S6 * (lo + 1) * (lo + 7) ≤ 2 * M6 * lo * (lo + 6)) :
    S6 * (p3 + 1) * (p4 + 1) ≤ 2 * M6 * p3 * p4 := by
  have h1 : (p3 + 1) * lo ≤ p3 * (lo + 1) := succ_mul_le_of_le hlo_p3
  have h2 : (p4 + 1) * (lo + 6) ≤ p4 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h12 : (p3 + 1) * (p4 + 1) * (lo * (lo + 6)) ≤ p3 * p4 * ((lo + 1) * (lo + 7)) := by
    calc (p3 + 1) * (p4 + 1) * (lo * (lo + 6))
        = ((p3 + 1) * lo) * ((p4 + 1) * (lo + 6)) := by ring
      _ ≤ (p3 * (lo + 1)) * (p4 * (lo + 7)) := Nat.mul_le_mul h1 h2
      _ = p3 * p4 * ((lo + 1) * (lo + 7)) := by ring
  have hmul : (S6 * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6)) ≤
      (2 * M6 * p3 * p4) * (lo * (lo + 6)) := by
    calc (S6 * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6))
        = S6 * ((p3 + 1) * (p4 + 1) * (lo * (lo + 6))) := by ring
      _ ≤ S6 * (p3 * p4 * ((lo + 1) * (lo + 7))) := Nat.mul_le_mul_left S6 h12
      _ = (S6 * (lo + 1) * (lo + 7)) * (p3 * p4) := by ring
      _ ≤ (2 * M6 * lo * (lo + 6)) * (p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M6 * p3 * p4) * (lo * (lo + 6)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (by omega) (by omega))

private lemma p2_abundancy_stop_a1 {M5 S5 lo p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p2 : lo ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S5 * (lo + 1) * (lo + 7) * (lo + 13) ≤ 2 * M5 * lo * (lo + 6) * (lo + 12)) :
    S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M5 * p2 * p3 * p4 := by
  have h1 : (p2 + 1) * lo ≤ p2 * (lo + 1) := succ_mul_le_of_le hlo_p2
  have h2 : (p3 + 1) * (lo + 6) ≤ p3 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h3 : (p4 + 1) * (lo + 12) ≤ p4 * (lo + 13) := succ_mul_le_of_le (by omega)
  have h123 : (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12)) ≤
      p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13)) := by
    calc (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12))
        = ((p2 + 1) * lo) * ((p3 + 1) * (lo + 6)) * ((p4 + 1) * (lo + 12)) := by ring
      _ ≤ (p2 * (lo + 1)) * (p3 * (lo + 7)) * (p4 * (lo + 13)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13)) := by ring
  have hmul : (S5 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12)) ≤
      (2 * M5 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12)) := by
    calc (S5 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12))
        = S5 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12))) := by ring
      _ ≤ S5 * (p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13))) := Nat.mul_le_mul_left S5 h123
      _ = (S5 * (lo + 1) * (lo + 7) * (lo + 13)) * (p2 * p3 * p4) := by ring
      _ ≤ (2 * M5 * lo * (lo + 6) * (lo + 12)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M5 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (mul_pos (by omega) (by omega)) (by omega))

private lemma p1_abundancy_stop_a1 {M4 S4 lo p1 p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p1 : lo ≤ p1) (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S4 * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19) ≤
      2 * M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) :
    S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M4 * p1 * p2 * p3 * p4 := by
  have h1 : (p1 + 1) * lo ≤ p1 * (lo + 1) := succ_mul_le_of_le hlo_p1
  have h2 : (p2 + 1) * (lo + 6) ≤ p2 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h3 : (p3 + 1) * (lo + 12) ≤ p3 * (lo + 13) := succ_mul_le_of_le (by omega)
  have h4 : (p4 + 1) * (lo + 18) ≤ p4 * (lo + 19) := succ_mul_le_of_le (by omega)
  have h1234 : (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) ≤
      p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) := by
    calc (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18))
        = ((p1 + 1) * lo) * ((p2 + 1) * (lo + 6)) * ((p3 + 1) * (lo + 12)) * ((p4 + 1) * (lo + 18)) := by ring
      _ ≤ (p1 * (lo + 1)) * (p2 * (lo + 7)) * (p3 * (lo + 13)) * (p4 * (lo + 19)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) := by ring
  have hmul : (S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) ≤
      (2 * M4 * p1 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
    calc (S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12) * (lo + 18))
        = S4 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18))) := by ring
      _ ≤ S4 * (p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19))) :=
          Nat.mul_le_mul_left S4 h1234
      _ = (S4 * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) * (p1 * p2 * p3 * p4) := by ring
      _ ≤ (2 * M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) * (p1 * p2 * p3 * p4) :=
          Nat.mul_le_mul_right _ hstop
      _ = (2 * M4 * p1 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega))

private lemma okCandV2_of_prime {p : ℕ} (hp : p.Prime) (hp89 : 89 ≤ p) (hm6 : p % 6 = 1)
    (h7 : (p + 1) % 7 ≠ 0) (h13 : (p + 1) % 13 ≠ 0) (h23 : (p + 1) % 23 ≠ 0) :
    okCandV2 p = true := by
  unfold okCandV2
  have hq : ∀ q, 1 < q → q < p → (p % q != 0) = true := fun q h1 h2 =>
    bne_iff_ne.mpr (prime_mod_ne_zero_of_lt hp h1 h2)
  simp only [hm6, beq_self_eq_true, hq 5 (by decide) (by omega), hq 7 (by decide) (by omega),
    hq 11 (by decide) (by omega), hq 13 (by decide) (by omega), hq 17 (by decide) (by omega),
    hq 19 (by decide) (by omega), hq 23 (by decide) (by omega), hq 29 (by decide) (by omega),
    hq 31 (by decide) (by omega), bne_iff_ne.mpr h7, bne_iff_ne.mpr h13, bne_iff_ne.mpr h23,
    Bool.and_self]

private lemma okCandQ2_of_prime {q : ℕ} (hq_p : q.Prime) (hq89 : 89 ≤ q) (hm6 : q % 6 = 5)
    (h7 : (q * q + q + 1) % 7 ≠ 0) (h13 : (q * q + q + 1) % 13 ≠ 0)
    (h23 : (q * q + q + 1) % 23 ≠ 0) :
    okCandQ2 q = true := by
  unfold okCandQ2
  dsimp only
  have hr : ∀ r, 1 < r → r < q → (q % r != 0) = true := fun r h1 h2 =>
    bne_iff_ne.mpr (prime_mod_ne_zero_of_lt hq_p h1 h2)
  simp only [hm6, beq_self_eq_true, hr 5 (by decide) (by omega), hr 7 (by decide) (by omega),
    hr 11 (by decide) (by omega), hr 13 (by decide) (by omega), hr 17 (by decide) (by omega),
    hr 19 (by decide) (by omega), hr 23 (by decide) (by omega), hr 29 (by decide) (by omega),
    hr 31 (by decide) (by omega), bne_iff_ne.mpr h7, bne_iff_ne.mpr h13, bne_iff_ne.mpr h23,
    Bool.and_self]

private lemma checkP3Loop_sound {M6 S6 p3 p4 p3hi : ℕ}
    (hp3_le_hi : p3 ≤ p3hi)
    (hp3_m6 : p3 % 6 = 1) (hp3_ok : okCandV2 p3 = true)
    (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S6 * (p3 + 1) < 2 * (M6 * p3))
    (hEq : S6 * (p3 + 1) * (p4 + 1) = 2 * (M6 * p3) * p4 + 18) :
    ∀ (fuel lo : ℕ), lo ≤ p3 → lo % 6 = 1 →
      checkP3Loop M6 S6 p3hi fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkP3Loop] at hok
  | fuel + 1, lo, hlo_le, hlo_m6, hok => by
    unfold checkP3Loop at hok
    have hnot_gt : ¬ (p3hi < lo) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p3
    · subst heq
      have hok1 := hok.1
      simp only [hp3_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hc1 : ¬ (2 * (M6 * lo) ≤ S6 * (lo + 1)) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      set M7 := M6 * lo
      set S7 := S6 * (lo + 1)
      set D7 := 2 * M7 - S7
      have hD7_eq : D7 * p4 + 18 = S7 := by
        have h1 : S7 * p4 + D7 * p4 = 2 * M7 * p4 := by
          rw [← add_mul]; congr 1; omega
        have h2 : S7 * p4 + S7 = 2 * M7 * p4 + 18 := by
          calc S7 * p4 + S7 = S7 * (p4 + 1) := by ring
            _ = 2 * M7 * p4 + 18 := hEq
        omega
      have hS7_gt : D7 * (lo + 6) + 17 < S7 := by
        have h1 : D7 * (lo + 6) ≤ D7 * p4 := Nat.mul_le_mul_left D7 hp34
        omega
      have hc2 : ¬ (S7 ≤ D7 * (lo + 6) + 17) := by omega
      simp only [hc2, ↓reduceIte, bne_iff_ne] at hok1
      exact hok1 (Nat.mod_eq_zero_of_dvd ⟨p4, by omega⟩)
    · exact checkP3Loop_sound hp3_le_hi hp3_m6 hp3_ok hp34 hS7_lt hEq
        fuel (lo + 6) (add6_le_of_lt_mod6 hlo_m6 hp3_m6 (by omega)) (by omega) hok.2

private lemma checkP2Loop_sound {M5 S5 p2 p3 p4 : ℕ}
    (hp2_m6 : p2 % 6 = 1) (hp3_m6 : p3 % 6 = 1)
    (hp2_ok : okCandV2 p2 = true) (hp3_ok : okCandV2 p3 = true)
    (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S5 * (p2 + 1) * (p3 + 1) < 2 * (M5 * p2 * p3))
    (hn_lt : M5 * p2 * p3 * p4 < LIMIT)
    (hEq : S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M5 * p2 * p3) * p4 + 18) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p2 → lo % 6 = 1 →
      checkP2Loop M5 S5 fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkP2Loop] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_m6, hok => by
    unfold checkP2Loop at hok
    have hnot_lim : ¬ (LIMIT ≤ M5 * lo * (lo + 6) * (lo + 12)) := by
      intro hlim
      have h1 : M5 * lo * (lo + 6) * (lo + 12) ≤ M5 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hlo_le) (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S5 * (lo + 1) * (lo + 7) * (lo + 13) ≤ 2 * M5 * lo * (lo + 6) * (lo + 12)) := by
      intro hstop
      have hab := p2_abundancy_stop_a1 hlo1 hlo_le hp23 hp34 hstop
      have hassoc : 2 * (M5 * p2 * p3) * p4 = 2 * M5 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc]
    simp only [hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p2
    · subst heq
      have hok1 := hok.1
      simp only [hp2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M6 := M5 * lo
      set S6 := S5 * (lo + 1)
      have hS6_lt : S6 < 2 * M6 := deficient_mul_left_a1 hS7_lt
      have hc1 : ¬ (2 * M6 ≤ S6) := by omega
      simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hok1
      set D6 := 2 * M6 - S6
      set p3lo := align6_1 (max (lo + 6) (S6 / D6 + 1))
      set p3hi := min (Nat.sqrt (LIMIT / M6)) ((2 * S6) / D6 + 6)
      have hp3_ge_div : S6 / D6 + 1 ≤ p3 := by
        have hSD : S6 < D6 * p3 := by
          have h1 : S6 * p3 + D6 * p3 = 2 * M6 * p3 := by rw [← add_mul]; congr 1; omega
          have h2 : S6 * p3 + S6 < 2 * M6 * p3 := by
            calc S6 * p3 + S6 = S6 * (p3 + 1) := by ring
              _ < 2 * (M6 * p3) := hS7_lt
              _ = 2 * M6 * p3 := by ring
          omega
        have hdiv : D6 * (S6 / D6) ≤ S6 := Nat.mul_div_le S6 D6
        have hlt : S6 / D6 < p3 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv hSD)
        omega
      have hlo_spec := align6_1_spec (max_le hp23 hp3_ge_div) hp3_m6
      have hp3_le_hi : p3 ≤ p3hi := by
        by_contra hgt; push Not at hgt
        have hg := hok1.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
        rcases hg with hlim' | hstop'
        · have h1 : M6 * (p3hi + 1) * (p3hi + 7) ≤ M6 * p3 * p4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left M6 hgt) (by omega)
          omega
        · have hab := p3_abundancy_stop_a1 (M6 := M6) (S6 := S6) (lo := p3hi + 1)
            (Nat.succ_pos p3hi) hgt hp34 (by simpa [show p3hi + 1 + 1 = p3hi + 2 by omega,
              show p3hi + 1 + 6 = p3hi + 7 by omega, show p3hi + 1 + 7 = p3hi + 8 by omega] using hstop')
          have hassoc : 2 * (M6 * p3) * p4 = 2 * M6 * p3 * p4 := by ring
          linarith only [hab, hEq, hassoc]
      exact checkP3Loop_sound hp3_le_hi hp3_m6 hp3_ok hp34 hS7_lt hEq
        900 p3lo hlo_spec.1 hlo_spec.2 hok1.2
    · exact checkP2Loop_sound hp2_m6 hp3_m6 hp2_ok hp3_ok hp23 hp34
        hS7_lt hn_lt hEq fuel (lo + 6) (by omega)
        (add6_le_of_lt_mod6 hlo_m6 hp2_m6 (by omega)) (by omega) hok.2

private lemma checkA1Loop_sound {M4 S4 p1 p2 p3 p4 : ℕ}
    (hp1_m6 : p1 % 6 = 1) (hp2_m6 : p2 % 6 = 1) (hp3_m6 : p3 % 6 = 1)
    (hp1_ok : okCandV2 p1 = true) (hp2_ok : okCandV2 p2 = true) (hp3_ok : okCandV2 p3 = true)
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M4 * p1 * p2 * p3))
    (hn_lt : M4 * p1 * p2 * p3 * p4 < LIMIT)
    (hEq : S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M4 * p1 * p2 * p3) * p4 + 18) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p1 → lo % 6 = 1 →
      checkA1Loop M4 S4 fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkA1Loop] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_m6, hok => by
    unfold checkA1Loop at hok
    have hnot_lim : ¬ (LIMIT ≤ M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
      intro hlim
      have h1 : M4 * lo * (lo + 6) * (lo + 12) * (lo + 18) ≤ M4 * p1 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M4 hlo_le) (by omega)) (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S4 * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19) ≤
        2 * M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
      intro hstop
      have hab := p1_abundancy_stop_a1 hlo1 hlo_le hp12 hp23 hp34 hstop
      have hassoc : 2 * (M4 * p1 * p2 * p3) * p4 = 2 * M4 * p1 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc]
    simp only [hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p1
    · subst heq
      have hok1 := hok.1
      simp only [hp1_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M5 := M4 * lo
      set S5 := S4 * (lo + 1)
      have hS6_lt : S5 * (p2 + 1) < 2 * (M5 * p2) := deficient_mul_left_a1 hS7_lt
      have hS5_lt : S5 < 2 * M5 := deficient_mul_left_a1 hS6_lt
      have hc1 : ¬ (2 * M5 ≤ S5) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      exact checkP2Loop_sound hp2_m6 hp3_m6 hp2_ok hp3_ok hp23 hp34
        hS7_lt hn_lt hEq 190 (lo + 6) (by omega) hp12 (by omega) hok1
    · exact checkA1Loop_sound hp1_m6 hp2_m6 hp3_m6 hp1_ok hp2_ok hp3_ok
        hp12 hp23 hp34 hS7_lt hn_lt hEq fuel (lo + 6) (by omega)
        (add6_le_of_lt_mod6 hlo_m6 hp1_m6 (by omega)) (by omega) hok.2

private lemma checkOneSqLoop_sound {M4 S4 q r1 r2 r3 : ℕ}
    (hq_m6 : q % 6 = 5) (hr1_m6 : r1 % 6 = 1) (hr2_m6 : r2 % 6 = 1)
    (hq_ok : okCandQ2 q = true) (hr1_ok : okCandV2 r1 = true) (hr2_ok : okCandV2 r2 = true)
    (hr1_109 : 109 ≤ r1) (hr12 : r1 + 6 ≤ r2) (hr23 : r2 + 6 ≤ r3)
    (hS7_lt : S4 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) < 2 * (M4 * q * q * r1 * r2))
    (hn_lt : M4 * q * q * r1 * r2 * r3 < LIMIT)
    (hEq : S4 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) =
      2 * (M4 * q * q * r1 * r2) * r3 + 18) :
    ∀ (fuel lo : ℕ), lo ≤ q → lo % 6 = 5 →
      checkOneSqLoop M4 S4 fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkOneSqLoop] at hok
  | fuel + 1, lo, hlo_le, hlo_m6, hok => by
    unfold checkOneSqLoop at hok
    have hnot_lim : ¬ (LIMIT ≤ M4 * lo * lo * 109 * 115 * 121) := by
      intro hlim
      have h1 : M4 * lo * lo * 109 * 115 * 121 ≤ M4 * q * q * r1 * r2 * r3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left M4 hlo_le) hlo_le) hr1_109) (by omega)) (by omega)
      omega
    simp only [hnot_lim, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = q
    · subst heq
      have hok1 := hok.1
      simp only [hq_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set Mq := M4 * lo * lo
      set Sq := S4 * (lo * lo + lo + 1)
      have hS6_lt : Sq * (r1 + 1) < 2 * (Mq * r1) := deficient_mul_left_a1 hS7_lt
      have hSq_lt : Sq < 2 * Mq := deficient_mul_left_a1 hS6_lt
      have hc1 : ¬ (2 * Mq ≤ Sq) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      exact checkP2Loop_sound hr1_m6 hr2_m6 hr1_ok hr2_ok hr12 hr23
        hS7_lt hn_lt hEq 190 109 (by norm_num) hr1_109 (by decide) hok1
    · exact checkOneSqLoop_sound hq_m6 hr1_m6 hr2_m6 hq_ok hr1_ok hr2_ok
        hr1_109 hr12 hr23 hS7_lt hn_lt hEq fuel (lo + 6)
        (add6_le_of_lt_mod6_five hlo_m6 hq_m6 (by omega)) (by omega) hok.2

private lemma one_sq_dispatch
    {e3 e7 e23 q r1 r2 r3 : ℕ}
    (he3_4 : 4 ≤ e3) (he3_16 : e3 ≤ 16)
    (he7_2 : 2 ≤ e7) (he7_8 : e7 ≤ 8)
    (he23_1 : 1 ≤ e23) (he23_5 : e23 ≤ 5)
    (hq_p : q.Prime) (hr1_p : r1.Prime) (hr2_p : r2.Prime) (hr3_p : r3.Prime)
    (hq_89 : 89 ≤ q) (hr1_89 : 89 ≤ r1) (hr12_lt : r1 < r2) (hr23_lt : r2 < r3)
    (hM4_lim : ¬ LIMIT ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * 89 * 97 * 101 * 103)
    (hS4_lt : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23))
    (hS4_7 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 7 ≠ 0)
    (hS4_13 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 13 ≠ 0)
    (hS4_23 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 23 ≠ 0)
    (hS4_9 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 9 = 0)
    (hS4_27 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 27 ≠ 0)
    (h3_q : ¬ 3 ∣ q * q + q + 1)
    (h7_q : (q * q + q + 1) % 7 ≠ 0) (h13_q : (q * q + q + 1) % 13 ≠ 0)
    (h23_q : (q * q + q + 1) % 23 ≠ 0)
    (h3_r1 : ¬ 3 ∣ r1 + 1) (h3_r2 : ¬ 3 ∣ r2 + 1) (h3_r3 : ¬ 3 ∣ r3 + 1)
    (h7_r1 : (r1 + 1) % 7 ≠ 0) (h13_r1 : (r1 + 1) % 13 ≠ 0) (h23_r1 : (r1 + 1) % 23 ≠ 0)
    (h7_r2 : (r2 + 1) % 7 ≠ 0) (h13_r2 : (r2 + 1) % 13 ≠ 0) (h23_r2 : (r2 + 1) % 23 ≠ 0)
    (hS7_lt : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      (q * q + q + 1) * (r1 + 1) * (r2 + 1) <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * q * q * r1 * r2))
    (hn_lt : 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * q * q * r1 * r2 * r3 < LIMIT)
    (hEq : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) =
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * q * q * r1 * r2) * r3 + 18) : False := by
  have hok := checkPrefixSq_all he3_4 he3_16
  unfold checkPrefixSq at hok
  have h1 := List.all_eq_true.mp hok e7 (mem_range'_of_le he7_2 (Nat.lt_succ_of_le he7_8))
  have h2 := List.all_eq_true.mp h1 e23 (mem_range'_of_le he23_1 (Nat.lt_succ_of_le he23_5))
  set M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
  set S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
  have hc2 : ¬ (2 * M4 ≤ S4) := by omega
  have hc3 : (S4 % 7 == 0 || S4 % 13 == 0 || S4 % 23 == 0) = false := by
    simp [beq_eq_false_iff_ne, hS4_7, hS4_13, hS4_23]
  have hc4 : (S4 % 9 != 0 || S4 % 27 == 0) = false := by
    simp [beq_eq_false_iff_ne, hS4_9, hS4_27]
  simp only [hM4_lim, hc2, hc3, hc4, ↓reduceIte, Bool.false_eq_true] at h2
  have hq_m6 : q % 6 = 5 := mod6_eq_five_of_prime_sq hq_p (by omega) h3_q
  have hr1_m6 : r1 % 6 = 1 := mod6_eq_one_of_prime hr1_p (by omega) h3_r1
  have hr2_m6 : r2 % 6 = 1 := mod6_eq_one_of_prime hr2_p (by omega) h3_r2
  have hr3_m6 : r3 % 6 = 1 := mod6_eq_one_of_prime hr3_p (by omega) h3_r3
  have hr1_109 : 109 ≤ r1 := ge_109_of_v2 hr1_p hr1_89 hr1_m6 h7_r1 h13_r1
  have hq_ok : okCandQ2 q = true := okCandQ2_of_prime hq_p hq_89 hq_m6 h7_q h13_q h23_q
  have hr1_ok : okCandV2 r1 = true := okCandV2_of_prime hr1_p hr1_89 hr1_m6 h7_r1 h13_r1 h23_r1
  have hr2_ok : okCandV2 r2 = true := okCandV2_of_prime hr2_p (by omega) hr2_m6 h7_r2 h13_r2 h23_r2
  exact checkOneSqLoop_sound hq_m6 hr1_m6 hr2_m6 hq_ok hr1_ok hr2_ok
    hr1_109 (add6_le_of_lt_mod6 hr1_m6 hr2_m6 hr12_lt) (add6_le_of_lt_mod6 hr2_m6 hr3_m6 hr23_lt)
    hS7_lt hn_lt hEq 420 89 hq_89 (by decide) h2

private lemma a1_dispatch
    {e3 e7 e23 p1 p2 p3 p4 : ℕ}
    (he3_4 : 4 ≤ e3) (he3_16 : e3 ≤ 16)
    (he7_2 : 2 ≤ e7) (he7_8 : e7 ≤ 8)
    (he23_1 : 1 ≤ e23) (he23_5 : e23 ≤ 5)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_89 : 89 ≤ p1) (hp12_lt : p1 < p2) (hp23_lt : p2 < p3) (hp34_lt : p3 < p4)
    (hM4_lim : ¬ LIMIT ≤ 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * 89 * 97 * 101 * 103)
    (hS4_lt : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23))
    (hS4_7 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 7 ≠ 0)
    (hS4_13 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 13 ≠ 0)
    (hS4_23 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 23 ≠ 0)
    (hS4_9 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 9 = 0)
    (hS4_27 : (sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23) % 27 ≠ 0)
    (h3_p1 : ¬ 3 ∣ p1 + 1) (h3_p2 : ¬ 3 ∣ p2 + 1) (h3_p3 : ¬ 3 ∣ p3 + 1) (h3_p4 : ¬ 3 ∣ p4 + 1)
    (h7_p1 : (p1 + 1) % 7 ≠ 0) (h13_p1 : (p1 + 1) % 13 ≠ 0) (h23_p1 : (p1 + 1) % 23 ≠ 0)
    (h7_p2 : (p2 + 1) % 7 ≠ 0) (h13_p2 : (p2 + 1) % 13 ≠ 0) (h23_p2 : (p2 + 1) % 23 ≠ 0)
    (h7_p3 : (p3 + 1) % 7 ≠ 0) (h13_p3 : (p3 + 1) % 13 ≠ 0) (h23_p3 : (p3 + 1) % 23 ≠ 0)
    (hS7_lt : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      (p1 + 1) * (p2 + 1) * (p3 + 1) <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 * p2 * p3))
    (hn_lt : 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 * p2 * p3 * p4 < LIMIT)
    (hEq : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 * p2 * p3) * p4 + 18) : False := by
  have hok := checkPrefixA1_all he3_4 he3_16
  unfold checkPrefixA1 at hok
  have h1 := List.all_eq_true.mp hok e7 (mem_range'_of_le he7_2 (Nat.lt_succ_of_le he7_8))
  have h2 := List.all_eq_true.mp h1 e23 (mem_range'_of_le he23_1 (Nat.lt_succ_of_le he23_5))
  set M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
  set S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
  have hc2 : ¬ (2 * M4 ≤ S4) := by omega
  have hc3 : (S4 % 7 == 0 || S4 % 13 == 0 || S4 % 23 == 0) = false := by
    simp [beq_eq_false_iff_ne, hS4_7, hS4_13, hS4_23]
  have hc4 : (S4 % 9 != 0 || S4 % 27 == 0) = false := by
    simp [beq_eq_false_iff_ne, hS4_9, hS4_27]
  simp only [hM4_lim, hc2, hc3, hc4, ↓reduceIte, Bool.false_eq_true] at h2
  have hp1_m6 : p1 % 6 = 1 := mod6_eq_one_of_prime hp1_p (by omega) h3_p1
  have hp2_m6 : p2 % 6 = 1 := mod6_eq_one_of_prime hp2_p (by omega) h3_p2
  have hp3_m6 : p3 % 6 = 1 := mod6_eq_one_of_prime hp3_p (by omega) h3_p3
  have hp4_m6 : p4 % 6 = 1 := mod6_eq_one_of_prime hp4_p (by omega) h3_p4
  have hp1_109 : 109 ≤ p1 := ge_109_of_v2 hp1_p hp1_89 hp1_m6 h7_p1 h13_p1
  have hp1_ok : okCandV2 p1 = true := okCandV2_of_prime hp1_p hp1_89 hp1_m6 h7_p1 h13_p1 h23_p1
  have hp2_ok : okCandV2 p2 = true := okCandV2_of_prime hp2_p (by omega) hp2_m6 h7_p2 h13_p2 h23_p2
  have hp3_ok : okCandV2 p3 = true := okCandV2_of_prime hp3_p (by omega) hp3_m6 h7_p3 h13_p3 h23_p3
  exact checkA1Loop_sound hp1_m6 hp2_m6 hp3_m6 hp1_ok hp2_ok hp3_ok
    (add6_le_of_lt_mod6 hp1_m6 hp2_m6 hp12_lt) (add6_le_of_lt_mod6 hp2_m6 hp3_m6 hp23_lt)
    (add6_le_of_lt_mod6 hp3_m6 hp4_m6 hp34_lt) hS7_lt hn_lt hEq 60 109 (by norm_num) hp1_109
    (by decide) h2

private lemma delta6_or_18_contradiction
    {e3 e7 e23 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he23 : 1 ≤ e23)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_89 : 89 ≤ p1) (hp2_97 : 97 ≤ p2) (hp3_101 : 101 ≤ p3) (hp4_103 : 103 ≤ p4)
    (hp12_lt : p1 < p2) (hp23_lt : p2 < p3) (hp34_lt : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hdef7 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (hdef_no2 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4))
    (hΔ : S - 2 * n = 6 ∨ S - 2 * n = 18)
    (hAb : 2 * n < S) : False := by
  set M4 := 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23
  set S4 := sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23
  have hn_lt' : M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by rwa [← hn_eq]
  have hnot_dvd_S : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 6 → ¬ q ∣ 18 → ¬ q ∣ S := by
    intro q hqn hq6 hq18 hqS
    have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
    rcases hΔ with h6 | h18
    · have hEq : S = 2 * n + 6 := by omega
      rw [hEq] at hqS; exact hq6 ((Nat.dvd_add_right hq2n).mp hqS)
    · have hEq : S = 2 * n + 18 := by omega
      rw [hEq] at hqS; exact hq18 ((Nat.dvd_add_right hq2n).mp hqS)
  have h7_dvd_n : 7 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _) _) _) _) _) _) _
  have h13_dvd_n : 13 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨13, by norm_num⟩ _) _) _) _) _) _
  have h23_dvd_n : 23 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 23 (by omega)) _) _) _) _) _
  have h27_dvd_n : 27 ∣ n := by
    have h27 : 27 ∣ 3 ^ e3 := by
      have : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
        calc 3 ^ e3 = 3 ^ 3 * 3 ^ (e3 - 3) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          _ = 27 * 3 ^ (e3 - 3) := by norm_num
      exact ⟨3 ^ (e3 - 3), this⟩
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h27 _) _) _) _) _) _) _
  have h9_dvd_n : 9 ∣ n := dvd_trans ⟨3, by norm_num⟩ h27_dvd_n
  have h7_ndS : ¬ 7 ∣ S := hnot_dvd_S h7_dvd_n (by decide) (by decide)
  have h13_ndS : ¬ 13 ∣ S := hnot_dvd_S h13_dvd_n (by decide) (by decide)
  have h23_ndS : ¬ 23 ∣ S := hnot_dvd_S h23_dvd_n (by decide) (by decide)
  have h27_ndS : ¬ 27 ∣ S := hnot_dvd_S h27_dvd_n (by decide) (by decide)
  have hndvd_fac : ∀ {q a b : ℕ}, ¬ q ∣ a * b → ¬ q ∣ a ∧ ¬ q ∣ b := fun h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha _), fun hb => h (dvd_mul_of_dvd_right hb _)⟩
  have hS4_dvd_S : S4 ∣ S := by
    rw [hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl S4) _) _) _) _
  have h7_ndS4 : ¬ 7 ∣ S4 := fun h => h7_ndS (dvd_trans h hS4_dvd_S)
  have h13_ndS4 : ¬ 13 ∣ S4 := fun h => h13_ndS (dvd_trans h hS4_dvd_S)
  have h23_ndS4 : ¬ 23 ∣ S4 := fun h => h23_ndS (dvd_trans h hS4_dvd_S)
  have h27_ndS4 : ¬ 27 ∣ S4 := fun h => h27_ndS (dvd_trans h hS4_dvd_S)
  have h9_dvd_S4 : 9 ∣ S4 := by
    by_contra h9nd
    exact not_nine_dvd_S4_kill he3 he7 he23 hp4_103 ha1 ha2 ha3 ha4 hn_lt' hdef7 h7_ndS4 h9nd
  have hS_eq_18 : S = 2 * n + 18 := by
    rcases hΔ with h6 | h18
    · exfalso
      have h9_S : 9 ∣ S := dvd_trans h9_dvd_S4 hS4_dvd_S
      have h9_2n : 9 ∣ 2 * n := dvd_mul_of_dvd_right h9_dvd_n 2
      have hEq : S = 2 * n + 6 := by omega
      rw [hEq] at h9_S
      exact (by decide : ¬ 9 ∣ 6) ((Nat.dvd_add_right h9_2n).mp h9_S)
    · omega
  have h3_nd_tail : ∀ {x : ℕ}, S4 * x ∣ S → ¬ 3 ∣ x := fun {x} hS4x h3x => by
    rcases h9_dvd_S4 with ⟨k, hk⟩
    rcases h3x with ⟨m, hm⟩
    have h27 : 27 ∣ S4 * x := ⟨k * m, by rw [hk, hm]; ring⟩
    exact h27_ndS (dvd_trans h27 hS4x)
  have h3_p1 : ¬ 3 ∣ sigmaPE p1 a1 := h3_nd_tail (by
    rw [hsig_eq]; exact ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩)
  have h3_p2 : ¬ 3 ∣ sigmaPE p2 a2 := h3_nd_tail (by
    rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩)
  have h3_p3 : ¬ 3 ∣ sigmaPE p3 a3 := h3_nd_tail (by
    rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩)
  have h3_p4 : ¬ 3 ∣ sigmaPE p4 a4 := h3_nd_tail (by
    rw [hsig_eq]; exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩)
  have hp1_pow_ge : 89 ≤ p1 ^ a1 := le_trans hp1_89 (Nat.le_self_pow (by omega) p1)
  have hp2_pow_ge : 97 ≤ p2 ^ a2 := le_trans hp2_97 (Nat.le_self_pow (by omega) p2)
  have hp3_pow_ge : 101 ≤ p3 ^ a3 := le_trans hp3_101 (Nat.le_self_pow (by omega) p3)
  have hp4_pow_ge : 103 ≤ p4 ^ a4 := le_trans hp4_103 (Nat.le_self_pow (by omega) p4)
  have hM4_lim : ¬ LIMIT ≤ M4 * 89 * 97 * 101 * 103 := fun hlim => by
    have hprod : M4 * 89 * 97 * 101 * 103 ≤ M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M4 hp1_pow_ge)
        hp2_pow_ge) hp3_pow_ge) hp4_pow_ge
    exact not_le_of_gt hn_lt' (le_trans hlim hprod)
  have he3_le16 : e3 ≤ 16 := by
    by_contra hgt; push Not at hgt
    have h3p : 3 ^ 17 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) hgt
    have h7p : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
    have h23p : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
    have hM4' : 3 ^ 17 * 7 ^ 2 * 169 * 23 ≤ M4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
    have hbig : LIMIT ≤ 3 ^ 17 * 7 ^ 2 * 169 * 23 * 89 * 97 * 101 * 103 := by norm_num [LIMIT]
    exact hM4_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM4')))))
  have he7_le8 : e7 ≤ 8 := by
    by_contra hgt; push Not at hgt
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    have h7p : 7 ^ 9 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) hgt
    have h23p : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
    have hM4' : 3 ^ 4 * 7 ^ 9 * 169 * 23 ≤ M4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
    have hbig : LIMIT ≤ 3 ^ 4 * 7 ^ 9 * 169 * 23 * 89 * 97 * 101 * 103 := by norm_num [LIMIT]
    exact hM4_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM4')))))
  have he23_le5 : e23 ≤ 5 := by
    by_contra hgt; push Not at hgt
    have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    have h7p : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
    have h23p : 23 ^ 6 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) hgt
    have hM4' : 3 ^ 4 * 7 ^ 2 * 169 * 23 ^ 6 ≤ M4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
    have hbig : LIMIT ≤ 3 ^ 4 * 7 ^ 2 * 169 * 23 ^ 6 * 89 * 97 * 101 * 103 := by norm_num [LIMIT]
    exact hM4_lim (le_trans hbig (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM4')))))
  have hS4_lt : S4 < 2 * M4 := by
    have h1 := deficient_mul_left_pow (M := M4 * p1 ^ a1 * p2 ^ a2)
      (S := S4 * sigmaPE p1 a1 * sigmaPE p2 a2) hdef7
    have h2 := deficient_mul_left_pow (M := M4 * p1 ^ a1) (S := S4 * sigmaPE p1 a1) h1
    exact deficient_mul_left_pow h2
  have hS4_7 : S4 % 7 ≠ 0 := fun h => h7_ndS4 (Nat.dvd_of_mod_eq_zero h)
  have hS4_13 : S4 % 13 ≠ 0 := fun h => h13_ndS4 (Nat.dvd_of_mod_eq_zero h)
  have hS4_23 : S4 % 23 ≠ 0 := fun h => h23_ndS4 (Nat.dvd_of_mod_eq_zero h)
  have hS4_9 : S4 % 9 = 0 := Nat.mod_eq_zero_of_dvd h9_dvd_S4
  have hS4_27 : S4 % 27 ≠ 0 := fun h => h27_ndS4 (Nat.dvd_of_mod_eq_zero h)
  have hexp_cases :
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by
    by_cases he7_eq2 : e7 = 2
    · have h3_nd23 : ¬ 3 ∣ sigmaPE 23 e23 := fun ⟨k, hk⟩ => by
        apply h27_ndS4
        refine ⟨sigmaPE 3 e3 * 19 * 61 * k, ?_⟩
        dsimp only [S4]; rw [he7_eq2, hk]; norm_num [sigmaPE]; ring
      have h7_nd23 : ¬ 7 ∣ sigmaPE 23 e23 := fun h => h7_ndS4 (dvd_mul_of_dvd_right h _)
      have he23_ev : e23 % 2 = 0 := even_exp_of_not_three_dvd_mod2 (by decide) h3_nd23
      have he23_ge4 : 4 ≤ e23 := by
        by_contra hlt; push Not at hlt
        have h2 : e23 = 2 := by omega
        subst h2; exact h7_nd23 (by norm_num [sigmaPE])
      have hM4_big : 187706429001 ≤ M4 := by
        have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
        have h7p : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
        have h23p : 23 ^ 4 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_ge4
        calc 187706429001 = 3 ^ 4 * 7 ^ 2 * 169 * 23 ^ 4 := by norm_num
          _ ≤ M4 := Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
      have hall1 : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
        have hkill_any : ∀ {x ax y1 ay1 y2 ay2 y3 ay3 : ℕ},
            89 ≤ x → 89 ≤ y1 → 97 ≤ y2 → 101 ≤ y3 → 2 ≤ ax →
            1 ≤ ay1 → 1 ≤ ay2 → 1 ≤ ay3 →
            M4 * x ^ ax * y1 ^ ay1 * y2 ^ ay2 * y3 ^ ay3 < LIMIT → False := by
          intro x ax y1 ay1 y2 ay2 y3 ay3 hx hy1 hy2 hy3 hax hay1 hay2 hay3 hlt
          have hx2 : 89 ^ 2 ≤ x ^ ax :=
            le_trans (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_right (by omega) hax)
          have h1 : 89 ≤ y1 ^ ay1 := le_trans hy1 (Nat.le_self_pow (by omega) y1)
          have h2 : 97 ≤ y2 ^ ay2 := le_trans hy2 (Nat.le_self_pow (by omega) y2)
          have h3 : 101 ≤ y3 ^ ay3 := le_trans hy3 (Nat.le_self_pow (by omega) y3)
          have hprod : 187706429001 * 89 ^ 2 * 89 * 97 * 101 ≤
              M4 * x ^ ax * y1 ^ ay1 * y2 ^ ay2 * y3 ^ ay3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM4_big hx2) h1) h2) h3
          have hbig : LIMIT ≤ 187706429001 * 89 ^ 2 * 89 * 97 * 101 := by norm_num [LIMIT]
          exact not_le_of_gt hlt (le_trans hbig hprod)
        refine ⟨?_, ?_, ?_, ?_⟩
        · by_contra hne
          exact hkill_any (x := p1) (ax := a1) (y1 := p2) (y2 := p3) (y3 := p4) hp1_89 (by omega) (by omega) (by omega) (by omega) ha2 ha3 ha4 hn_lt'
        · by_contra hne
          exact hkill_any (x := p2) (ax := a2) (y1 := p1) (y2 := p3) (y3 := p4) (by omega) hp1_89 (by omega) (by omega) (by omega) ha1 ha3 ha4
            (by simpa [show M4 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 =
              M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
        · by_contra hne
          exact hkill_any (x := p3) (ax := a3) (y1 := p1) (y2 := p2) (y3 := p4) (by omega) hp1_89 hp2_97 (by omega) (by omega) ha1 ha2 ha4
            (by simpa [show M4 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 =
              M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
        · by_contra hne
          exact hkill_any (x := p4) (ax := a4) (y1 := p1) (y2 := p2) (y3 := p3) (by omega) hp1_89 hp2_97 hp3_101 (by omega) ha1 ha2 ha3
            (by simpa [show M4 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
              M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
      exact Or.inl hall1
    · have he7_ge3 : 3 ≤ e7 := by omega
      have hM4B_le : M4B ≤ M4 := by
        have h3p : 3 ^ 4 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
        have h7p : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7_ge3
        have h23p : 23 ^ 1 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23
        calc M4B = 3 ^ 4 * 7 ^ 3 * 169 * 23 ^ 1 := by norm_num [M4B]
          _ ≤ M4 := Nat.mul_le_mul (Nat.mul_le_mul_right 169 (Nat.mul_le_mul h3p h7p)) h23p
      have hratioB : S4B * M4 ≤ S4 * M4B := by
        have hr := M4_ratio_mono he3 he7_ge3 he23
        have hS4B : sigmaPE 3 4 * sigmaPE 7 3 * 183 * sigmaPE 23 1 = S4B := by norm_num [sigmaPE, S4B]
        have hM4B : 3 ^ 4 * 7 ^ 3 * 169 * 23 ^ 1 = M4B := by norm_num [M4B]
        rwa [hS4B, hM4B] at hr
      have ha1_le2 : a1 ≤ 2 := by
        by_contra hgt; push Not at hgt
        exact cube_kill (q := p1) (r1 := p2) (r2 := p3) (r3 := p4) hp1_89 hp23_lt hp34_lt hgt ha2 ha3 ha4 hM4B_le hratioB hn_lt' hdef7
      have ha2_le2 : a2 ≤ 2 := by
        by_contra hgt; push Not at hgt
        exact cube_kill (q := p2) (r1 := p1) (r2 := p3) (r3 := p4) (by omega) (by omega) hp34_lt hgt ha1 ha3 ha4 hM4B_le hratioB
          (by simpa [show M4 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p2 a2 * sigmaPE p1 a1 * sigmaPE p3 a3 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
            show M4 * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 = M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7)
      have ha3_le2 : a3 ≤ 2 := by
        by_contra hgt; push Not at hgt
        exact cube_kill (q := p3) (r1 := p1) (r2 := p2) (r3 := p4) (by omega) hp12_lt (by omega) hgt ha1 ha2 ha4 hM4B_le hratioB
          (by simpa [show M4 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p3 a3 * sigmaPE p1 a1 * sigmaPE p2 a2 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
            show M4 * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 = M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7)
      have ha4_le2 : a4 ≤ 2 := by
        by_contra hgt; push Not at hgt
        exact cube_kill (q := p4) (r1 := p1) (r2 := p2) (r3 := p3) (by omega) hp12_lt hp23_lt hgt ha1 ha2 ha3 hM4B_le hratioB
          (by simpa [show M4 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p4 a4 * sigmaPE p1 a1 * sigmaPE p2 a2 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 by ring,
            show M4 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 = M4 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 by ring] using hdef_no3)
      have hnot12 : ¬ (2 ≤ a1 ∧ 2 ≤ a2) := fun ⟨h1, h2⟩ =>
        two_sq_kill (q1 := p1) (q2 := p2) (r1 := p3) (r2 := p4) hp34_lt h1 h2 ha3 ha4 hM4B_le hratioB hn_lt' hdef7
      have hnot13 : ¬ (2 ≤ a1 ∧ 2 ≤ a3) := fun ⟨h1, h3⟩ =>
        two_sq_kill (q1 := p1) (q2 := p3) (r1 := p2) (r2 := p4) (by omega) h1 h3 ha2 ha4 hM4B_le hratioB
          (by simpa [show M4 * p1 ^ a1 * p3 ^ a3 * p2 ^ a2 * p4 ^ a4 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p2 a2 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
            show M4 * p1 ^ a1 * p3 ^ a3 * p2 ^ a2 = M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7)
      have hnot14 : ¬ (2 ≤ a1 ∧ 2 ≤ a4) := fun ⟨h1, h4⟩ =>
        two_sq_kill (q1 := p1) (q2 := p4) (r1 := p2) (r2 := p3) hp23_lt h1 h4 ha2 ha3 hM4B_le hratioB
          (by simpa [show M4 * p1 ^ a1 * p4 ^ a4 * p2 ^ a2 * p3 ^ a3 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p1 a1 * sigmaPE p4 a4 * sigmaPE p2 a2 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 by ring,
            show M4 * p1 ^ a1 * p4 ^ a4 * p2 ^ a2 = M4 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 by ring] using hdef_no3)
      have hnot23 : ¬ (2 ≤ a2 ∧ 2 ≤ a3) := fun ⟨h2, h3⟩ =>
        two_sq_kill (q1 := p2) (q2 := p3) (r1 := p1) (r2 := p4) (by omega) h2 h3 ha1 ha4 hM4B_le hratioB
          (by simpa [show M4 * p2 ^ a2 * p3 ^ a3 * p1 ^ a1 * p4 ^ a4 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p1 a1 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
            show M4 * p2 ^ a2 * p3 ^ a3 * p1 ^ a1 = M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7)
      have hnot24 : ¬ (2 ≤ a2 ∧ 2 ≤ a4) := fun ⟨h2, h4⟩ =>
        two_sq_kill (q1 := p2) (q2 := p4) (r1 := p1) (r2 := p3) (by omega) h2 h4 ha1 ha3 hM4B_le hratioB
          (by simpa [show M4 * p2 ^ a2 * p4 ^ a4 * p1 ^ a1 * p3 ^ a3 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p1 a1 =
            S4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 by ring,
            show M4 * p2 ^ a2 * p4 ^ a4 * p1 ^ a1 = M4 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 by ring] using hdef_no3)
      have hnot34 : ¬ (2 ≤ a3 ∧ 2 ≤ a4) := fun ⟨h3, h4⟩ =>
        two_sq_kill (q1 := p3) (q2 := p4) (r1 := p1) (r2 := p2) hp12_lt h3 h4 ha1 ha2 hM4B_le hratioB
          (by simpa [show M4 * p3 ^ a3 * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 =
            M4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt')
          (by simpa [show S4 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p1 a1 =
            S4 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 by ring,
            show M4 * p3 ^ a3 * p4 ^ a4 * p1 ^ a1 = M4 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 by ring] using hdef_no2)
      exact exp_cases_of_le2_not_two ha1 ha2 ha3 ha4 ha1_le2 ha2_le2 ha3_le2 ha4_le2
        hnot12 hnot13 hnot14 hnot23 hnot24 hnot34
  rw [hsig_eq] at h7_ndS h13_ndS h23_ndS
  have h7_p4 : sigmaPE p4 a4 % 7 ≠ 0 := fun h => (hndvd_fac h7_ndS).2 (Nat.dvd_of_mod_eq_zero h)
  have h7_r3 := (hndvd_fac h7_ndS).1
  have h7_p3 : sigmaPE p3 a3 % 7 ≠ 0 := fun h => (hndvd_fac h7_r3).2 (Nat.dvd_of_mod_eq_zero h)
  have h7_p2 : sigmaPE p2 a2 % 7 ≠ 0 := fun h => (hndvd_fac (hndvd_fac h7_r3).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h7_p1 : sigmaPE p1 a1 % 7 ≠ 0 := fun h => (hndvd_fac (hndvd_fac (hndvd_fac h7_r3).1).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h13_p4 : sigmaPE p4 a4 % 13 ≠ 0 := fun h => (hndvd_fac h13_ndS).2 (Nat.dvd_of_mod_eq_zero h)
  have h13_r3 := (hndvd_fac h13_ndS).1
  have h13_p3 : sigmaPE p3 a3 % 13 ≠ 0 := fun h => (hndvd_fac h13_r3).2 (Nat.dvd_of_mod_eq_zero h)
  have h13_p2 : sigmaPE p2 a2 % 13 ≠ 0 := fun h => (hndvd_fac (hndvd_fac h13_r3).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h13_p1 : sigmaPE p1 a1 % 13 ≠ 0 := fun h => (hndvd_fac (hndvd_fac (hndvd_fac h13_r3).1).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h23_p4 : sigmaPE p4 a4 % 23 ≠ 0 := fun h => (hndvd_fac h23_ndS).2 (Nat.dvd_of_mod_eq_zero h)
  have h23_r3 := (hndvd_fac h23_ndS).1
  have h23_p3 : sigmaPE p3 a3 % 23 ≠ 0 := fun h => (hndvd_fac h23_r3).2 (Nat.dvd_of_mod_eq_zero h)
  have h23_p2 : sigmaPE p2 a2 % 23 ≠ 0 := fun h => (hndvd_fac (hndvd_fac h23_r3).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h23_p1 : sigmaPE p1 a1 % 23 ≠ 0 := fun h => (hndvd_fac (hndvd_fac (hndvd_fac h23_r3).1).1).2 (Nat.dvd_of_mod_eq_zero h)
  rcases hexp_cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [sigmaPE, pow_one, one_mul] at hsig_eq hdef7 hn_eq hn_lt' h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h13_p1 h13_p2 h13_p3 h23_p1 h23_p2 h23_p3
    exact a1_dispatch he3 he3_le16 he7 he7_le8 he23 he23_le5 hp1_p hp2_p hp3_p hp4_p
      hp1_89 hp12_lt hp23_lt hp34_lt hM4_lim hS4_lt hS4_7 hS4_13 hS4_23 hS4_9 hS4_27
      h3_p1 h3_p2 h3_p3 h3_p4 h7_p1 h13_p1 h23_p1 h7_p2 h13_p2 h23_p2 h7_p3 h13_p3 h23_p3
      hdef7 hn_lt' (by rw [← hsig_eq, hS_eq_18, hn_eq]; ring)
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hsig_eq hdef7 hn_eq hn_lt' h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h13_p1 h13_p2 h13_p3 h23_p1 h23_p2 h23_p3
    have hq_alg : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef7 h3_p1 h7_p1 h13_p1 h23_p1
    exact one_sq_dispatch he3 he3_le16 he7 he7_le8 he23 he23_le5 hp1_p hp2_p hp3_p hp4_p
      hp1_89 (by omega) hp23_lt hp34_lt hM4_lim hS4_lt hS4_7 hS4_13 hS4_23 hS4_9 hS4_27
      h3_p1 h7_p1 h13_p1 h23_p1 h3_p2 h3_p3 h3_p4 h7_p2 h13_p2 h23_p2 h7_p3 h13_p3 h23_p3
      (by simpa [show M4 * (p1 * p1) * p2 * p3 = M4 * p1 * p1 * p2 * p3 by ring] using hdef7)
      (by simpa [show M4 * (p1 * p1) * p2 * p3 * p4 = M4 * p1 * p1 * p2 * p3 * p4 by ring] using hn_lt')
      (by rw [← hsig_eq, hS_eq_18, hn_eq]; ring)
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hsig_eq hdef7 hn_eq hn_lt' h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h13_p1 h13_p2 h13_p3 h23_p1 h23_p2 h23_p3
    have hq_alg : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef7 h3_p2 h7_p2 h13_p2 h23_p2
    exact one_sq_dispatch he3 he3_le16 he7 he7_le8 he23 he23_le5 hp2_p hp1_p hp3_p hp4_p
      (by omega) hp1_89 (by omega) hp34_lt hM4_lim hS4_lt hS4_7 hS4_13 hS4_23 hS4_9 hS4_27
      h3_p2 h7_p2 h13_p2 h23_p2 h3_p1 h3_p3 h3_p4 h7_p1 h13_p1 h23_p1 h7_p3 h13_p3 h23_p3
      (by rw [show sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) =
            S4 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) by dsimp only [S4]; ring,
          show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p2 * p2 * p1 * p3 =
            M4 * p1 * (p2 * p2) * p3 by dsimp only [M4]; ring]; exact hdef7)
      (by rw [show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p2 * p2 * p1 * p3 * p4 =
            M4 * p1 * (p2 * p2) * p3 * p4 by dsimp only [M4]; ring]; exact hn_lt')
      (by calc S4 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1)
            = S := by rw [hsig_eq]; ring
          _ = 2 * n + 18 := hS_eq_18
          _ = 2 * (M4 * p2 * p2 * p1 * p3) * p4 + 18 := by rw [hn_eq]; ring)
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hsig_eq hdef7 hn_eq hn_lt' h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p3 h13_p1 h13_p2 h13_p3 h23_p1 h23_p2 h23_p3
    have hq_alg : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef7 h3_p3 h7_p3 h13_p3 h23_p3
    exact one_sq_dispatch he3 he3_le16 he7 he7_le8 he23 he23_le5 hp3_p hp1_p hp2_p hp4_p
      (by omega) hp1_89 hp12_lt (by omega) hM4_lim hS4_lt hS4_7 hS4_13 hS4_23 hS4_9 hS4_27
      h3_p3 h7_p3 h13_p3 h23_p3 h3_p1 h3_p2 h3_p4 h7_p1 h13_p1 h23_p1 h7_p2 h13_p2 h23_p2
      (by rw [show sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) =
            S4 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) by dsimp only [S4]; ring,
          show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p3 * p3 * p1 * p2 =
            M4 * p1 * p2 * (p3 * p3) by dsimp only [M4]; ring]; exact hdef7)
      (by rw [show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p3 * p3 * p1 * p2 * p4 =
            M4 * p1 * p2 * (p3 * p3) * p4 by dsimp only [M4]; ring]; exact hn_lt')
      (by calc S4 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1)
            = S := by rw [hsig_eq]; ring
          _ = 2 * n + 18 := hS_eq_18
          _ = 2 * (M4 * p3 * p3 * p1 * p2) * p4 + 18 := by rw [hn_eq]; ring)
  · simp only [sigmaPE, pow_one, one_mul, pow_two] at hsig_eq hdef_no3 hn_eq hn_lt' h3_p1 h3_p2 h3_p3 h3_p4
    simp only [sigmaPE, one_mul] at h7_p1 h7_p2 h7_p4 h13_p1 h13_p2 h13_p4 h23_p1 h23_p2 h23_p4
    have hq_alg : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
    rw [hq_alg] at hsig_eq hdef_no3 h3_p4 h7_p4 h13_p4 h23_p4
    exact one_sq_dispatch he3 he3_le16 he7 he7_le8 he23 he23_le5 hp4_p hp1_p hp2_p hp3_p
      (by omega) hp1_89 hp12_lt hp23_lt hM4_lim hS4_lt hS4_7 hS4_13 hS4_23 hS4_9 hS4_27
      h3_p4 h7_p4 h13_p4 h23_p4 h3_p1 h3_p2 h3_p3 h7_p1 h13_p1 h23_p1 h7_p2 h13_p2 h23_p2
      (by rw [show sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) =
            S4 * (p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) by dsimp only [S4]; ring,
          show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p4 * p4 * p1 * p2 =
            M4 * p1 * p2 * (p4 * p4) by dsimp only [M4]; ring]; exact hdef_no3)
      (by rw [show 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p4 * p4 * p1 * p2 * p3 =
            M4 * p1 * p2 * p3 * (p4 * p4) by dsimp only [M4]; ring]; exact hn_lt')
      (by calc S4 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1)
            = S := by rw [hsig_eq]; ring
          _ = 2 * n + 18 := hS_eq_18
          _ = 2 * (M4 * p4 * p4 * p1 * p2) * p3 + 18 := by rw [hn_eq]; ring)

/- ### Part 5: Assembly into the exact H4 declaration -/

private lemma tail_bounds {p1 p2 p3 p4 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (hp1_85 : 85 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) :
    89 ≤ p1 ∧ 97 ≤ p2 ∧ 101 ≤ p3 ∧ 103 ≤ p4 := by
  rcases ho1 with ⟨k1, hk1⟩
  rcases ho2 with ⟨k2, hk2⟩
  rcases ho3 with ⟨k3, hk3⟩
  have h89 : 89 ≤ p1 := by
    by_contra h; push Not at h
    have hcases : p1 = 85 ∨ p1 = 87 := by omega
    rcases hcases with rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 85) hp1_p
    · exact (by norm_num : ¬ Nat.Prime 87) hp1_p
  have h97 : 97 ≤ p2 := by
    by_contra h; push Not at h
    have hcases : p2 = 91 ∨ p2 = 93 ∨ p2 = 95 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 91) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 93) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 95) hp2_p
  have h101 : 101 ≤ p3 := by
    by_contra h; push Not at h
    have : p3 = 99 := by omega
    subst this; exact (by norm_num : ¬ Nat.Prime 99) hp3_p
  exact ⟨h89, h97, h101, by omega⟩

private lemma core_contradiction
    {e3 e7 e23 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he3 : 4 ≤ e3) (he7 : 2 ≤ e7) (he23 : 1 ≤ e23)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_85 : 85 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef7 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (hdef_no2 : sigmaPE 3 e3 * sigmaPE 7 e7 * 183 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 ^ e7 * 169 * 23 ^ e23 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4)) : False := by
  obtain ⟨hp1_89, hp2_97, hp3_101, hp4_103⟩ :=
    tail_bounds hp1_p hp2_p hp3_p ho1 ho2 ho3 hp1_85 hp12 hp23 hp34
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (pow_pos (by decide) _) (pow_pos (by decide) _)) (by norm_num))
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
  have hdelta := delta_eq_6_or_18 he3 he7 he23 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_89 hp2_97 hp3_101 hp4_103 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hS_eq hweird hdef7
  exact delta6_or_18_contradiction he3 he7 he23 hp1_p hp2_p hp3_p hp4_p
    hp1_89 hp2_97 hp3_101 hp4_103 (by omega) (by omega) (by omega)
    ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hdef7 hdef_no3 hdef_no2 hdelta hAb

private theorem h4_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro xs ys ⟨hxs, hys, hylen⟩ ⟨hallp, hpw⟩ n hn_lt hweird hdef
  rcases xs with _ | ⟨⟨q0, e0⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q1, e1⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q2, e2⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q3, e3⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨_, _⟩
  swap
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, List.foldr_cons, List.foldr_nil] at hxs hys
  rcases hxs with ⟨⟨_, hq0, he0, _⟩, ⟨_, hq1, he1, _⟩, ⟨_, hq2, _, he2⟩, ⟨_, hq3, he3, _⟩, _⟩
  have he2' : e2 = 2 := (he2 True.intro).symm
  subst hq0 hq1 hq2 hq3 he2'
  rcases hys with ⟨hp1_85, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2, hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, _⟩
  let L8 : List (ℕ × ℕ) :=
    [(3, e0), (7, e1), (13, 2), (23, e3)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  have hsig_raw := sum_divisors_pair_list L8 hpw hallp
  have hn_map : n = (L8.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_eq : n = 3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_map]; dsimp only [L8]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hS_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_map, hsig_raw]; dsimp only [L8]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, sigmaPE]
    ring
  have hdef7 : sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    let L7 : List (ℕ × ℕ) := [(3, e0), (7, e1), (13, 2), (23, e3), (p1, a1), (p2, a2), (p3, a3)]
    have hL7_pw : L7.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L7, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL7_p : ∀ x ∈ L7, x.1.Prime := by
      intro x hx
      simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    let m7 := (L7.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm7_eq : m7 = 3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [m7, L7]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm7_pos : 0 < m7 := by
      rw [hm7_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (pow_pos (by decide) _) (pow_pos (by decide) _)) (by norm_num))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
        (pow_pos hp3_p.pos _)
    have hm7_lt : m7 < n := by
      have hp4_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega : 1 < p4) (Nat.le_self_pow (by omega) p4)
      have hn_mul : n = m7 * p4 ^ a4 := by rw [hn_eq, hm7_eq]
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm7_pos hp4_gt1
    have hm7_dvd : m7 ∣ n := ⟨p4 ^ a4, by rw [hn_eq, hm7_eq]⟩
    have hm7_def := hdef m7 (Nat.mem_properDivisors.mpr ⟨hm7_dvd, hm7_lt⟩)
    unfold Nat.Deficient at hm7_def
    have hsplit : ∑ d ∈ m7.divisors, d = (∑ d ∈ m7.properDivisors, d) + m7 := by
      have hh : ∑ d ∈ m7.divisors, d = ∑ d ∈ insert m7 m7.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm7_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig7 : ∑ d ∈ m7.divisors, d =
        sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [sum_divisors_pair_list L7 hL7_pw hL7_p]
      dsimp only [L7]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm7_eq, ← hsig7]; omega
  have hdef_no3 : sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4) := by
    let L7b : List (ℕ × ℕ) := [(3, e0), (7, e1), (13, 2), (23, e3), (p1, a1), (p2, a2), (p4, a4)]
    have hL7b_pw : L7b.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L7b, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL7b_p : ∀ x ∈ L7b, x.1.Prime := by
      intro x hx
      simp only [L7b, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp4_p
    let m7b := (L7b.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm7b_eq : m7b = 3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 := by
      dsimp only [m7b, L7b]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm7b_pos : 0 < m7b := by
      rw [hm7b_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (pow_pos (by decide) _) (pow_pos (by decide) _)) (by norm_num))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
        (pow_pos hp4_p.pos _)
    have hm7b_lt : m7b < n := by
      have hp3_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega : 1 < p3) (Nat.le_self_pow (by omega) p3)
      have hn_mul : n = m7b * p3 ^ a3 := by rw [hn_eq, hm7b_eq]; ring
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm7b_pos hp3_gt1
    have hm7b_dvd : m7b ∣ n := ⟨p3 ^ a3, by rw [hn_eq, hm7b_eq]; ring⟩
    have hm7b_def := hdef m7b (Nat.mem_properDivisors.mpr ⟨hm7b_dvd, hm7b_lt⟩)
    unfold Nat.Deficient at hm7b_def
    have hsplit : ∑ d ∈ m7b.divisors, d = (∑ d ∈ m7b.properDivisors, d) + m7b := by
      have hh : ∑ d ∈ m7b.divisors, d = ∑ d ∈ insert m7b m7b.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm7b_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig7b : ∑ d ∈ m7b.divisors, d =
        sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 := by
      rw [sum_divisors_pair_list L7b hL7b_pw hL7b_p]
      dsimp only [L7b]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm7b_eq, ← hsig7b]; omega
  have hdef_no2 : sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 *
      sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4) := by
    let L7c : List (ℕ × ℕ) := [(3, e0), (7, e1), (13, 2), (23, e3), (p1, a1), (p3, a3), (p4, a4)]
    have hL7c_pw : L7c.Pairwise (fun a b => a.1 < b.1) := by
      simp only [L7c, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
      repeat' constructor <;> omega
    have hL7c_p : ∀ x ∈ L7c, x.1.Prime := by
      intro x hx
      simp only [L7c, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1_p
      · exact hp3_p
      · exact hp4_p
    let m7c := (L7c.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hm7c_eq : m7c = 3 ^ e0 * 7 ^ e1 * 169 * 23 ^ e3 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [m7c, L7c]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm7c_pos : 0 < m7c := by
      rw [hm7c_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (pow_pos (by decide) _) (pow_pos (by decide) _)) (by norm_num))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp3_p.pos _))
        (pow_pos hp4_p.pos _)
    have hm7c_lt : m7c < n := by
      have hp2_gt1 : 1 < p2 ^ a2 := lt_of_lt_of_le (by omega : 1 < p2) (Nat.le_self_pow (by omega) p2)
      have hn_mul : n = m7c * p2 ^ a2 := by rw [hn_eq, hm7c_eq]; ring
      rw [hn_mul]; exact lt_mul_of_one_lt_right hm7c_pos hp2_gt1
    have hm7c_dvd : m7c ∣ n := ⟨p2 ^ a2, by rw [hn_eq, hm7c_eq]; ring⟩
    have hm7c_def := hdef m7c (Nat.mem_properDivisors.mpr ⟨hm7c_dvd, hm7c_lt⟩)
    unfold Nat.Deficient at hm7c_def
    have hsplit : ∑ d ∈ m7c.divisors, d = (∑ d ∈ m7c.properDivisors, d) + m7c := by
      have hh : ∑ d ∈ m7c.divisors, d = ∑ d ∈ insert m7c m7c.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hm7c_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hsig7c : ∑ d ∈ m7c.divisors, d =
        sigmaPE 3 e0 * sigmaPE 7 e1 * 183 * sigmaPE 23 e3 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [sum_divisors_pair_list L7c hL7c_pw hL7c_p]
      dsimp only [L7c]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    rw [← hm7c_eq, ← hsig7c]; omega
  exact core_contradiction he0 he1 he3 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_85 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq rfl hS_eq hweird hdef7 hdef_no3 hdef_no2

end Erdos470EightPrimeCut85H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 :=
  Erdos470EightPrimeCut85H4.h4_proof

