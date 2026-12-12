import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob 935f22cf39e8bf033c155126cc92a4a3edfaa927);
-- adapted from our checked four-tail symbolic interval-lifting certificates:
-- 31 proper divisors of 82593 = 3^3 * 7 * 19 * 23 cover [19, 70988]; two inductive
-- greedy lifts cover 19^e19 and 23^e23 for all e19, e23 >= 1 with ratio >= 4/5,
-- and six coprime multiplicative lifts (31^e31, 43^e43, p1^a1, p2^a2, p3^a3, p4^a4)
-- close all Δ ≥ 19 uniformly since 15 * Δ < n; since 64 ∣ 320 = σ(27*7) ∣ σ(n)
-- and n is odd, Δ ≡ 2 (mod 4), leaving Δ ∈ {2, 6, 10, 14, 18}; Δ = 10 is closed
-- by {1, 9} ⊆ 189.properDivisors; Δ ∈ {2, 6, 14, 18} forces 19,23,31,43,27,21 ∤ σ(n),
-- leaving 67 bounded 8-tuples of exponents (e19..e43 ∈ {1..4}, a1..a4 ∈ {1..3}),
-- all closed by a unified gap-free prime-block early-exit kernel certificate with
-- exact divisibility checks for a4 = 1 and 13-prime quadratic-residue masks for a4 = 2.

/-!
# Box Closure (`3^3, 7^1, 19^(≥1), 23^(≥1), 31^(≥1), 43^(≥1)` and Four Primes `≥ 83`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3`:
no odd weird `n < 10^21` with primitive abundance (all proper divisors deficient),
prime-power factorization `[(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1), (p2, a2), (p3, a3), (p4, a4)]`,
`e19, e23, e31, e43 ≥ 1`, and odd primes `83 ≤ p1 < p2 < p3 < p4` exists.
-/

namespace Erdos470Box83P43H3

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and abundance bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_left (p e : ℕ) : sigmaPE p (e + 1) = p * sigmaPE p e + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ k ih =>
    calc sigmaPE p (k + 1 + 1)
        = sigmaPE p (k + 1) + p ^ (k + 1 + 1) := rfl
      _ = (p * sigmaPE p k + 1) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = p * (sigmaPE p k + p ^ (k + 1)) + 1 := by ring
      _ = p * sigmaPE p (k + 1) + 1 := rfl

private lemma sigmaPE_ratio_anti {q p : ℕ} (hle : q ≤ p) (a : ℕ) :
    sigmaPE p a * q ^ a ≤ sigmaPE q a * p ^ a := by
  induction a with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE_succ_left, sigmaPE_succ_left]
    have hpow : q ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hle (k + 1)
    have hm := Nat.mul_le_mul_left (p * q) ih
    calc (p * sigmaPE p k + 1) * q ^ (k + 1)
        = (p * q) * (sigmaPE p k * q ^ k) + q ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ (p * q) * (sigmaPE q k * p ^ k) + p ^ (k + 1) := Nat.add_le_add hm hpow
      _ = (q * sigmaPE q k + 1) * p ^ (k + 1) := by rw [pow_succ']; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : b * (a - 1) + b * 1 = b * ((a - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel ha] using this
  have h2 : a * (b - 1) + a = a * b := by
    have : a * (b - 1) + a * 1 = a * ((b - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel (le_trans ha hab)] using this
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
  have h2 : p * (b - 1) ≤ b * (p - 1) := ratio_le_of_le (by omega) hbp
  have h3 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p * p ^ e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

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
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private abbrev lim21 : ℕ := 10 ^ 21

private lemma prefix_ratio_bound (e19 e23 e31 e43 : ℕ) :
    1178793 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43) <
      2330084 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) := by
  have h19 := sigmaPE_mul_sub_lt (p := 19) (by decide) e19
  have h23 := sigmaPE_mul_sub_lt (p := 23) (by decide) e23
  have h31 := sigmaPE_mul_sub_lt (p := 31) (by decide) e31
  have h43 := sigmaPE_mul_sub_lt (p := 43) (by decide) e43
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h19 h23) h31) h43
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 1178793 * 320)
  have hlt : 1178793 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43) * (18 * 22 * 30 * 42) <
      2330084 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * (18 * 22 * 30 * 42) := by
    calc 1178793 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43) * (18 * 22 * 30 * 42)
        = (1178793 * 320) * ((((sigmaPE 19 e19 * 18) * (sigmaPE 23 e23 * 22)) *
            (sigmaPE 31 e31 * 30)) * (sigmaPE 43 e43 * 42)) := by ring
      _ < (1178793 * 320) * ((((19 * 19 ^ e19) * (23 * 23 ^ e23)) *
            (31 * 31 ^ e31)) * (43 * 43 ^ e43)) := hsc
      _ = 2330084 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * (18 * 22 * 30 * 42) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma abundance_product_bound {e19 e23 e31 e43 p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (1178793 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (2330084 * b1 * b2 * b3 * b4) := by
  have hp := prefix_ratio_bound e19 e23 e31 e43
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp ht1) ht2) ht3) ht4
  calc (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (1178793 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = ((((1178793 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43)) *
          (sigmaPE p1 a1 * (b1 - 1))) * (sigmaPE p2 a2 * (b2 - 1))) *
          (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1)) := by ring
    _ < ((((2330084 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43)) *
          (p1 ^ a1 * b1)) * (p2 ^ a2 * b2)) *
          (p3 ^ a3 * b3)) * (p4 ^ a4 * b4) := hm
    _ = (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2330084 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_general {e19 e23 e31 e43 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 342 ∧
    15 * (320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e19 := e19) (e23 := e23) (e31 := e31) (e43 := e43)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 342) (b2 := 344) (b3 := 346) (b4 := 348)
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    have hconst : 2330084 * 342 * 344 * 346 * 348 ≤ 2 * (1178793 * 341 * 343 * 345 * 347) := by decide
    have hlt : sn * (1178793 * 341 * 343 * 345 * 347) < (2 * n) * (1178793 * 341 * 343 * 345 * 347) := by
      calc sn * (1178793 * 341 * 343 * 345 * 347)
          < n * (2330084 * 342 * 344 * 346 * 348) := hprod
        _ ≤ n * (2 * (1178793 * 341 * 343 * 345 * 347)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1178793 * 341 * 343 * 345 * 347) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e19 := e19) (e23 := e23) (e31 := e31) (e43 := e43)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 83) (b2 := 89) (b3 := 97) (b4 := 101)
      (by decide) (by decide) (by decide) (by decide)
      hp1_83 hp2_89 hp3_97 hp4_101
    have hconst : 15 * (2330084 * 83 * 89 * 97 * 101) ≤ 31 * (1178793 * 82 * 88 * 96 * 100) := by decide
    have hlt : (15 * sn) * (1178793 * 82 * 88 * 96 * 100) <
        (31 * n) * (1178793 * 82 * 88 * 96 * 100) := by
      calc (15 * sn) * (1178793 * 82 * 88 * 96 * 100)
          = 15 * (sn * (1178793 * 82 * 88 * 96 * 100)) := by ring
        _ < 15 * (n * (2330084 * 83 * 89 * 97 * 101)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (15 * (2330084 * 83 * 89 * 97 * 101)) := by ring
        _ ≤ n * (31 * (1178793 * 82 * 88 * 96 * 100)) := Nat.mul_le_mul_left n hconst
        _ = (31 * n) * (1178793 * 82 * 88 * 96 * 100) := by ring
    have h15 : 15 * sn < 31 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 15 * (sn - 2 * n) + 15 * (2 * n) = 15 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h31 : 31 * n = n + 15 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h31]; exact h15)

/- ### Part 2: Interval coverage engine and double-inductive + six-lift closure of `Δ ≥ 19` -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: rest => if iv.1 ≤ x.1 then iv :: x :: rest else x :: insertIv iv rest

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
    if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 b.2) rest
    else
      cur :: coalesceGo b rest

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => coalesceGo a rest

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: rest => stepIvs x (buildIvs rest)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t)
    (h : ValidIvs L ivs) : ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hiv
  | cons y rest ih =>
    intro x hx; simp only [insertIv] at hx; split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiv
      · exact h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h x (List.mem_cons_self ..)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (rest : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L rest → ValidIvs L (coalesceGo cur rest)
  | [], cur, hcur, _ => by
    intro x hx; simp only [coalesceGo, List.mem_singleton] at hx; subst hx; exact hcur
  | b :: rest, cur, hcur, hrest => by
    simp only [coalesceGo]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply validIvs_coalesceGo rest (cur.1, max cur.2 b.2)
      · intro t ht1 ht2
        by_cases htb : t ≤ cur.2
        · exact hcur t ht1 htb
        · have ht_lo : b.1 ≤ t := by omega
          have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
          exact hrest b (List.mem_cons_self ..) t ht_lo ht_hi
      · exact fun z hz => hrest z (List.mem_cons_of_mem _ hz)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcur
      · exact validIvs_coalesceGo rest b
          (hrest b (List.mem_cons_self ..))
          (fun z hz => hrest z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesce {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), ValidIvs L ivs → ValidIvs L (coalesce ivs)
  | [], _ => fun _ hx => by simp [coalesce] at hx
  | a :: rest, h =>
    validIvs_coalesceGo rest a
      (h a (List.mem_cons_self ..)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro iv hiv t ht1 ht2
    rcases List.mem_singleton.mp hiv with rfl
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hcons : ValidIvs (x :: rest) (buildIvs rest) := by
      intro iv hiv t ht1 ht2
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    have hfold : ∀ (src acc : List (ℕ × ℕ)),
        ValidIvs rest src → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (src.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro src
      induction src with
      | nil => intro acc _ hacc; exact hacc
      | cons iv src' ihs =>
        intro acc hsrc hacc
        apply ihs _ (fun z hz => hsrc z (List.mem_cons_of_mem _ hz))
        apply validIvs_insertIv _ hacc
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hsrc iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.sum_cons]; omega
    exact validIvs_coalesce _ (hfold (buildIvs rest) (buildIvs rest) ih hcons)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  rw [coversInterval, List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t
    (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => by rw [List.mem_toFinset] at hx ⊢; exact hsub.subset hx, ?_⟩
  simpa [hsum] using List.sum_toFinset id (hnd.sublist hsub)

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hb hab)⟩

private lemma cover_insert_disjoint {S : Finset ℕ} {L R x : ℕ}
    (hx : x ∉ S) (hgap : L + x ≤ R + 1)
    (hcov : ∀ t, L ≤ t → t ≤ R → ∃ T ⊆ S, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ R + x → ∃ T ⊆ insert x S, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ R
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    have hxT : x ∉ T := fun h => hx (hT h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hxT, hs]; omega

private def stepsOk (slack : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest => decide (c ≤ slack) && stepsOk (slack + c) rest

private lemma cover_insert_scaled_list {L q : ℕ} (hq : 0 < q) :
    ∀ (cs : List ℕ) (S : Finset ℕ) (R slack : ℕ),
      cs.Nodup → (∀ c ∈ cs, q * c ∉ S) →
      q * slack + L ≤ R + 1 → stepsOk slack cs = true →
      (∀ t, L ≤ t → t ≤ R → ∃ T ⊆ S, ∑ d ∈ T, d = t) →
      ∃ S' : Finset ℕ, (∀ d ∈ S', d ∈ S ∨ ∃ c ∈ cs, d = q * c) ∧
        (∀ t, L ≤ t → t ≤ R + q * cs.sum → ∃ T ⊆ S', ∑ d ∈ T, d = t)
  | [], S, R, _, _, _, _, _, hcov =>
    ⟨S, fun _ hd => Or.inl hd, by simpa using hcov⟩
  | c :: rest, S, R, slack, hnd, hnot, hslack, hok, hcov => by
    simp only [stepsOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [List.nodup_cons] at hnd
    have hgap : L + q * c ≤ R + 1 := by
      have h1 : q * c ≤ q * slack := Nat.mul_le_mul_left q hok.1
      omega
    have hcov1 := cover_insert_disjoint (hnot c (List.mem_cons_self ..)) hgap hcov
    have hnot1 : ∀ c' ∈ rest, q * c' ∉ insert (q * c) S := by
      intro c' hc' hmem
      rcases Finset.mem_insert.mp hmem with heq | hS
      · exact hnd.1 (Nat.mul_left_cancel hq heq ▸ hc')
      · exact hnot c' (List.mem_cons_of_mem c hc') hS
    have hslack1 : q * (slack + c) + L ≤ (R + q * c) + 1 := by
      rw [Nat.mul_add]; omega
    obtain ⟨S', hS', hcov'⟩ := cover_insert_scaled_list hq rest (insert (q * c) S)
      (R + q * c) (slack + c) hnd.2 hnot1 hslack1 hok.2 hcov1
    refine ⟨S', ?_, ?_⟩
    · intro d hd
      rcases hS' d hd with h1 | ⟨c', hc', rfl⟩
      · rcases Finset.mem_insert.mp h1 with rfl | hS
        · exact Or.inr ⟨c, List.mem_cons_self .., rfl⟩
        · exact Or.inl hS
      · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', rfl⟩
    · intro t ht1 ht2
      have heq : R + q * (c :: rest).sum = R + q * c + q * rest.sum := by
        simp only [List.sum_cons, Nat.mul_add]; omega
      rw [heq] at ht2
      exact hcov' t ht1 ht2

private def div82593Prop : List ℕ :=
  [27531, 11799, 9177, 4347, 3933, 3591, 3059, 1449, 1311, 1197, 621, 513, 483, 437, 399, 207, 189, 171, 161, 133, 69, 63, 57, 27, 23, 21, 19, 9, 7, 3, 1]

private lemma div82593Prop_nodup : div82593Prop.Nodup := by decide

private lemma div82593Prop_mem_proper :
    ∀ d ∈ div82593Prop, d ∣ 82593 ∧ d < 82593 := by
  have hall : div82593Prop.all (fun d => decide (82593 % d == 0) && decide (d < 82593)) = true := by decide
  intro d hd
  have h := (List.all_eq_true.mp hall) d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma div82593Prop_cov : coversInterval div82593Prop 19 70988 = true := by decide

private def cs19 : List ℕ := [1, 3, 7, 9, 21, 23, 27, 63, 69, 161, 189, 207, 483, 621, 1449]
private def cs23 : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57, 63, 133, 171, 189, 399, 513, 1197]

private lemma cs19_nodup : cs19.Nodup := by decide
private lemma cs19_sum : cs19.sum = 3333 := by decide
private lemma cs19_steps : stepsOk 3 cs19 = true := by decide
private lemma cs19_proper : ∀ c ∈ cs19, c ∣ 4347 ∧ c < 4347 := by
  have hall : cs19.all (fun c => decide (4347 % c == 0) && decide (c < 4347)) = true := by decide
  intro c hc
  have h := (List.all_eq_true.mp hall) c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cs23_nodup : cs23.Nodup := by decide
private lemma cs23_sum : cs23.sum = 2809 := by decide
private lemma cs23_steps : stepsOk 3 cs23 = true := by decide
private lemma cs23_proper : ∀ c ∈ cs23, c ∣ 3591 ∧ c < 3591 := by
  have hall : cs23.all (fun c => decide (3591 % c == 0) && decide (c < 3591)) = true := by decide
  intro c hc
  have h := (List.all_eq_true.mp hall) c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private lemma cover_base_19 (k : ℕ) :
    ∃ (S : Finset ℕ) (R : ℕ),
      (∀ d ∈ S, d ∣ 189 * 19 ^ (k + 1) * 23 ∧ d < 189 * 19 ^ (k + 1) * 23) ∧
      70988 ≤ R ∧ 3518 * 19 ^ (k + 1) + 18 ≤ R ∧
      (∀ t, 19 ≤ t → t ≤ R → ∃ T ⊆ S, ∑ d ∈ T, d = t) := by
  induction k with
  | zero =>
    refine ⟨div82593Prop.toFinset, 70988, ?_, le_rfl, by decide, ?_⟩
    · intro d hd
      rw [List.mem_toFinset] at hd
      exact div82593Prop_mem_proper d hd
    · exact finset_cover_of_coversInterval div82593Prop_nodup div82593Prop_cov
  | succ k ih =>
    obtain ⟨S, R, hS, hR_lo, hR_inv, hcov⟩ := ih
    set q := 19 ^ (k + 2)
    have hq_eq : q = 19 * 19 ^ (k + 1) := by dsimp only [q]; rw [pow_succ']
    have hq_pos : 0 < q := pow_pos (by decide) _
    have hnd : ¬ q ∣ 189 * 19 ^ (k + 1) * 23 := by
      intro hdvd
      have h1 : 19 ^ (k + 1) * 19 ∣ 19 ^ (k + 1) * 4347 := by
        simpa [show 19 ^ (k + 1) * 19 = q by rw [hq_eq]; ring,
               show 19 ^ (k + 1) * 4347 = 189 * 19 ^ (k + 1) * 23 by ring] using hdvd
      have h19 : 19 ∣ 4347 := (mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 19) (k + 1)).ne').mp h1
      exact absurd h19 (by decide)
    have hnot : ∀ c ∈ cs19, q * c ∉ S := fun c _ hmem =>
      hnd (dvd_trans ⟨c, rfl⟩ (hS _ hmem).1)
    obtain ⟨S', hS', hcov'⟩ := cover_insert_scaled_list hq_pos cs19 S R 3
      cs19_nodup hnot (by omega) cs19_steps hcov
    rw [cs19_sum] at hcov'
    refine ⟨S', R + q * 3333, ?_, by omega, by omega, hcov'⟩
    intro d hd
    have hM_eq : 189 * 19 ^ (k + 1 + 1) * 23 = q * 4347 := by dsimp only [q]; ring
    have hM_mul : 189 * 19 ^ (k + 1 + 1) * 23 = (189 * 19 ^ (k + 1) * 23) * 19 := by rw [pow_succ]; ring
    rcases hS' d hd with h1 | ⟨c, hc, rfl⟩
    · obtain ⟨hd1, hd2⟩ := hS d h1
      exact ⟨dvd_trans hd1 ⟨19, hM_mul⟩, by rw [hM_mul]; omega⟩
    · obtain ⟨hc1, hc2⟩ := cs19_proper c hc
      exact ⟨by rw [hM_eq]; exact mul_dvd_mul_left q hc1, by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_left hc2 hq_pos⟩

private lemma cover_base_19_23 (k19 k23 : ℕ) :
    ∃ (S : Finset ℕ) (R : ℕ),
      (∀ d ∈ S, d ∣ 189 * 19 ^ (k19 + 1) * 23 ^ (k23 + 1) ∧ d < 189 * 19 ^ (k19 + 1) * 23 ^ (k23 + 1)) ∧
      70988 ≤ R ∧ 2906 * 19 ^ k19 * 23 ^ (k23 + 1) + 18 ≤ R ∧
      (∀ t, 19 ≤ t → t ≤ R → ∃ T ⊆ S, ∑ d ∈ T, d = t) := by
  induction k23 with
  | zero =>
    obtain ⟨S, R, hS, hR_lo, hR_inv, hcov⟩ := cover_base_19 k19
    refine ⟨S, R, ?_, hR_lo, ?_, hcov⟩
    · simpa [pow_one] using hS
    · have h1 : 19 ^ (k19 + 1) = 19 * 19 ^ k19 := pow_succ' 19 k19
      have h2 : 2906 * 19 ^ k19 * 23 ^ 1 = 66838 * 19 ^ k19 := by ring
      have h3 : 3518 * 19 ^ (k19 + 1) = 66842 * 19 ^ k19 := by rw [h1]; ring
      omega
  | succ k ih =>
    obtain ⟨S, R, hS, hR_lo, hR_inv, hcov⟩ := ih
    set q := 19 ^ k19 * 23 ^ (k + 2)
    have hq_eq : q = 23 * (19 ^ k19 * 23 ^ (k + 1)) := by dsimp only [q]; rw [pow_succ']; ring
    have hq_pos : 0 < q := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
    have hnd : ¬ q ∣ 189 * 19 ^ (k19 + 1) * 23 ^ (k + 1) := by
      intro hdvd
      have h23d : 23 ^ (k + 2) ∣ 189 * 19 ^ (k19 + 1) * 23 ^ (k + 1) :=
        dvd_trans ⟨19 ^ k19, by dsimp only [q]; ring⟩ hdvd
      have h1 : 23 ^ (k + 1) * 23 ∣ 23 ^ (k + 1) * (189 * 19 ^ (k19 + 1)) := by
        simpa [pow_succ, mul_comm, mul_assoc] using h23d
      have h23 : 23 ∣ 189 * 19 ^ (k19 + 1) :=
        (mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 23) (k + 1)).ne').mp h1
      rcases (by decide : Nat.Prime 23).dvd_mul.mp h23 with h189 | h19p
      · exact absurd h189 (by decide)
      · exact absurd ((by decide : Nat.Prime 23).dvd_of_dvd_pow h19p) (by decide)
    have hnot : ∀ c ∈ cs23, q * c ∉ S := fun c _ hmem =>
      hnd (dvd_trans ⟨c, rfl⟩ (hS _ hmem).1)
    have hR_inv' : 2906 * (19 ^ k19 * 23 ^ (k + 1)) + 18 ≤ R := by simpa [mul_assoc] using hR_inv
    obtain ⟨S', hS', hcov'⟩ := cover_insert_scaled_list hq_pos cs23 S R 3
      cs23_nodup hnot (by omega) cs23_steps hcov
    rw [cs23_sum] at hcov'
    refine ⟨S', R + q * 2809, ?_, by omega, ?_, hcov'⟩
    · intro d hd
      have hM_eq : 189 * 19 ^ (k19 + 1) * 23 ^ (k + 1 + 1) = q * 3591 := by
        dsimp only [q]; rw [pow_succ' 19 k19]; ring
      have hM_mul : 189 * 19 ^ (k19 + 1) * 23 ^ (k + 1 + 1) = (189 * 19 ^ (k19 + 1) * 23 ^ (k + 1)) * 23 := by
        rw [pow_succ]; ring
      rcases hS' d hd with h1 | ⟨c, hc, rfl⟩
      · obtain ⟨hd1, hd2⟩ := hS d h1
        exact ⟨dvd_trans hd1 ⟨23, hM_mul⟩, by rw [hM_mul]; omega⟩
      · obtain ⟨hc1, hc2⟩ := cs23_proper c hc
        exact ⟨by rw [hM_eq]; exact mul_dvd_mul_left q hc1, by rw [hM_eq]; exact Nat.mul_lt_mul_of_pos_left hc2 hq_pos⟩
    · have hinv : 2906 * 19 ^ k19 * 23 ^ (k + 1 + 1) = 2906 * q := by dsimp only [q]; ring
      omega

private lemma cover_mul_prime_pow_gen {m q L U L0 : ℕ} {B : Finset ℕ}
    (hm : 0 < m) (hq : 2 ≤ q)
    (hB_sub : ∀ b ∈ B, b ∣ m ∧ ¬ q ∣ b)
    (hB_cov : ∀ r, L0 ≤ r → r ≤ L0 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hU_lo : L0 + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    intro t ht1 ht2; simp only [pow_zero, mul_one] at ht2 ⊢; exact hcov t ht1 ht2
  | succ j ih =>
    set m' := m * q ^ j
    set U' := U * q ^ j
    have hm'_pos : 0 < m' := Nat.mul_pos hm (pow_pos (by omega) j)
    have hmq_eq : m * q ^ (j + 1) = m' * q := by dsimp only [m']; rw [pow_succ]; ring
    have hUq_eq : U * q ^ (j + 1) = U' * q := by dsimp only [U']; rw [pow_succ]; ring
    have hU_le_U' : U ≤ U' := Nat.le_mul_of_pos_right U (pow_pos (by omega) j)
    rw [hmq_eq, hUq_eq]
    intro t ht1 ht2
    by_cases hle : t ≤ U'
    · obtain ⟨T, hT, hsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm'_pos (by omega)) ⟨q, rfl⟩), hsum⟩
    · have ht_gt : U' + 1 ≤ t := by omega
      have ht_ge_L0 : L0 + q * L ≤ t := le_trans hU_lo (le_trans (Nat.add_le_add_right hU_le_U' 1) ht_gt)
      set b := (t - L0) / q
      set r := t - q * b
      have hqb_le : q * b ≤ t - L0 := Nat.mul_div_le (t - L0) q
      have hr_lo : L0 ≤ r := by omega
      have hr_hi : r ≤ L0 + q - 1 := by
        have hmod := Nat.div_add_mod (t - L0) q
        have hmlt : (t - L0) % q < q := Nat.mod_lt _ (by omega)
        have : r = L0 + (t - L0) % q := by dsimp only [r, b]; omega
        omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L0 := by omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
      have hb_hi : b ≤ U' := by
        have h1 : t - L0 ≤ U' * q := by omega
        exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact h1)
      obtain ⟨T1, hT1, hsum1⟩ := hB_cov r hr_lo hr_hi
      obtain ⟨T2, hT2, hsum2⟩ := ih b hb_lo hb_hi
      set T2' := T2.image (q * ·)
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact (hB_sub _ (hT1 hx1)).2 ⟨y, rfl⟩
      have hT1_sub : T1 ⊆ (m' * q).properDivisors := by
        intro x hx
        have hxB := hB_sub x (hT1 hx)
        rw [Nat.mem_properDivisors]
        have hdvd_m' : x ∣ m' := dvd_trans hxB.1 ⟨q ^ j, rfl⟩
        refine ⟨dvd_trans hdvd_m' ⟨q, rfl⟩, ?_⟩
        have hx_le : x ≤ m' := Nat.le_of_dvd hm'_pos hdvd_m'
        have hm'_lt : m' < m' * q := lt_mul_of_one_lt_right hm'_pos (by omega)
        exact lt_of_le_of_lt hx_le hm'_lt
      have hT2'_sub : T2' ⊆ (m' * q).properDivisors := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hy' := Nat.mem_properDivisors.mp (hT2 hy)
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rcases hy'.1 with ⟨c, hc⟩
          exact ⟨c, by rw [hc]; ring⟩
        · calc q * y < q * m' := Nat.mul_lt_mul_of_pos_left hy'.2 (by omega)
            _ = m' * q := mul_comm q m'
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hsum1]
      have hsum2' : ∑ d ∈ T2', d = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hxy)]
        rw [← Finset.mul_sum, hsum2]
      rw [hsum2']; omega

private lemma prime_not_dvd_pow_list {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime ∧ x.1 < q) →
      ¬ q ∣ (L.map fun x => x.1 ^ x.2).prod
  | [], _ => by simp [hq.not_dvd_one]
  | (p, e) :: rest, h => by
    rw [List.map_cons, List.prod_cons, hq.dvd_mul]
    rintro (h1 | h2)
    · have hp := h (p, e) (List.mem_cons_self ..)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have := (Nat.prime_dvd_prime_iff_eq hq hp.1).mp hqp; omega
    · exact prime_not_dvd_pow_list hq (fun r hr => h r (List.mem_cons_of_mem _ hr)) h2

private lemma case_large_delta {e19 e23 e31 e43 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (_ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_83 : 83 ≤ p1) (hp1_hi : p1 < 342)
    (hp2_89 : 89 ≤ p2) (hp2_hi : p2 < 4782)
    (hp3_97 : 97 ≤ p3) (hp3_hi : p3 < 35065)
    (hp4_hi : p4 < 12676133)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hDel_lt : 15 * Δ < n) (hDel_ge : 19 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  set M0 := 189 * 19 ^ e19 * 23 ^ e23
  have hM0_pos : 0 < M0 := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos (by decide) _)
  obtain ⟨S0, U0, hS0, hU0_lo, hU0_inv, hcovS0⟩ := cover_base_19_23 (e19 - 1) (e23 - 1)
  have he19_eq : e19 - 1 + 1 = e19 := by omega
  have he23_eq : e23 - 1 + 1 = e23 := by omega
  have hM0_v : 189 * 19 ^ (e19 - 1 + 1) * 23 ^ (e23 - 1 + 1) = M0 := by dsimp only [M0]; rw [he19_eq, he23_eq]
  rw [hM0_v] at hS0
  have hU0_rat : 4 * M0 ≤ 5 * U0 := by
    have h1 : M0 = 3591 * (19 ^ (e19 - 1) * 23 ^ (e23 - 1 + 1)) := by
      rw [← hM0_v, pow_succ' 19 (e19 - 1)]; ring
    have hU0_inv' : 2906 * (19 ^ (e19 - 1) * 23 ^ (e23 - 1 + 1)) + 18 ≤ U0 := by
      simpa [mul_assoc] using hU0_inv
    omega
  have hcov0 : ∀ t, 19 ≤ t → t ≤ U0 → ∃ T ⊆ M0.properDivisors, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    obtain ⟨T, hT, hs⟩ := hcovS0 t ht1 ht2
    exact ⟨T, fun x hx => Nat.mem_properDivisors.mpr (hS0 x (hT hx)), hs⟩
  have h31_nd : ¬ 31 ∣ M0 := by
    have hL := prime_not_dvd_pow_list (q := 31) (by decide)
      (L := [(3, 3), (7, 1), (19, e19), (23, e23)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩))
    convert hL using 2; dsimp only [M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov1 := cover_mul_prime_pow_gen (m := M0) (q := 31) (L := 19) (U := U0) (L0 := 19)
    (B := M0.properDivisors) hM0_pos (by decide)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => h31_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov0 r hr1 (by omega)) (by omega) hcov0 e31
  set M1 := M0 * 31 ^ e31
  set U1 := U0 * 31 ^ e31
  have h31_ge : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he31
  have hM1_pos : 0 < M1 := Nat.mul_pos hM0_pos (pow_pos (by decide) _)
  have hU1_ge : 2200628 ≤ U1 := le_trans (by norm_num) (Nat.mul_le_mul hU0_lo h31_ge)
  have h43_nd : ¬ 43 ∣ M1 := by
    have hL := prime_not_dvd_pow_list (q := 43) (by decide)
      (L := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩))
    convert hL using 2; dsimp only [M1, M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov2 := cover_mul_prime_pow_gen (m := M1) (q := 43) (L := 19) (U := U1) (L0 := 19)
    (B := M1.properDivisors) hM1_pos (by decide)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => h43_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov1 r hr1 (by omega)) (by omega) hcov1 e43
  set M2 := M1 * 43 ^ e43
  set U2 := U1 * 43 ^ e43
  have h43_ge : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (pow_pos (by decide) _)
  have hU2_ge : 94627004 ≤ U2 := le_trans (by norm_num) (Nat.mul_le_mul hU1_ge h43_ge)
  have hp1_nd : ¬ p1 ∣ M2 := by
    have hL := prime_not_dvd_pow_list hp1_p
      (L := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by omega⟩))
    convert hL using 2; dsimp only [M2, M1, M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov3 := cover_mul_prime_pow_gen (m := M2) (q := p1) (L := 19) (U := U2) (L0 := 19)
    (B := M2.properDivisors) hM2_pos (by omega)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => hp1_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov2 r hr1 (by omega)) (by omega) hcov2 a1
  set M3 := M2 * p1 ^ a1
  set U3 := U2 * p1 ^ a1
  have hp1a_ge : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (pow_pos hp1_p.pos _)
  have hU3_ge : 7854041332 ≤ U3 := le_trans (by norm_num) (Nat.mul_le_mul hU2_ge hp1a_ge)
  have hp2_nd : ¬ p2 ∣ M3 := by
    have hL := prime_not_dvd_pow_list hp2_p
      (L := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · exact ⟨hp1_p, by omega⟩)
    convert hL using 2; dsimp only [M3, M2, M1, M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov4 := cover_mul_prime_pow_gen (m := M3) (q := p2) (L := 19) (U := U3) (L0 := 19)
    (B := M3.properDivisors) hM3_pos (by omega)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => hp2_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov3 r hr1 (by omega)) (by omega) hcov3 a2
  set M4 := M3 * p2 ^ a2
  set U4 := U3 * p2 ^ a2
  have hp2a_ge : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hM4_pos : 0 < M4 := Nat.mul_pos hM3_pos (pow_pos hp2_p.pos _)
  have hU4_ge : 699009678548 ≤ U4 := le_trans (by norm_num) (Nat.mul_le_mul hU3_ge hp2a_ge)
  have hp3_nd : ¬ p3 ∣ M4 := by
    have hL := prime_not_dvd_pow_list hp3_p
      (L := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1), (p2, a2)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · exact ⟨hp1_p, by omega⟩
        · exact ⟨hp2_p, by omega⟩)
    convert hL using 2; dsimp only [M4, M3, M2, M1, M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov5 := cover_mul_prime_pow_gen (m := M4) (q := p3) (L := 19) (U := U4) (L0 := 19)
    (B := M4.properDivisors) hM4_pos (by omega)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => hp3_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov4 r hr1 (by omega)) (by omega) hcov4 a3
  set M5 := M4 * p3 ^ a3
  set U5 := U4 * p3 ^ a3
  have hp3a_ge : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have hM5_pos : 0 < M5 := Nat.mul_pos hM4_pos (pow_pos hp3_p.pos _)
  have hU5_ge : 67803938819156 ≤ U5 := le_trans (by norm_num) (Nat.mul_le_mul hU4_ge hp3a_ge)
  have hp4_nd : ¬ p4 ∣ M5 := by
    have hL := prime_not_dvd_pow_list hp4_p
      (L := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1), (p2, a2), (p3, a3)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · dsimp only; exact ⟨by decide, by omega⟩
        · exact ⟨hp1_p, by omega⟩
        · exact ⟨hp2_p, by omega⟩
        · exact ⟨hp3_p, by omega⟩)
    convert hL using 2; dsimp only [M5, M4, M3, M2, M1, M0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov6 := cover_mul_prime_pow_gen (m := M5) (q := p4) (L := 19) (U := U5) (L0 := 19)
    (B := M5.properDivisors) hM5_pos (by omega)
    (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun h => hp4_nd (dvd_trans h (Nat.mem_properDivisors.mp hb).1)⟩)
    (fun r hr1 hr2 => hcov5 r hr1 (by omega)) (by omega) hcov5 a4
  have hM6_eq : M5 * p4 ^ a4 = n := by dsimp only [M5, M4, M3, M2, M1, M0]; rw [hn_eq]
  rw [hM6_eq] at hcov6
  have hDel_le : Δ ≤ U5 * p4 ^ a4 := by
    have hU6_rat : 4 * n ≤ 5 * (U5 * p4 ^ a4) := by
      have hsc := Nat.mul_le_mul_right (31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) hU0_rat
      calc 4 * n
          = (4 * M0) * (31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
              rw [hn_eq]; dsimp only [M0]; ring
        _ ≤ (5 * U0) * (31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hsc
        _ = 5 * (U5 * p4 ^ a4) := by dsimp only [U5, U4, U3, U2, U1]; ring
    omega
  exact hcov6 Δ hDel_ge hDel_le

/- ### Part 3: Unified 67-tuple gap-free prime-block kernel certificate for `Δ ∈ {2, 6, 14, 18}` -/

private def trialDiv (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialDiv n (d + 2) fuel

private def isPrimeNat (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialDiv n 3 n

private lemma trialDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (fuel d : ℕ), 2 ≤ d → trialDiv p d fuel = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    simp only [trialDiv]
    split
    · rfl
    · next hle =>
      split
      · next hmod =>
        exfalso
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · omega
        · subst hself; nlinarith [hp.two_le]
      · exact trialDiv_of_prime hp fuel (d + 2) (by omega)

private lemma isPrimeNat_of_prime {p : ℕ} (hp : p.Prime) : isPrimeNat p = true := by
  simp only [isPrimeNat]
  have h2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [h2, ↓reduceIte]
  by_cases hp2 : p = 2
  · subst hp2; decide
  · have hbeq : (p == 2) = false := beq_false_of_ne hp2
    have hmod : (p % 2 == 0) = false := by
      cases h : p % 2 with
      | zero =>
        exfalso
        have h2d : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
        rcases hp.eq_one_or_self_of_dvd 2 h2d with h1 | hself
        · omega
        · exact hp2 hself.symm
      | succ k => simp
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hmod]
    exact trialDiv_of_prime hp p 3 (by decide)

private def allGap (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | cur, k + 1 => !f cur && allGap f (cur + 1) k

private lemma allGap_sound {f : ℕ → Bool} :
    ∀ (k cur : ℕ), allGap f cur k = true → ∀ x, cur ≤ x → x < cur + k → f x = false
  | 0, cur, _, x, h1, h2 => by omega
  | k + 1, cur, h, x, h1, h2 => by
    simp only [allGap, Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases heq : x = cur
    · subst heq; exact h.1
    · exact allGap_sound k (cur + 1) h.2 x (by omega) (by omega)

private def checkBlockComplete (f : ℕ → Bool) : ℕ → List ℕ → Option ℕ
  | cur, [] => some cur
  | cur, a :: rest =>
    if cur ≤ a && allGap f cur (a - cur) then checkBlockComplete f (a + 1) rest
    else none

private def checkBlocksComplete (f : ℕ → Bool) : ℕ → List (List ℕ) → Option ℕ
  | cur, [] => some cur
  | cur, blk :: rest =>
    match checkBlockComplete f cur blk with
    | none => none
    | some cur' => checkBlocksComplete f cur' rest

private def powA (p a : ℕ) : ℕ :=
  if a == 1 then p else if a == 2 then p * p else p * p * p

private def sigA (p a : ℕ) : ℕ :=
  if a == 1 then p + 1 else if a == 2 then p * p + p + 1 else (p + 1) * (p * p + 1)

private lemma powA_eq {p a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) : powA p a = p ^ a := by
  interval_cases a <;> (simp [powA]; try ring)

private lemma sigA_eq {p a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) : sigA p a = sigmaPE p a := by
  interval_cases a <;> (simp [sigA, sigmaPE]; try ring)

private def p1Blocks : List (List ℕ) := [
  [83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181],
  [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]
]
private def p2Blocks : List (List ℕ) := [
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191],
  [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307],
  [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431],
  [433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563],
  [569]
]
private def p3Blocks : List (List ℕ) := [
  [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251],
  [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433],
  [439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619],
  [631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827],
  [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033],
  [1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249],
  [1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481],
  [1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693],
  [1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931],
  [1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143],
  [2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383],
  [2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657],
  [2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851],
  [2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119],
  [3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361],
  [3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607],
  [3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851],
  [3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093],
  [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349],
  [4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621],
  [4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889],
  [4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113],
  [5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413],
  [5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653],
  [5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879],
  [5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173],
  [6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397],
  [6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701],
  [6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961],
  [6967, 6971, 6977, 6983, 6991, 6997]
]

private lemma p1Blocks_complete :
    checkBlocksComplete isPrimeNat 83 p1Blocks = some 270 := by decide
private lemma p2Blocks_complete :
    checkBlocksComplete isPrimeNat 89 p2Blocks = some 570 := by decide
private lemma p3Blocks_complete :
    checkBlocksComplete isPrimeNat 97 p3Blocks = some 6998 := by decide

private def badSmall (sp : ℕ) : Bool :=
  sp % 19 == 0 || sp % 23 == 0 || sp % 31 == 0 || sp % 43 == 0

private def badAcc (s : ℕ) : Bool :=
  s % 27 == 0 || s % 21 == 0

private def qrMasks : List (ℕ × ℕ) := [(5, 19), (7, 23), (11, 571), (13, 5659), (17, 107287), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791), (37, 96068509339), (41, 1870503675703), (43, 3678700564051), (47, 4626135339999)]

private lemma qrMasks_valid :
    qrMasks.all (fun x => decide (0 < x.1) && (List.range x.1).all (fun r => Nat.testBit x.2 ((r * r) % x.1))) = true := by
  decide

private def qrReject (disc : ℕ) : Bool :=
  qrMasks.any (fun x => !Nat.testBit x.2 (disc % x.1))

private lemma qrReject_sound {r : ℕ} (h : qrReject (r * r) = true) : False := by
  rw [qrReject, List.any_eq_true] at h
  obtain ⟨⟨m, mask⟩, hmem, hbit⟩ := h
  have hv := (List.all_eq_true.mp qrMasks_valid) (m, mask) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
  have hrm : r % m < m := Nat.mod_lt r hv.1
  have htrue := hv.2 (r % m) hrm
  have hmod : (r * r) % m = ((r % m) * (r % m)) % m := by rw [Nat.mul_mod]
  rw [hmod, htrue] at hbit
  exact absurd hbit (by decide)

private def checkOneDelta (M sM a4 d : ℕ) : Bool :=
  let D := 2 * M - sM
  if a4 == 1 then (sM - d) % D != 0
  else if a4 == 2 then qrReject (sM * sM + 4 * D * (sM - d))
  else false

private def checkOneP3 (M sM a4 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else if badAcc sM then true
  else
    let ok2  := if sM % 3 != 0 && sM % 7 != 0 then checkOneDelta M sM a4 2 else true
    let ok6  := if sM % 9 != 0 && sM % 7 != 0 then checkOneDelta M sM a4 6 else true
    let ok14 := if sM % 3 != 0 then checkOneDelta M sM a4 14 else true
    let ok18 := if sM % 27 != 0 && sM % 7 != 0 then checkOneDelta M sM a4 18 else true
    ok2 && ok6 && ok14 && ok18

private def checkP3Block (m2 s2 a3 a4 p2 : ℕ) : List ℕ → ℕ
  | [] => 1
  | q :: rest =>
    if q ≤ p2 then checkP3Block m2 s2 a3 a4 p2 rest
    else
      let M := m2 * powA q a3
      let sp := sigA q a3
      let sM := s2 * sp
      if lim21 ≤ M * powA (q + 2) a4 then 2
      else if sM * sigA (q + 2) a4 ≤ 2 * M * powA (q + 2) a4 then 2
      else if badSmall sp then checkP3Block m2 s2 a3 a4 p2 rest
      else if checkOneP3 M sM a4 then checkP3Block m2 s2 a3 a4 p2 rest
      else 0

private def checkP3Blocks (m2 s2 a3 a4 p2 : ℕ) : List (List ℕ) → Bool
  | [] => false
  | blk :: rest =>
    let r := checkP3Block m2 s2 a3 a4 p2 blk
    if r == 2 then true
    else if r == 1 then checkP3Blocks m2 s2 a3 a4 p2 rest
    else false

private def checkP2Block (m1 s1 a2 a3 a4 p1 : ℕ) : List ℕ → ℕ
  | [] => 1
  | q :: rest =>
    if q ≤ p1 then checkP2Block m1 s1 a2 a3 a4 p1 rest
    else
      let m2 := m1 * powA q a2
      let sp := sigA q a2
      let s2 := s1 * sp
      if lim21 ≤ m2 * powA (q + 2) a3 * powA (q + 4) a4 then 2
      else if s2 * sigA (q + 2) a3 * sigA (q + 4) a4 ≤ 2 * m2 * powA (q + 2) a3 * powA (q + 4) a4 then 2
      else if badSmall sp || 2 * m2 ≤ s2 || badAcc s2 then checkP2Block m1 s1 a2 a3 a4 p1 rest
      else if checkP3Blocks m2 s2 a3 a4 q p3Blocks then checkP2Block m1 s1 a2 a3 a4 p1 rest
      else 0

private def checkP2Blocks (m1 s1 a2 a3 a4 p1 : ℕ) : List (List ℕ) → Bool
  | [] => false
  | blk :: rest =>
    let r := checkP2Block m1 s1 a2 a3 a4 p1 blk
    if r == 2 then true
    else if r == 1 then checkP2Blocks m1 s1 a2 a3 a4 p1 rest
    else false

private def checkP1Block (pref spref a1 a2 a3 a4 : ℕ) : List ℕ → ℕ
  | [] => 1
  | q :: rest =>
    let m1 := pref * powA q a1
    let sp := sigA q a1
    let s1 := spref * sp
    if lim21 ≤ m1 * powA (q + 2) a2 * powA (q + 4) a3 * powA (q + 6) a4 then 2
    else if s1 * sigA (q + 2) a2 * sigA (q + 4) a3 * sigA (q + 6) a4 ≤
        2 * m1 * powA (q + 2) a2 * powA (q + 4) a3 * powA (q + 6) a4 then 2
    else if badSmall sp || 2 * m1 ≤ s1 || badAcc s1 then checkP1Block pref spref a1 a2 a3 a4 rest
    else if checkP2Blocks m1 s1 a2 a3 a4 q p2Blocks then checkP1Block pref spref a1 a2 a3 a4 rest
    else 0

private def checkP1Blocks (pref spref a1 a2 a3 a4 : ℕ) : List (List ℕ) → Bool
  | [] => false
  | blk :: rest =>
    let r := checkP1Block pref spref a1 a2 a3 a4 blk
    if r == 2 then true
    else if r == 1 then checkP1Blocks pref spref a1 a2 a3 a4 rest
    else false

private def checkTuple (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (e19, e23, e31, e43, a1, a2, a3, a4) := t
  let pref := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43
  let spref := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43
  checkP1Blocks pref spref a1 a2 a3 a4 p1Blocks

private def vtC0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1, 1, 1, 1)]
private def vtC1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1, 1, 1, 2), (1, 1, 1, 1, 1, 1, 1, 3)]
private def vtC2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1, 1, 2, 1), (1, 1, 1, 1, 1, 1, 2, 2), (1, 1, 1, 1, 1, 1, 3, 1)]
private def vtC3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1, 2, 1, 1)]
private def vtC4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1, 2, 1, 2), (1, 1, 1, 1, 1, 2, 2, 1), (1, 1, 1, 1, 1, 3, 1, 1)]
private def vtC5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 2, 1, 1, 1)]
private def vtC6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 2, 1, 1, 2), (1, 1, 1, 1, 2, 1, 2, 1), (1, 1, 1, 1, 2, 2, 1, 1), (1, 1, 1, 1, 3, 1, 1, 1), (1, 1, 1, 2, 1, 1, 1, 1), (1, 1, 1, 2, 1, 1, 1, 2), (1, 1, 1, 2, 1, 1, 2, 1), (1, 1, 1, 2, 1, 2, 1, 1), (1, 1, 1, 2, 2, 1, 1, 1)]
private def vtC7 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 3, 1, 1, 1, 1), (1, 1, 1, 4, 1, 1, 1, 1)]
private def vtC8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 2, 1, 1, 1, 1, 1), (1, 1, 2, 1, 1, 1, 1, 2), (1, 1, 2, 1, 1, 1, 2, 1), (1, 1, 2, 1, 1, 2, 1, 1), (1, 1, 2, 1, 2, 1, 1, 1), (1, 1, 2, 3, 1, 1, 1, 1)]
private def vtC9 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 3, 1, 1, 1, 1, 1)]
private def vtC10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 3, 1, 1, 1, 1, 2), (1, 1, 3, 1, 1, 1, 2, 1), (1, 1, 3, 1, 1, 2, 1, 1), (1, 1, 3, 1, 2, 1, 1, 1), (1, 1, 3, 2, 1, 1, 1, 1), (1, 1, 4, 1, 1, 1, 1, 1)]
private def vtC11 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 1, 1, 1, 1, 1, 1)]
private def vtC12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 1, 1, 1, 1, 1, 2), (1, 2, 1, 1, 1, 1, 2, 1), (1, 2, 1, 1, 1, 2, 1, 1), (1, 2, 1, 1, 2, 1, 1, 1), (1, 2, 1, 3, 1, 1, 1, 1), (1, 2, 3, 1, 1, 1, 1, 1)]
private def vtC13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 3, 1, 1, 1, 1, 1, 1)]
private def vtC14 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 3, 1, 1, 1, 1, 1, 2), (1, 3, 1, 1, 1, 1, 2, 1), (1, 3, 1, 1, 1, 2, 1, 1), (1, 3, 1, 1, 2, 1, 1, 1), (1, 3, 1, 2, 1, 1, 1, 1), (1, 3, 2, 1, 1, 1, 1, 1), (1, 4, 1, 1, 1, 1, 1, 1)]
private def vtC15 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 1, 1, 1, 1, 1, 1, 1)]
private def vtC16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(2, 1, 1, 1, 1, 1, 1, 2), (2, 1, 1, 1, 1, 1, 2, 1), (2, 1, 1, 1, 1, 2, 1, 1), (2, 1, 1, 1, 2, 1, 1, 1), (2, 1, 1, 3, 1, 1, 1, 1), (2, 1, 3, 1, 1, 1, 1, 1), (2, 3, 1, 1, 1, 1, 1, 1)]
private def vtC17 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1, 1, 1, 1, 1, 1, 1)]
private def vtC18 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1, 1, 1, 1, 1, 1, 2), (3, 1, 1, 1, 1, 1, 2, 1), (3, 1, 1, 1, 1, 2, 1, 1), (3, 1, 1, 1, 2, 1, 1, 1), (3, 1, 1, 2, 1, 1, 1, 1), (3, 1, 2, 1, 1, 1, 1, 1), (3, 2, 1, 1, 1, 1, 1, 1), (4, 1, 1, 1, 1, 1, 1, 1)]

private def validTupleBlocks : List (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
  [vtC0, vtC1, vtC2, vtC3, vtC4, vtC5, vtC6, vtC7, vtC8, vtC9, vtC10, vtC11, vtC12, vtC13, vtC14, vtC15, vtC16, vtC17, vtC18]

private lemma validTupleBlocks_complete :
    ([1, 2, 3, 4] : List ℕ).all (fun e19 =>
    ([1, 2, 3, 4] : List ℕ).all (fun e23 =>
    ([1, 2, 3, 4] : List ℕ).all (fun e31 =>
    ([1, 2, 3, 4] : List ℕ).all (fun e43 =>
      let pref := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43
      if lim21 ≤ pref * 72370439 then true
      else
        let spref := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43
        if badSmall spref || badAcc spref then true
        else
          ([1, 2, 3] : List ℕ).all (fun a1 =>
          ([1, 2, 3] : List ℕ).all (fun a2 =>
          ([1, 2, 3] : List ℕ).all (fun a3 =>
          ([1, 2, 3] : List ℕ).all (fun a4 =>
            if lim21 ≤ pref * 83 ^ a1 * 89 ^ a2 * 97 ^ a3 * 101 ^ a4 then true
            else validTupleBlocks.any (fun blk => blk.contains (e19, e23, e31, e43, a1, a2, a3, a4)))))))))) = true := by
  decide

private lemma checkVT_0 : vtC0.all checkTuple = true := by decide
private lemma checkVT_1 : vtC1.all checkTuple = true := by decide
private lemma checkVT_2 : vtC2.all checkTuple = true := by decide
private lemma checkVT_3 : vtC3.all checkTuple = true := by decide
private lemma checkVT_4 : vtC4.all checkTuple = true := by decide
private lemma checkVT_5 : vtC5.all checkTuple = true := by decide
private lemma checkVT_6 : vtC6.all checkTuple = true := by decide
private lemma checkVT_7 : vtC7.all checkTuple = true := by decide
private lemma checkVT_8 : vtC8.all checkTuple = true := by decide
private lemma checkVT_9 : vtC9.all checkTuple = true := by decide
private lemma checkVT_10 : vtC10.all checkTuple = true := by decide
private lemma checkVT_11 : vtC11.all checkTuple = true := by decide
private lemma checkVT_12 : vtC12.all checkTuple = true := by decide
private lemma checkVT_13 : vtC13.all checkTuple = true := by decide
private lemma checkVT_14 : vtC14.all checkTuple = true := by decide
private lemma checkVT_15 : vtC15.all checkTuple = true := by decide
private lemma checkVT_16 : vtC16.all checkTuple = true := by decide
private lemma checkVT_17 : vtC17.all checkTuple = true := by decide
private lemma checkVT_18 : vtC18.all checkTuple = true := by decide

private lemma checkVT_all :
    ∀ blk ∈ validTupleBlocks, ∀ t ∈ blk, checkTuple t = true := by
  intro blk hblk t ht
  have h1 : blk.all checkTuple = true := by
    simp only [validTupleBlocks, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkVT_0
    · exact checkVT_1
    · exact checkVT_2
    · exact checkVT_3
    · exact checkVT_4
    · exact checkVT_5
    · exact checkVT_6
    · exact checkVT_7
    · exact checkVT_8
    · exact checkVT_9
    · exact checkVT_10
    · exact checkVT_11
    · exact checkVT_12
    · exact checkVT_13
    · exact checkVT_14
    · exact checkVT_15
    · exact checkVT_16
    · exact checkVT_17
    · exact checkVT_18
  exact (List.all_eq_true.mp h1) t ht

/- ### Part 4: Soundness of `StopP3`, `StopP2`, `StopP1` and block scanners -/

private def StopP3 (m2 s2 a3 a4 q : ℕ) : Prop :=
  lim21 ≤ m2 * q ^ a3 * (q + 2) ^ a4 ∨
  s2 * sigmaPE q a3 * sigmaPE (q + 2) a4 ≤ 2 * m2 * q ^ a3 * (q + 2) ^ a4

private lemma stopP3_mono {m2 s2 a3 a4 q p3 : ℕ} (hq : 0 < q) (hle : q ≤ p3)
    (hstop : StopP3 m2 s2 a3 a4 q) : StopP3 m2 s2 a3 a4 p3 := by
  rcases hstop with h1 | h2
  · left
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_left hle a3) (Nat.pow_le_pow_left (by omega : q + 2 ≤ p3 + 2) a4)
    calc lim21 ≤ m2 * q ^ a3 * (q + 2) ^ a4 := h1
      _ = m2 * (q ^ a3 * (q + 2) ^ a4) := by ring
      _ ≤ m2 * (p3 ^ a3 * (p3 + 2) ^ a4) := Nat.mul_le_mul_left m2 hm
      _ = m2 * p3 ^ a3 * (p3 + 2) ^ a4 := by ring
  · right
    have hr3 := sigmaPE_ratio_anti hle a3
    have hr4 := sigmaPE_ratio_anti (by omega : q + 2 ≤ p3 + 2) a4
    have hm := Nat.mul_le_mul hr3 hr4
    have hpos : 0 < q ^ a3 * (q + 2) ^ a4 := Nat.mul_pos (pow_pos hq _) (pow_pos (by omega) _)
    have hprod : (s2 * sigmaPE p3 a3 * sigmaPE (p3 + 2) a4) * (q ^ a3 * (q + 2) ^ a4) ≤
        (2 * m2 * p3 ^ a3 * (p3 + 2) ^ a4) * (q ^ a3 * (q + 2) ^ a4) := by
      calc (s2 * sigmaPE p3 a3 * sigmaPE (p3 + 2) a4) * (q ^ a3 * (q + 2) ^ a4)
          = s2 * ((sigmaPE p3 a3 * q ^ a3) * (sigmaPE (p3 + 2) a4 * (q + 2) ^ a4)) := by ring
        _ ≤ s2 * ((sigmaPE q a3 * p3 ^ a3) * (sigmaPE (q + 2) a4 * (p3 + 2) ^ a4)) := Nat.mul_le_mul_left s2 hm
        _ = (s2 * sigmaPE q a3 * sigmaPE (q + 2) a4) * (p3 ^ a3 * (p3 + 2) ^ a4) := by ring
        _ ≤ (2 * m2 * q ^ a3 * (q + 2) ^ a4) * (p3 ^ a3 * (p3 + 2) ^ a4) := Nat.mul_le_mul_right _ h2
        _ = (2 * m2 * p3 ^ a3 * (p3 + 2) ^ a4) * (q ^ a3 * (q + 2) ^ a4) := by ring
    exact Nat.le_of_mul_le_mul_right hprod hpos

private lemma checkP3Block_sound {m2 s2 a3 a4 p2 : ℕ}
    (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blk : List ℕ) (cur cur' : ℕ),
      checkBlockComplete isPrimeNat cur blk = some cur' →
      ∀ p3, cur ≤ p3 → p2 < p3 → isPrimeNat p3 = true → ¬ StopP3 m2 s2 a3 a4 p3 →
        badSmall (sigmaPE p3 a3) = false →
        (checkP3Block m2 s2 a3 a4 p2 blk = 2 → checkOneP3 (m2 * p3 ^ a3) (s2 * sigmaPE p3 a3) a4 = true) ∧
        (checkP3Block m2 s2 a3 a4 p2 blk = 1 → p3 < cur' → checkOneP3 (m2 * p3 ^ a3) (s2 * sigmaPE p3 a3) a4 = true)
  | [], cur, cur', hcomp, p3, hlo, _, _, _, _ => by
    simp only [checkBlockComplete, Option.some.injEq] at hcomp
    simp only [checkP3Block]
    exact ⟨fun h => by omega, fun _ hlt => by omega⟩
  | q :: rest, cur, cur', hcomp, p3, hlo, hp23, hpr, hnostop, hnbad => by
    simp only [checkBlockComplete] at hcomp
    split at hcomp
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hqp : q ≤ p3 := by
        by_contra hlt
        have hfalse := allGap_sound (q - cur) cur hc.2 p3 hlo (by omega)
        rw [hpr] at hfalse; exact absurd hfalse (by decide)
      have hih := checkP3Block_sound (m2 := m2) (s2 := s2) (a3 := a3) (a4 := a4) (p2 := p2)
        ha3_1 ha3_3 ha4_1 ha4_3 rest (q + 1) cur' hcomp p3
      simp only [checkP3Block]
      by_cases hq_le : q ≤ p2
      · simp only [hq_le, ↓reduceIte]
        exact hih (by omega) hp23 hpr hnostop hnbad
      · simp only [hq_le, ↓reduceIte, powA_eq ha3_1 ha3_3, powA_eq ha4_1 ha4_3,
          sigA_eq ha3_1 ha3_3, sigA_eq ha4_1 ha4_3]
        have hq_pos : 0 < q := by omega
        by_cases hs1 : lim21 ≤ m2 * q ^ a3 * (q + 2) ^ a4
        · simp only [hs1, ↓reduceIte]
          exact absurd (stopP3_mono hq_pos hqp (Or.inl hs1)) hnostop
        · simp only [hs1, ↓reduceIte]
          by_cases hs2 : s2 * sigmaPE q a3 * sigmaPE (q + 2) a4 ≤ 2 * (m2 * q ^ a3) * (q + 2) ^ a4
          · simp only [hs2, ↓reduceIte]
            have hs2' : s2 * sigmaPE q a3 * sigmaPE (q + 2) a4 ≤ 2 * m2 * q ^ a3 * (q + 2) ^ a4 := by
              simpa [mul_assoc] using hs2
            exact absurd (stopP3_mono hq_pos hqp (Or.inr hs2')) hnostop
          · simp only [hs2, ↓reduceIte]
            by_cases hbad : badSmall (sigmaPE q a3) = true
            · simp only [hbad, ↓reduceIte]
              by_cases heq : p3 = q
              · subst heq; rw [hnbad] at hbad; exact absurd hbad (by decide)
              · exact hih (by omega) hp23 hpr hnostop hnbad
            · have hbadf : badSmall (sigmaPE q a3) = false := Bool.eq_false_iff.mpr hbad
              simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
              by_cases hok : checkOneP3 (m2 * q ^ a3) (s2 * sigmaPE q a3) a4 = true
              · simp only [hok, ↓reduceIte]
                by_cases heq : p3 = q
                · subst heq; exact ⟨fun _ => hok, fun _ _ => hok⟩
                · exact hih (by omega) hp23 hpr hnostop hnbad
              · have hokf : checkOneP3 (m2 * q ^ a3) (s2 * sigmaPE q a3) a4 = false := Bool.eq_false_iff.mpr hok
                simp only [hokf, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun h => by omega, fun h _ => by omega⟩
    · simp at hcomp

private lemma checkP3Blocks_sound {m2 s2 a3 a4 p2 : ℕ}
    (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blks : List (List ℕ)) (cur cur' : ℕ),
      checkBlocksComplete isPrimeNat cur blks = some cur' →
      checkP3Blocks m2 s2 a3 a4 p2 blks = true →
      ∀ p3, cur ≤ p3 → p2 < p3 → isPrimeNat p3 = true → ¬ StopP3 m2 s2 a3 a4 p3 →
        badSmall (sigmaPE p3 a3) = false →
        checkOneP3 (m2 * p3 ^ a3) (s2 * sigmaPE p3 a3) a4 = true
  | [], _, _, _, hck, _, _, _, _, _, _ => by simp [checkP3Blocks] at hck
  | blk :: rest, cur, cur', hcomp, hck, p3, hlo, hp23, hpr, hnostop, hnbad => by
    simp only [checkBlocksComplete] at hcomp
    cases hb : checkBlockComplete isPrimeNat cur blk with
    | none => rw [hb] at hcomp; simp at hcomp
    | some mid =>
      rw [hb] at hcomp
      simp only [checkP3Blocks] at hck
      have hblk := checkP3Block_sound (m2 := m2) (s2 := s2) (a3 := a3) (a4 := a4) (p2 := p2)
        ha3_1 ha3_3 ha4_1 ha4_3 blk cur mid hb p3 hlo hp23 hpr hnostop hnbad
      by_cases h2 : checkP3Block m2 s2 a3 a4 p2 blk = 2
      · exact hblk.1 h2
      · have hbeq2 : (checkP3Block m2 s2 a3 a4 p2 blk == 2) = false := beq_false_of_ne h2
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hck
        by_cases h1 : checkP3Block m2 s2 a3 a4 p2 blk = 1
        · have hbeq1 : (checkP3Block m2 s2 a3 a4 p2 blk == 1) = true := beq_iff_eq.mpr h1
          simp only [hbeq1, ↓reduceIte] at hck
          by_cases hlt : p3 < mid
          · exact hblk.2 h1 hlt
          · exact checkP3Blocks_sound ha3_1 ha3_3 ha4_1 ha4_3 rest mid cur' hcomp hck p3 (by omega) hp23 hpr hnostop hnbad
        · have hbeq1 : (checkP3Block m2 s2 a3 a4 p2 blk == 1) = false := beq_false_of_ne h1
          simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hck

private def StopP2 (m1 s1 a2 a3 a4 q : ℕ) : Prop :=
  lim21 ≤ m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4 ∨
  s1 * sigmaPE q a2 * sigmaPE (q + 2) a3 * sigmaPE (q + 4) a4 ≤
    2 * m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4

private lemma stopP2_mono {m1 s1 a2 a3 a4 q p2 : ℕ} (hq : 0 < q) (hle : q ≤ p2)
    (hstop : StopP2 m1 s1 a2 a3 a4 q) : StopP2 m1 s1 a2 a3 a4 p2 := by
  rcases hstop with h1 | h2
  · left
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hle a2)
      (Nat.pow_le_pow_left (by omega : q + 2 ≤ p2 + 2) a3))
      (Nat.pow_le_pow_left (by omega : q + 4 ≤ p2 + 4) a4)
    calc lim21 ≤ m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4 := h1
      _ = m1 * (q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4) := by ring
      _ ≤ m1 * (p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) := Nat.mul_le_mul_left m1 hm
      _ = m1 * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4 := by ring
  · right
    have hr2 := sigmaPE_ratio_anti hle a2
    have hr3 := sigmaPE_ratio_anti (by omega : q + 2 ≤ p2 + 2) a3
    have hr4 := sigmaPE_ratio_anti (by omega : q + 4 ≤ p2 + 4) a4
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hr2 hr3) hr4
    have hpos : 0 < q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq _) (pow_pos (by omega) _)) (pow_pos (by omega) _)
    have hprod : (s1 * sigmaPE p2 a2 * sigmaPE (p2 + 2) a3 * sigmaPE (p2 + 4) a4) *
          (q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4) ≤
        (2 * m1 * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) *
          (q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4) := by
      calc (s1 * sigmaPE p2 a2 * sigmaPE (p2 + 2) a3 * sigmaPE (p2 + 4) a4) *
            (q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4)
          = s1 * (((sigmaPE p2 a2 * q ^ a2) * (sigmaPE (p2 + 2) a3 * (q + 2) ^ a3)) *
              (sigmaPE (p2 + 4) a4 * (q + 4) ^ a4)) := by ring
        _ ≤ s1 * (((sigmaPE q a2 * p2 ^ a2) * (sigmaPE (q + 2) a3 * (p2 + 2) ^ a3)) *
              (sigmaPE (q + 4) a4 * (p2 + 4) ^ a4)) := Nat.mul_le_mul_left s1 hm
        _ = (s1 * sigmaPE q a2 * sigmaPE (q + 2) a3 * sigmaPE (q + 4) a4) *
              (p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) := by ring
        _ ≤ (2 * m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4) *
              (p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) := Nat.mul_le_mul_right _ h2
        _ = (2 * m1 * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) *
              (q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4) := by ring
    exact Nat.le_of_mul_le_mul_right hprod hpos

private lemma checkP2Block_sound {m1 s1 a2 a3 a4 p1 : ℕ}
    (ha2_1 : 1 ≤ a2) (ha2_3 : a2 ≤ 3) (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blk : List ℕ) (cur cur' : ℕ),
      checkBlockComplete isPrimeNat cur blk = some cur' →
      ∀ p2, cur ≤ p2 → p1 < p2 → isPrimeNat p2 = true → ¬ StopP2 m1 s1 a2 a3 a4 p2 →
        s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
        badSmall (sigmaPE p2 a2) = false → badAcc (s1 * sigmaPE p2 a2) = false →
        (checkP2Block m1 s1 a2 a3 a4 p1 blk = 2 →
          checkP3Blocks (m1 * p2 ^ a2) (s1 * sigmaPE p2 a2) a3 a4 p2 p3Blocks = true) ∧
        (checkP2Block m1 s1 a2 a3 a4 p1 blk = 1 → p2 < cur' →
          checkP3Blocks (m1 * p2 ^ a2) (s1 * sigmaPE p2 a2) a3 a4 p2 p3Blocks = true)
  | [], cur, cur', hcomp, p2, hlo, _, _, _, _, _, _ => by
    simp only [checkBlockComplete, Option.some.injEq] at hcomp
    simp only [checkP2Block]
    exact ⟨fun h => by omega, fun _ hlt => by omega⟩
  | q :: rest, cur, cur', hcomp, p2, hlo, hp12, hpr, hnostop, hdef2, hnbad, hnacc => by
    simp only [checkBlockComplete] at hcomp
    split at hcomp
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hqp : q ≤ p2 := by
        by_contra hlt
        have hfalse := allGap_sound (q - cur) cur hc.2 p2 hlo (by omega)
        rw [hpr] at hfalse; exact absurd hfalse (by decide)
      have hih := checkP2Block_sound (m1 := m1) (s1 := s1) (a2 := a2) (a3 := a3) (a4 := a4) (p1 := p1)
        ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 rest (q + 1) cur' hcomp p2
      simp only [checkP2Block]
      by_cases hq_le : q ≤ p1
      · simp only [hq_le, ↓reduceIte]
        exact hih (by omega) hp12 hpr hnostop hdef2 hnbad hnacc
      · simp only [hq_le, ↓reduceIte, powA_eq ha2_1 ha2_3, powA_eq ha3_1 ha3_3, powA_eq ha4_1 ha4_3,
          sigA_eq ha2_1 ha2_3, sigA_eq ha3_1 ha3_3, sigA_eq ha4_1 ha4_3]
        have hq_pos : 0 < q := by omega
        by_cases hs1 : lim21 ≤ m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4
        · simp only [hs1, ↓reduceIte]
          exact absurd (stopP2_mono hq_pos hqp (Or.inl hs1)) hnostop
        · simp only [hs1, ↓reduceIte]
          by_cases hs2 : s1 * sigmaPE q a2 * sigmaPE (q + 2) a3 * sigmaPE (q + 4) a4 ≤
              2 * (m1 * q ^ a2) * (q + 2) ^ a3 * (q + 4) ^ a4
          · simp only [hs2, ↓reduceIte]
            have hs2' : s1 * sigmaPE q a2 * sigmaPE (q + 2) a3 * sigmaPE (q + 4) a4 ≤
                2 * m1 * q ^ a2 * (q + 2) ^ a3 * (q + 4) ^ a4 := by simpa [mul_assoc] using hs2
            exact absurd (stopP2_mono hq_pos hqp (Or.inr hs2')) hnostop
          · simp only [hs2, ↓reduceIte]
            by_cases hskip : (badSmall (sigmaPE q a2) || decide (2 * (m1 * q ^ a2) ≤ s1 * sigmaPE q a2) ||
                badAcc (s1 * sigmaPE q a2)) = true
            · simp only [hskip, ↓reduceIte]
              by_cases heq : p2 = q
              · subst heq
                simp only [Bool.or_eq_true, decide_eq_true_eq, hnbad, hnacc, Bool.false_eq_true, or_false, false_or] at hskip
                omega
              · exact hih (by omega) hp12 hpr hnostop hdef2 hnbad hnacc
            · have hskipf : (badSmall (sigmaPE q a2) || decide (2 * (m1 * q ^ a2) ≤ s1 * sigmaPE q a2) ||
                  badAcc (s1 * sigmaPE q a2)) = false := Bool.eq_false_iff.mpr hskip
              simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
              by_cases hok : checkP3Blocks (m1 * q ^ a2) (s1 * sigmaPE q a2) a3 a4 q p3Blocks = true
              · simp only [hok, ↓reduceIte]
                by_cases heq : p2 = q
                · subst heq; exact ⟨fun _ => hok, fun _ _ => hok⟩
                · exact hih (by omega) hp12 hpr hnostop hdef2 hnbad hnacc
              · have hokf : checkP3Blocks (m1 * q ^ a2) (s1 * sigmaPE q a2) a3 a4 q p3Blocks = false := Bool.eq_false_iff.mpr hok
                simp only [hokf, Bool.false_eq_true, ↓reduceIte]
                exact ⟨fun h => by omega, fun h _ => by omega⟩
    · simp at hcomp

private lemma checkP2Blocks_sound {m1 s1 a2 a3 a4 p1 : ℕ}
    (ha2_1 : 1 ≤ a2) (ha2_3 : a2 ≤ 3) (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blks : List (List ℕ)) (cur cur' : ℕ),
      checkBlocksComplete isPrimeNat cur blks = some cur' →
      checkP2Blocks m1 s1 a2 a3 a4 p1 blks = true →
      ∀ p2, cur ≤ p2 → p1 < p2 → isPrimeNat p2 = true → ¬ StopP2 m1 s1 a2 a3 a4 p2 →
        s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
        badSmall (sigmaPE p2 a2) = false → badAcc (s1 * sigmaPE p2 a2) = false →
        checkP3Blocks (m1 * p2 ^ a2) (s1 * sigmaPE p2 a2) a3 a4 p2 p3Blocks = true
  | [], _, _, _, hck, _, _, _, _, _, _, _, _ => by simp [checkP2Blocks] at hck
  | blk :: rest, cur, cur', hcomp, hck, p2, hlo, hp12, hpr, hnostop, hdef2, hnbad, hnacc => by
    simp only [checkBlocksComplete] at hcomp
    cases hb : checkBlockComplete isPrimeNat cur blk with
    | none => rw [hb] at hcomp; simp at hcomp
    | some mid =>
      rw [hb] at hcomp
      simp only [checkP2Blocks] at hck
      have hblk := checkP2Block_sound (m1 := m1) (s1 := s1) (a2 := a2) (a3 := a3) (a4 := a4) (p1 := p1)
        ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 blk cur mid hb p2 hlo hp12 hpr hnostop hdef2 hnbad hnacc
      by_cases h2 : checkP2Block m1 s1 a2 a3 a4 p1 blk = 2
      · exact hblk.1 h2
      · have hbeq2 : (checkP2Block m1 s1 a2 a3 a4 p1 blk == 2) = false := beq_false_of_ne h2
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hck
        by_cases h1 : checkP2Block m1 s1 a2 a3 a4 p1 blk = 1
        · have hbeq1 : (checkP2Block m1 s1 a2 a3 a4 p1 blk == 1) = true := beq_iff_eq.mpr h1
          simp only [hbeq1, ↓reduceIte] at hck
          by_cases hlt : p2 < mid
          · exact hblk.2 h1 hlt
          · exact checkP2Blocks_sound ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 rest mid cur' hcomp hck
              p2 (by omega) hp12 hpr hnostop hdef2 hnbad hnacc
        · have hbeq1 : (checkP2Block m1 s1 a2 a3 a4 p1 blk == 1) = false := beq_false_of_ne h1
          simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hck

private def StopP1 (pref spref a1 a2 a3 a4 q : ℕ) : Prop :=
  lim21 ≤ pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4 ∨
  spref * sigmaPE q a1 * sigmaPE (q + 2) a2 * sigmaPE (q + 4) a3 * sigmaPE (q + 6) a4 ≤
    2 * pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4

private lemma stopP1_mono {pref spref a1 a2 a3 a4 q p1 : ℕ} (hq : 0 < q) (hle : q ≤ p1)
    (hstop : StopP1 pref spref a1 a2 a3 a4 q) : StopP1 pref spref a1 a2 a3 a4 p1 := by
  rcases hstop with h1 | h2
  · left
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hle a1)
      (Nat.pow_le_pow_left (by omega : q + 2 ≤ p1 + 2) a2))
      (Nat.pow_le_pow_left (by omega : q + 4 ≤ p1 + 4) a3))
      (Nat.pow_le_pow_left (by omega : q + 6 ≤ p1 + 6) a4)
    calc lim21 ≤ pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4 := h1
      _ = pref * (q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4) := by ring
      _ ≤ pref * (p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := Nat.mul_le_mul_left pref hm
      _ = pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4 := by ring
  · right
    have hr1 := sigmaPE_ratio_anti hle a1
    have hr2 := sigmaPE_ratio_anti (by omega : q + 2 ≤ p1 + 2) a2
    have hr3 := sigmaPE_ratio_anti (by omega : q + 4 ≤ p1 + 4) a3
    have hr4 := sigmaPE_ratio_anti (by omega : q + 6 ≤ p1 + 6) a4
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3) hr4
    have hpos : 0 < q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hq _) (pow_pos (by omega) _)) (pow_pos (by omega) _)) (pow_pos (by omega) _)
    have hprod : (spref * sigmaPE p1 a1 * sigmaPE (p1 + 2) a2 * sigmaPE (p1 + 4) a3 * sigmaPE (p1 + 6) a4) *
          (q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4) ≤
        (2 * pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) *
          (q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4) := by
      calc (spref * sigmaPE p1 a1 * sigmaPE (p1 + 2) a2 * sigmaPE (p1 + 4) a3 * sigmaPE (p1 + 6) a4) *
            (q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4)
          = spref * ((((sigmaPE p1 a1 * q ^ a1) * (sigmaPE (p1 + 2) a2 * (q + 2) ^ a2)) *
              (sigmaPE (p1 + 4) a3 * (q + 4) ^ a3)) * (sigmaPE (p1 + 6) a4 * (q + 6) ^ a4)) := by ring
        _ ≤ spref * ((((sigmaPE q a1 * p1 ^ a1) * (sigmaPE (q + 2) a2 * (p1 + 2) ^ a2)) *
              (sigmaPE (q + 4) a3 * (p1 + 4) ^ a3)) * (sigmaPE (q + 6) a4 * (p1 + 6) ^ a4)) := Nat.mul_le_mul_left spref hm
        _ = (spref * sigmaPE q a1 * sigmaPE (q + 2) a2 * sigmaPE (q + 4) a3 * sigmaPE (q + 6) a4) *
              (p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := by ring
        _ ≤ (2 * pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4) *
              (p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := Nat.mul_le_mul_right _ h2
        _ = (2 * pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) *
              (q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4) := by ring
    exact Nat.le_of_mul_le_mul_right hprod hpos

private lemma checkP1Block_sound {pref spref a1 a2 a3 a4 : ℕ}
    (ha1_1 : 1 ≤ a1) (ha1_3 : a1 ≤ 3) (ha2_1 : 1 ≤ a2) (ha2_3 : a2 ≤ 3)
    (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blk : List ℕ) (cur cur' : ℕ),
      checkBlockComplete isPrimeNat cur blk = some cur' →
      ∀ p1, cur ≤ p1 → 0 < cur → isPrimeNat p1 = true → ¬ StopP1 pref spref a1 a2 a3 a4 p1 →
        spref * sigmaPE p1 a1 < 2 * (pref * p1 ^ a1) →
        badSmall (sigmaPE p1 a1) = false → badAcc (spref * sigmaPE p1 a1) = false →
        (checkP1Block pref spref a1 a2 a3 a4 blk = 2 →
          checkP2Blocks (pref * p1 ^ a1) (spref * sigmaPE p1 a1) a2 a3 a4 p1 p2Blocks = true) ∧
        (checkP1Block pref spref a1 a2 a3 a4 blk = 1 → p1 < cur' →
          checkP2Blocks (pref * p1 ^ a1) (spref * sigmaPE p1 a1) a2 a3 a4 p1 p2Blocks = true)
  | [], cur, cur', hcomp, p1, hlo, _, _, _, _, _, _ => by
    simp only [checkBlockComplete, Option.some.injEq] at hcomp
    simp only [checkP1Block]
    exact ⟨fun h => by omega, fun _ hlt => by omega⟩
  | q :: rest, cur, cur', hcomp, p1, hlo, hcur_pos, hpr, hnostop, hdef1, hnbad, hnacc => by
    simp only [checkBlockComplete] at hcomp
    split at hcomp
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hqp : q ≤ p1 := by
        by_contra hlt
        have hfalse := allGap_sound (q - cur) cur hc.2 p1 hlo (by omega)
        rw [hpr] at hfalse; exact absurd hfalse (by decide)
      have hih := checkP1Block_sound (pref := pref) (spref := spref)
        (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
        ha1_1 ha1_3 ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 rest (q + 1) cur' hcomp p1
      simp only [checkP1Block, powA_eq ha1_1 ha1_3, powA_eq ha2_1 ha2_3, powA_eq ha3_1 ha3_3, powA_eq ha4_1 ha4_3,
        sigA_eq ha1_1 ha1_3, sigA_eq ha2_1 ha2_3, sigA_eq ha3_1 ha3_3, sigA_eq ha4_1 ha4_3]
      have hq_pos : 0 < q := by omega
      by_cases hs1 : lim21 ≤ pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4
      · simp only [hs1, ↓reduceIte]
        exact absurd (stopP1_mono hq_pos hqp (Or.inl hs1)) hnostop
      · simp only [hs1, ↓reduceIte]
        by_cases hs2 : spref * sigmaPE q a1 * sigmaPE (q + 2) a2 * sigmaPE (q + 4) a3 * sigmaPE (q + 6) a4 ≤
            2 * (pref * q ^ a1) * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4
        · simp only [hs2, ↓reduceIte]
          have hs2' : spref * sigmaPE q a1 * sigmaPE (q + 2) a2 * sigmaPE (q + 4) a3 * sigmaPE (q + 6) a4 ≤
              2 * pref * q ^ a1 * (q + 2) ^ a2 * (q + 4) ^ a3 * (q + 6) ^ a4 := by simpa [mul_assoc] using hs2
          exact absurd (stopP1_mono hq_pos hqp (Or.inr hs2')) hnostop
        · simp only [hs2, ↓reduceIte]
          by_cases hskip : (badSmall (sigmaPE q a1) || decide (2 * (pref * q ^ a1) ≤ spref * sigmaPE q a1) ||
              badAcc (spref * sigmaPE q a1)) = true
          · simp only [hskip, ↓reduceIte]
            by_cases heq : p1 = q
            · subst heq
              simp only [Bool.or_eq_true, decide_eq_true_eq, hnbad, hnacc, Bool.false_eq_true, or_false, false_or] at hskip
              omega
            · exact hih (by omega) (by omega) hpr hnostop hdef1 hnbad hnacc
          · have hskipf : (badSmall (sigmaPE q a1) || decide (2 * (pref * q ^ a1) ≤ spref * sigmaPE q a1) ||
                badAcc (spref * sigmaPE q a1)) = false := Bool.eq_false_iff.mpr hskip
            simp only [hskipf, Bool.false_eq_true, ↓reduceIte]
            by_cases hok : checkP2Blocks (pref * q ^ a1) (spref * sigmaPE q a1) a2 a3 a4 q p2Blocks = true
            · simp only [hok, ↓reduceIte]
              by_cases heq : p1 = q
              · subst heq; exact ⟨fun _ => hok, fun _ _ => hok⟩
              · exact hih (by omega) (by omega) hpr hnostop hdef1 hnbad hnacc
            · have hokf : checkP2Blocks (pref * q ^ a1) (spref * sigmaPE q a1) a2 a3 a4 q p2Blocks = false := Bool.eq_false_iff.mpr hok
              simp only [hokf, Bool.false_eq_true, ↓reduceIte]
              exact ⟨fun h => by omega, fun h _ => by omega⟩
    · simp at hcomp

private lemma checkBlockComplete_le {f : ℕ → Bool} :
    ∀ (blk : List ℕ) (cur cur' : ℕ), checkBlockComplete f cur blk = some cur' → cur ≤ cur'
  | [], cur, cur', h => by simp only [checkBlockComplete, Option.some.injEq] at h; omega
  | a :: rest, cur, cur', h => by
    simp only [checkBlockComplete] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have := checkBlockComplete_le rest (a + 1) cur' h; omega
    · simp at h

private lemma checkP1Blocks_sound {pref spref a1 a2 a3 a4 : ℕ}
    (ha1_1 : 1 ≤ a1) (ha1_3 : a1 ≤ 3) (ha2_1 : 1 ≤ a2) (ha2_3 : a2 ≤ 3)
    (ha3_1 : 1 ≤ a3) (ha3_3 : a3 ≤ 3) (ha4_1 : 1 ≤ a4) (ha4_3 : a4 ≤ 3) :
    ∀ (blks : List (List ℕ)) (cur cur' : ℕ),
      checkBlocksComplete isPrimeNat cur blks = some cur' →
      checkP1Blocks pref spref a1 a2 a3 a4 blks = true →
      ∀ p1, cur ≤ p1 → 0 < cur → isPrimeNat p1 = true → ¬ StopP1 pref spref a1 a2 a3 a4 p1 →
        spref * sigmaPE p1 a1 < 2 * (pref * p1 ^ a1) →
        badSmall (sigmaPE p1 a1) = false → badAcc (spref * sigmaPE p1 a1) = false →
        checkP2Blocks (pref * p1 ^ a1) (spref * sigmaPE p1 a1) a2 a3 a4 p1 p2Blocks = true
  | [], _, _, _, hck, _, _, _, _, _, _, _, _ => by simp [checkP1Blocks] at hck
  | blk :: rest, cur, cur', hcomp, hck, p1, hlo, hcur_pos, hpr, hnostop, hdef1, hnbad, hnacc => by
    simp only [checkBlocksComplete] at hcomp
    cases hb : checkBlockComplete isPrimeNat cur blk with
    | none => rw [hb] at hcomp; simp at hcomp
    | some mid =>
      rw [hb] at hcomp
      simp only [checkP1Blocks] at hck
      have hblk := checkP1Block_sound (pref := pref) (spref := spref)
        (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
        ha1_1 ha1_3 ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 blk cur mid hb p1 hlo hcur_pos hpr hnostop hdef1 hnbad hnacc
      by_cases h2 : checkP1Block pref spref a1 a2 a3 a4 blk = 2
      · exact hblk.1 h2
      · have hbeq2 : (checkP1Block pref spref a1 a2 a3 a4 blk == 2) = false := beq_false_of_ne h2
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hck
        by_cases h1 : checkP1Block pref spref a1 a2 a3 a4 blk = 1
        · have hbeq1 : (checkP1Block pref spref a1 a2 a3 a4 blk == 1) = true := beq_iff_eq.mpr h1
          simp only [hbeq1, ↓reduceIte] at hck
          by_cases hlt : p1 < mid
          · exact hblk.2 h1 hlt
          · have hcm := checkBlockComplete_le blk cur mid hb
            exact checkP1Blocks_sound ha1_1 ha1_3 ha2_1 ha2_3 ha3_1 ha3_3 ha4_1 ha4_3 rest mid cur' hcomp hck
              p1 (by omega) (by omega) hpr hnostop hdef1 hnbad hnacc
        · have hbeq1 : (checkP1Block pref spref a1 a2 a3 a4 blk == 1) = false := beq_false_of_ne h1
          simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hck

/- ### Part 5: Leaf equation soundness and elimination of `Δ ∈ {2, 6, 14, 18}` -/

private lemma mod_of_two_mul_add {S n q Δ : ℕ} (hdiv : q ∣ n) (heq : S = 2 * n + Δ) :
    S % q = Δ % q := by
  rcases hdiv with ⟨k, rfl⟩
  rw [heq, show 2 * (q * k) + Δ = q * (2 * k) + Δ by ring, Nat.mul_add_mod]

private lemma p4_dvd_of_a1 {M sM p4 d : ℕ} (hsM_lt : sM < 2 * M)
    (hlin : sM * (p4 + 1) = 2 * (M * p4) + d) : (2 * M - sM) ∣ (sM - d) := by
  refine ⟨p4, ?_⟩
  have h1 : (2 * M - sM) * p4 + sM * p4 = 2 * M * p4 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hsM_lt)]
  have h2 : sM * p4 + sM = 2 * M * p4 + d := by linarith
  omega

private lemma disc_sq_of_a2_clean {M sM p4 d : ℕ} (hsM_lt : sM < 2 * M) (hp4_pos : 0 < p4)
    (hd_le : d ≤ sM)
    (hlin : sM * (p4 * p4 + p4 + 1) = 2 * (M * (p4 * p4)) + d) :
    ∃ r : ℕ, r * r = sM * sM + 4 * (2 * M - sM) * (sM - d) := by
  set D := 2 * M - sM
  have hD_add : D + sM = 2 * M := Nat.sub_add_cancel (le_of_lt hsM_lt)
  have hquad : D * (p4 * p4) + d = sM * p4 + sM := by
    have h1 : D * (p4 * p4) + sM * (p4 * p4) = 2 * M * (p4 * p4) := by rw [← Nat.add_mul, hD_add]
    linarith
  have hge : sM ≤ 2 * D * p4 := by
    have h1 : sM * p4 ≤ D * (p4 * p4) := by omega
    have h2 : sM ≤ D * p4 := Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hp4_pos
    calc sM ≤ D * p4 := h2
      _ ≤ 2 * (D * p4) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * D * p4 := by ring
  refine ⟨2 * D * p4 - sM, ?_⟩
  have hsub : 2 * D * p4 - sM + sM = 2 * D * p4 := Nat.sub_add_cancel hge
  have hsq : (2 * D * p4 - sM) * (2 * D * p4 - sM) + 4 * D * p4 * sM =
      4 * D * (D * (p4 * p4)) + sM * sM := by nlinarith [hsub]
  have hq2 : 4 * D * (D * (p4 * p4)) = 4 * D * (sM * p4) + 4 * D * (sM - d) := by
    have : D * (p4 * p4) = sM * p4 + (sM - d) := by omega
    rw [this, Nat.mul_add]
  linarith

private lemma checkOneDelta_sound {M sM p4 a4 d : ℕ}
    (hsM_lt : sM < 2 * M) (hp4_pos : 0 < p4) (hd_le : d ≤ sM)
    (hlin : sM * sigmaPE p4 a4 = 2 * (M * p4 ^ a4) + d)
    (hck : checkOneDelta M sM a4 d = true) : False := by
  simp only [checkOneDelta] at hck
  by_cases ha1 : a4 = 1
  · subst ha1
    simp only [beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hck
    have hs1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    rw [hs1, pow_one] at hlin
    exact hck (Nat.mod_eq_zero_of_dvd (p4_dvd_of_a1 hsM_lt hlin))
  · have hbeq1 : (a4 == 1) = false := beq_false_of_ne ha1
    simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at hck
    by_cases ha2 : a4 = 2
    · subst ha2
      simp only [beq_self_eq_true, ↓reduceIte] at hck
      have hs2 : sigmaPE p4 2 = p4 * p4 + p4 + 1 := by simp [sigmaPE]; ring
      have hp2 : p4 ^ 2 = p4 * p4 := by ring
      rw [hs2, hp2] at hlin
      obtain ⟨r, hr⟩ := disc_sq_of_a2_clean hsM_lt hp4_pos hd_le hlin
      rw [← hr] at hck
      exact qrReject_sound hck
    · have hbeq2 : (a4 == 2) = false := beq_false_of_ne ha2
      simp only [hbeq2, Bool.false_eq_true, ↓reduceIte] at hck

private lemma no_small_delta {e19 e23 e31 e43 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he43 : 1 ≤ e43)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < lim21)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    (hm1_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1))
    (hm2_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2))
    (hM_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hDel_val : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 18)
    (hsig_del : ∑ d ∈ n.divisors, d = 2 * n + Δ) : False := by
  -- Non-divisibility of σ(n) by 19, 23, 31, 43, 27, 21
  have hnd_dvd : ∀ q : ℕ, q ∣ n → Δ % q ≠ 0 → ¬ q ∣ ∑ d ∈ n.divisors, d := fun q hqn hmod hqs => by
    have h0 := Nat.mod_eq_zero_of_dvd hqs
    rw [mod_of_two_mul_add hqn hsig_del] at h0
    exact hmod h0
  have h19_n : 19 ∣ n := by
    rcases dvd_pow_self 19 (Nat.ne_of_gt he19) with ⟨k, hk⟩
    exact ⟨189 * k * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hk]; ring⟩
  have h23_n : 23 ∣ n := by
    rcases dvd_pow_self 23 (Nat.ne_of_gt he23) with ⟨k, hk⟩
    exact ⟨189 * 19 ^ e19 * k * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hk]; ring⟩
  have h31_n : 31 ∣ n := by
    rcases dvd_pow_self 31 (Nat.ne_of_gt he31) with ⟨k, hk⟩
    exact ⟨189 * 19 ^ e19 * 23 ^ e23 * k * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hk]; ring⟩
  have h43_n : 43 ∣ n := by
    rcases dvd_pow_self 43 (Nat.ne_of_gt he43) with ⟨k, hk⟩
    exact ⟨189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hk]; ring⟩
  have h27_n : 27 ∣ n := ⟨7 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
  have h21_n : 21 ∣ n := ⟨9 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
  have h3_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 27) h27_n
  have h9_n : 9 ∣ n := dvd_trans (by decide : 9 ∣ 27) h27_n
  have h7_n : 7 ∣ n := dvd_trans (by decide : 7 ∣ 21) h21_n
  have h19_nd : ¬ 19 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 19 h19_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have h23_nd : ¬ 23 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 23 h23_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have h31_nd : ¬ 31 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 31 h31_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have h43_nd : ¬ 43 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 43 h43_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have h27_nd : ¬ 27 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 27 h27_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have h21_nd : ¬ 21 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 21 h21_n (by rcases hDel_val with rfl|rfl|rfl|rfl <;> decide)
  have hbadS : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → badSmall x = false := fun x hxd => by
    simp only [badSmall, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨fun h => h19_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd),
             fun h => h23_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
            fun h => h31_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
           fun h => h43_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩
  have hbadA : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → badAcc x = false := fun x hxd => by
    simp only [badAcc, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨fun h => h27_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd),
           fun h => h21_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩
  -- Exponent size bounds: e19, e23, e31, e43 ≤ 4 and a1, a2, a3, a4 ≤ 3
  have h19e : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19
  have h23e : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23
  have h31e : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he31
  have h43e : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43
  have hp1a : 83 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_83 a1
  have hp2a : 89 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hp2_89 a2
  have hp3a : 97 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left hp3_97 a3
  have hp4a : 101 ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left hp4_101 a4
  have hp1a1 : 83 ≤ p1 ^ a1 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 83) ha1) hp1a
  have hp2a1 : 89 ≤ p2 ^ a2 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 89) ha2) hp2a
  have hp3a1 : 97 ≤ p3 ^ a3 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 97) ha3) hp3a
  have hp4a1 : 101 ≤ p4 ^ a4 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 101) ha4) hp4a
  have he19_le4 : e19 ≤ 4 := by
    by_contra hgt
    have f : 19 ^ 5 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 f) h23e) h31e) h43e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he23_le4 : e23 ≤ 4 := by
    by_contra hgt
    have f : 23 ^ 5 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) f) h31e) h43e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he31_le4 : e31 ≤ 4 := by
    by_contra hgt
    have f : 31 ^ 5 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) f) h43e) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have he43_le4 : e43 ≤ 4 := by
    by_contra hgt
    have f : 43 ^ 5 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) f) hp1a1) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have f : 83 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp1a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) h43e) f) hp2a1) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have f : 89 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp2a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) h43e) hp1a1) f) hp3a1) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have f : 97 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp3a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) h43e) hp1a1) hp2a1) f) hp4a1)
    exact not_lt_of_ge hbig hn_lt
  have ha4_le3 : a4 ≤ 3 := by
    by_contra hgt
    have f : 101 ^ 4 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp4a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) h43e) hp1a1) hp2a1) hp3a1) f)
    exact not_lt_of_ge hbig hn_lt
  set pref := 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43
  set spref := 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43
  have hmem4 : ∀ x : ℕ, 1 ≤ x → x ≤ 4 → x ∈ ([1, 2, 3, 4] : List ℕ) := fun x h1 h2 => by interval_cases x <;> decide
  have hmem3 : ∀ x : ℕ, 1 ≤ x → x ≤ 3 → x ∈ ([1, 2, 3] : List ℕ) := fun x h1 h2 => by interval_cases x <;> decide
  have hpref_tail : pref * 83 ^ a1 * 89 ^ a2 * 97 ^ a3 * 101 ^ a4 < lim21 := by
    have hle : pref * 83 ^ a1 * 89 ^ a2 * 97 ^ a3 * 101 ^ a4 ≤ n := by
      rw [hn_eq]; dsimp only [pref]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1a) hp2a) hp3a) hp4a
    exact lt_of_le_of_lt hle hn_lt
  have hpref_min : pref * 72370439 < lim21 := by
    have hle : pref * 72370439 ≤ n := by
      rw [hn_eq]; dsimp only [pref]
      calc (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * 72370439
          = (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * (83 * 89 * 97 * 101) := by norm_num
        _ ≤ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1a1 hp2a1) hp3a1) hp4a1)
        _ = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    exact lt_of_le_of_lt hle hn_lt
  have hspref_dvd : spref ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; dsimp only [spref]
    exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have hspref_ok : badSmall spref = false ∧ badAcc spref = false :=
    ⟨hbadS spref hspref_dvd, hbadA spref hspref_dvd⟩
  have htuple_in : ∃ blk ∈ validTupleBlocks, (e19, e23, e31, e43, a1, a2, a3, a4) ∈ blk := by
    have h1 := (List.all_eq_true.mp validTupleBlocks_complete) e19 (hmem4 e19 he19 he19_le4)
    have h2 := (List.all_eq_true.mp h1) e23 (hmem4 e23 he23 he23_le4)
    have h3 := (List.all_eq_true.mp h2) e31 (hmem4 e31 he31 he31_le4)
    have h4 := (List.all_eq_true.mp h3) e43 (hmem4 e43 he43 he43_le4)
    have h4' : (if lim21 ≤ pref * 72370439 then true
      else if badSmall spref || badAcc spref then true
      else ([1, 2, 3] : List ℕ).all (fun a1 =>
        ([1, 2, 3] : List ℕ).all (fun a2 =>
        ([1, 2, 3] : List ℕ).all (fun a3 =>
        ([1, 2, 3] : List ℕ).all (fun a4 =>
          if lim21 ≤ pref * 83 ^ a1 * 89 ^ a2 * 97 ^ a3 * 101 ^ a4 then true
          else validTupleBlocks.any (fun blk => blk.contains (e19, e23, e31, e43, a1, a2, a3, a4))))))) = true := h4
    have hlt1 : ¬ lim21 ≤ pref * 72370439 := not_le_of_gt hpref_min
    simp only [hlt1, ↓reduceIte, hspref_ok.1, hspref_ok.2, Bool.or_self, Bool.false_eq_true] at h4'
    have h5 := (List.all_eq_true.mp h4') a1 (hmem3 a1 ha1 ha1_le3)
    have h6 := (List.all_eq_true.mp h5) a2 (hmem3 a2 ha2 ha2_le3)
    have h7 := (List.all_eq_true.mp h6) a3 (hmem3 a3 ha3 ha3_le3)
    have h8 := (List.all_eq_true.mp h7) a4 (hmem3 a4 ha4 ha4_le3)
    have hlt2 : ¬ lim21 ≤ pref * 83 ^ a1 * 89 ^ a2 * 97 ^ a3 * 101 ^ a4 := not_le_of_gt hpref_tail
    simp only [hlt2, ↓reduceIte, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h8
    exact h8
  obtain ⟨blk, hblk_mem, ht_mem⟩ := htuple_in
  have hck_t : checkP1Blocks pref spref a1 a2 a3 a4 p1Blocks = true :=
    checkVT_all blk hblk_mem (e19, e23, e31, e43, a1, a2, a3, a4) ht_mem
  -- Apply checkP1Blocks_sound -> checkP2Blocks_sound -> checkP3Blocks_sound -> checkOneP3
  have hp13 : p1 + 4 ≤ p3 := Nat.le_trans (Nat.add_le_add_right hp12 2) hp23
  have hp14 : p1 + 6 ≤ p4 := Nat.le_trans (Nat.add_le_add_right hp13 2) hp34
  have hp24 : p2 + 4 ≤ p4 := Nat.le_trans (Nat.add_le_add_right hp23 2) hp34
  have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
  have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
  have hnostop1 : ¬ StopP1 pref spref a1 a2 a3 a4 p1 := by
    rintro (h1 | h2)
    · have hle : pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4 ≤ n := by
        rw [hn_eq]; dsimp only [pref]
        have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hp12 a2)
          (Nat.pow_le_pow_left hp13 a3))
          (Nat.pow_le_pow_left hp14 a4)
        calc pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4
            = (pref * p1 ^ a1) * ((p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := by ring
          _ ≤ (pref * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ hm
          _ = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
              dsimp only [pref]; ring
      exact not_lt_of_ge (le_trans h1 hle) hn_lt
    · have hr2 := sigmaPE_ratio_anti hp12 a2
      have hr3 := sigmaPE_ratio_anti hp13 a3
      have hr4 := sigmaPE_ratio_anti hp14 a4
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hr2 hr3) hr4
      have hpos : 0 < (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4 :=
        Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos (Nat.succ_pos _) _)) (pow_pos (Nat.succ_pos _) _)
      have hle : (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
            ((p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) ≤
          (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
            ((p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := by
        calc (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
              ((p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4)
            = (spref * sigmaPE p1 a1) * (((sigmaPE p2 a2 * (p1 + 2) ^ a2) *
                (sigmaPE p3 a3 * (p1 + 4) ^ a3)) * (sigmaPE p4 a4 * (p1 + 6) ^ a4)) := by ring
          _ ≤ (spref * sigmaPE p1 a1) * (((sigmaPE (p1 + 2) a2 * p2 ^ a2) *
                (sigmaPE (p1 + 4) a3 * p3 ^ a3)) * (sigmaPE (p1 + 6) a4 * p4 ^ a4)) :=
              Nat.mul_le_mul_left _ hm
          _ = (spref * sigmaPE p1 a1 * sigmaPE (p1 + 2) a2 * sigmaPE (p1 + 4) a3 * sigmaPE (p1 + 6) a4) *
                (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ (2 * pref * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) *
                (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ h2
          _ = (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
                ((p1 + 2) ^ a2 * (p1 + 4) ^ a3 * (p1 + 6) ^ a4) := by ring
      have hge := Nat.le_of_mul_le_mul_right hle hpos
      rw [← hsig_eq, ← hn_eq] at hge
      exact not_lt_of_ge hge hAb
  have hp1_sp_dvd : sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨spref * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [spref]; ring⟩
  have hs1_dvd : spref * sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [spref]; ring⟩
  have hck2 := checkP1Blocks_sound ha1 ha1_le3 ha2 ha2_le3 ha3 ha3_le3 ha4 ha4_le3
    p1Blocks 83 270 p1Blocks_complete hck_t p1 hp1_83 (by decide)
    (isPrimeNat_of_prime hp1_p) hnostop1 hm1_def (hbadS _ hp1_sp_dvd) (hbadA _ hs1_dvd)
  have hnostop2 : ¬ StopP2 (pref * p1 ^ a1) (spref * sigmaPE p1 a1) a2 a3 a4 p2 := by
    rintro (h1 | h2)
    · have hle : pref * p1 ^ a1 * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4 ≤ n := by
        rw [hn_eq]; dsimp only [pref]
        have hm := Nat.mul_le_mul (Nat.pow_le_pow_left hp23 a3) (Nat.pow_le_pow_left hp24 a4)
        calc pref * p1 ^ a1 * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4
            = (pref * p1 ^ a1 * p2 ^ a2) * ((p2 + 2) ^ a3 * (p2 + 4) ^ a4) := by ring
          _ ≤ (pref * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ hm
          _ = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
              dsimp only [pref]; ring
      exact not_lt_of_ge (le_trans h1 hle) hn_lt
    · have hr3 := sigmaPE_ratio_anti hp23 a3
      have hr4 := sigmaPE_ratio_anti hp24 a4
      have hm := Nat.mul_le_mul hr3 hr4
      have hpos : 0 < (p2 + 2) ^ a3 * (p2 + 4) ^ a4 := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos (Nat.succ_pos _) _)
      have hle : (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
            ((p2 + 2) ^ a3 * (p2 + 4) ^ a4) ≤
          (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
            ((p2 + 2) ^ a3 * (p2 + 4) ^ a4) := by
        calc (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
              ((p2 + 2) ^ a3 * (p2 + 4) ^ a4)
            = (spref * sigmaPE p1 a1 * sigmaPE p2 a2) * ((sigmaPE p3 a3 * (p2 + 2) ^ a3) *
                (sigmaPE p4 a4 * (p2 + 4) ^ a4)) := by ring
          _ ≤ (spref * sigmaPE p1 a1 * sigmaPE p2 a2) * ((sigmaPE (p2 + 2) a3 * p3 ^ a3) *
                (sigmaPE (p2 + 4) a4 * p4 ^ a4)) := Nat.mul_le_mul_left _ hm
          _ = (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE (p2 + 2) a3 * sigmaPE (p2 + 4) a4) *
                (p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ (2 * (pref * p1 ^ a1) * p2 ^ a2 * (p2 + 2) ^ a3 * (p2 + 4) ^ a4) *
                (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ h2
          _ = (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
                ((p2 + 2) ^ a3 * (p2 + 4) ^ a4) := by ring
      have hge := Nat.le_of_mul_le_mul_right hle hpos
      rw [← hsig_eq, ← hn_eq] at hge
      exact not_lt_of_ge hge hAb
  have hp2_sp_dvd : sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨spref * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [spref]; ring⟩
  have hs2_dvd : spref * sigmaPE p1 a1 * sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨sigmaPE p3 a3 * sigmaPE p4 a4, by dsimp only [spref]; ring⟩
  have hck3 := checkP2Blocks_sound ha2 ha2_le3 ha3 ha3_le3 ha4 ha4_le3
    p2Blocks 89 570 p2Blocks_complete hck2 p2 hp2_89 hp1_lt_p2
    (isPrimeNat_of_prime hp2_p) hnostop2 hm2_def (hbadS _ hp2_sp_dvd) (hbadA _ hs2_dvd)
  have hnostop3 : ¬ StopP3 (pref * p1 ^ a1 * p2 ^ a2) (spref * sigmaPE p1 a1 * sigmaPE p2 a2) a3 a4 p3 := by
    rintro (h1 | h2)
    · have hle : pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * (p3 + 2) ^ a4 ≤ n := by
        rw [hn_eq]; dsimp only [pref]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp34 a4)
      exact not_lt_of_ge (le_trans h1 hle) hn_lt
    · have hr4 := sigmaPE_ratio_anti hp34 a4
      have hpos : 0 < (p3 + 2) ^ a4 := pow_pos (Nat.succ_pos _) _
      have hle : (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (p3 + 2) ^ a4 ≤
          (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (p3 + 2) ^ a4 := by
        calc (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (p3 + 2) ^ a4
            = (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE p4 a4 * (p3 + 2) ^ a4) := by ring
          _ ≤ (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (sigmaPE (p3 + 2) a4 * p4 ^ a4) :=
              Nat.mul_le_mul_left _ hr4
          _ = (spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE (p3 + 2) a4) * p4 ^ a4 := by ring
          _ ≤ (2 * (pref * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 * (p3 + 2) ^ a4) * p4 ^ a4 := Nat.mul_le_mul_right _ h2
          _ = (2 * (pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (p3 + 2) ^ a4 := by ring
      have hge := Nat.le_of_mul_le_mul_right hle hpos
      rw [← hsig_eq, ← hn_eq] at hge
      exact not_lt_of_ge hge hAb
  have hp3_sp_dvd : sigmaPE p3 a3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by dsimp only [spref]; ring⟩
  have hck_one := checkP3Blocks_sound ha3 ha3_le3 ha4 ha4_le3
    p3Blocks 97 6998 p3Blocks_complete hck3 p3 hp3_97 hp2_lt_p3
    (isPrimeNat_of_prime hp3_p) hnostop3 (hbadS _ hp3_sp_dvd)
  set M := pref * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set sM := spref * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hsM_dvd : sM ∣ ∑ d ∈ n.divisors, d := ⟨sigmaPE p4 a4, hsig_eq⟩
  have hsM_ge : 320 ≤ sM := by
    have hsp_pos : ∀ p a, 1 ≤ sigmaPE p a := by
      intro p a; induction a with
      | zero => simp [sigmaPE]
      | succ k ih => simp only [sigmaPE]; exact Nat.le_trans ih (Nat.le_add_right _ _)
    have hprod_pos : 1 ≤ sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (hsp_pos 19 e19) (hsp_pos 23 e23)) (hsp_pos 31 e31)) (hsp_pos 43 e43))
        (hsp_pos p1 a1)) (hsp_pos p2 a2)) (hsp_pos p3 a3)
    have : 320 * 1 ≤ 320 * (sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := Nat.mul_le_mul_left 320 hprod_pos
    simpa [sM, spref, mul_assoc] using this
  have hnot_ab3 : ¬ 2 * M ≤ sM := not_le_of_gt hM_def
  have hsM_nacc : badAcc sM = false := hbadA sM hsM_dvd
  simp only [checkOneP3, hnot_ab3, hsM_nacc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck_one
  have hlin : sM * sigmaPE p4 a4 = 2 * (M * p4 ^ a4) + Δ := by
    dsimp only [M, sM, pref, spref]; rw [← hsig_eq, ← hn_eq]; exact hsig_del
  rcases hDel_val with rfl | rfl | rfl | rfl
  · have h3_sM : sM % 3 ≠ 0 := fun h => hnd_dvd 3 h3_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have h7_sM : sM % 7 ≠ 0 := fun h => hnd_dvd 7 h7_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have hcond : (sM % 3 != 0) = true ∧ (sM % 7 != 0) = true := ⟨by simp [h3_sM], by simp [h7_sM]⟩
    have hck2 := hck_one.1.1.1; simp only [hcond] at hck2
    exact checkOneDelta_sound hM_def hp4_p.pos (le_trans (by decide) hsM_ge) hlin hck2
  · have h9_sM : sM % 9 ≠ 0 := fun h => hnd_dvd 9 h9_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have h7_sM : sM % 7 ≠ 0 := fun h => hnd_dvd 7 h7_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have hcond : (sM % 9 != 0) = true ∧ (sM % 7 != 0) = true := ⟨by simp [h9_sM], by simp [h7_sM]⟩
    have hck6 := hck_one.1.1.2; simp only [hcond] at hck6
    exact checkOneDelta_sound hM_def hp4_p.pos (le_trans (by decide) hsM_ge) hlin hck6
  · have h3_sM : sM % 3 ≠ 0 := fun h => hnd_dvd 3 h3_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have hcond : (sM % 3 != 0) = true := by simp [h3_sM]
    have hck14 := hck_one.1.2; simp only [hcond, ↓reduceIte] at hck14
    exact checkOneDelta_sound hM_def hp4_p.pos (le_trans (by decide) hsM_ge) hlin hck14
  · have h27_sM : sM % 27 ≠ 0 := fun h => h27_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have h7_sM : sM % 7 ≠ 0 := fun h => hnd_dvd 7 h7_n (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hsM_dvd)
    have hcond : (sM % 27 != 0) = true ∧ (sM % 7 != 0) = true := ⟨by simp [h27_sM], by simp [h7_sM]⟩
    have hck18 := hck_one.2; simp only [hcond] at hck18
    exact checkOneDelta_sound hM_def hp4_p.pos (le_trans (by decide) hsM_ge) hlin hck18

/- ### Part 6: Main box-closure proof (`H3`) -/

private lemma prime_ge_89 {p : ℕ} (hp : p.Prime) (h : 85 ≤ p) : 89 ≤ p := by
  by_contra hlt; have : p < 89 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_97 {p : ℕ} (hp : p.Prime) (h : 91 ≤ p) : 97 ≤ p := by
  by_contra hlt; have : p < 97 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_101 {p : ℕ} (hp : p.Prime) (h : 99 ≤ p) : 101 ≤ p := by
  by_contra hlt; have : p < 101 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e7⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e19⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e23⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e31⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h5 with ⟨⟨x6, e43⟩, xs6, hx6, h6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h6 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 3 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 7 := hx2.2.1.symm
  have he7_eq : e7 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 19 := hx3.2.1.symm
  have he19_lo : 1 ≤ e19 := hx3.2.2.1
  have hx4_eq : x4 = 23 := hx4.2.1.symm
  have he23_lo : 1 ≤ e23 := hx4.2.2.1
  have hx5_eq : x5 = 31 := hx5.2.1.symm
  have he31_lo : 1 ≤ e31 := hx5.2.2.1
  have hx6_eq : x6 = 43 := hx6.2.1.symm
  have he43_lo : 1 ≤ e43 := hx6.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he7_eq; subst hx3_eq; subst hx4_eq; subst hx5_eq; subst hx6_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_83, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp2_89 : 89 ≤ p2 := prime_ge_89 hp2_p (by omega)
  have hp3_97 : 97 ≤ p3 := prime_ge_97 hp3_p (by omega)
  have hp4_101 : 101 ≤ p4 := prime_ge_101 hp4_p (by omega)
  have hn_eq : n = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 3 = 40 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    rw [h3s, h7s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    rw [hsplit, two_mul]
    exact Nat.add_lt_add_right hAb n
  have h19e : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19_lo
  have h23e : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23_lo
  have h31e : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 31) he31_lo
  have h43e : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo
  have hp1a : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2a : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3a : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp4a : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
  obtain ⟨hp1_hi, hDel_lt⟩ :=
    tail_bounds_general hp1_83 hp2_89 hp3_97 hp4_101 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  have hpref_ge : 110096469 ≤ 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 := by
    calc 110096469 = 189 * 19 * 23 * 31 * 43 := by norm_num
      _ ≤ 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 189 h19e) h23e) h31e) h43e
  have hp2_hi : p2 < 4782 := by
    by_contra hge
    have hp2' : 4782 ≤ p2 ^ a2 := le_trans (by omega : 4782 ≤ p2) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3' : 4784 ≤ p3 ^ a3 := le_trans (by omega : 4784 ≤ p3) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4' : 4786 ≤ p4 ^ a4 := le_trans (by omega : 4786 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpref_ge hp1a) hp2') hp3') hp4')
    exact not_lt_of_ge hbig hn_lt
  have hp3_hi : p3 < 35065 := by
    by_contra hge
    have hp3' : 35065 ≤ p3 ^ a3 := le_trans (by omega : 35065 ≤ p3) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4' : 35067 ≤ p4 ^ a4 := le_trans (by omega : 35067 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpref_ge hp1a) hp2a) hp3') hp4')
    exact not_lt_of_ge hbig hn_lt
  have hp4_hi : p4 < 12676133 := by
    by_contra hge
    have hp4' : 12676133 ≤ p4 ^ a4 := le_trans (by omega : 12676133 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hbig : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpref_ge hp1a) hp2a) hp3a) hp4')
    exact not_lt_of_ge hbig hn_lt
  -- Proper divisors m1, m2, M are deficient
  have hm1_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1) := by
    set L1 : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1)]
    set m1 := (L1.map fun (p, k) => p ^ k).prod
    have hm1_eq : m1 = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 := by
      dsimp only [m1, L1]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm1_pos : 0 < m1 := by
      rw [hm1_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
    have htail_gt1 : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.lt_of_lt_of_le (by decide : 1 < 89 * 97 * 101) (Nat.mul_le_mul (Nat.mul_le_mul hp2a hp3a) hp4a)
    have hm1_mem : m1 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hm1_eq]; ring⟩, ?_⟩
      rw [hn_eq, show 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 =
        m1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) by rw [hm1_eq]; ring]
      exact lt_mul_of_one_lt_right hm1_pos htail_gt1
    have hm1_d := hdef m1 hm1_mem
    have hm1_split : ∑ d ∈ m1.divisors, d = (∑ d ∈ m1.properDivisors, d) + m1 := by
      rw [← Nat.insert_self_properDivisors hm1_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm1_sig : ∑ d ∈ m1.divisors, d = 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 := by
      have hpw1 : L1.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L1]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl <;> omega
        · intro x hx; subst hx; omega
        · intro _ hx; exact False.elim hx
      have hpr1 : ∀ x ∈ L1, x.1.Prime := by
        intro x hx; simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
      have h := sum_divisors_pair_list L1 hpw1 hpr1
      change ∑ d ∈ m1.divisors, d = _ at h
      rw [h]; dsimp only [L1]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 3 = 40 := by decide
      have h7s : sigmaPE 7 1 = 8 := by decide
      rw [h3s, h7s]; ring
    rw [← hm1_sig, ← hm1_eq, hm1_split, two_mul]
    exact Nat.add_lt_add_right hm1_d m1
  have hm2_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := by
    set L2 : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1), (p2, a2)]
    set m2 := (L2.map fun (p, k) => p ^ k).prod
    have hm2_eq : m2 = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by
      dsimp only [m2, L2]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm2_pos : 0 < m2 := by
      rw [hm2_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)
    have htail_gt1 : 1 < p3 ^ a3 * p4 ^ a4 :=
      Nat.lt_of_lt_of_le (by decide : 1 < 97 * 101) (Nat.mul_le_mul hp3a hp4a)
    have hm2_mem : m2 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hm2_eq]; ring⟩, ?_⟩
      rw [hn_eq, show 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 =
        m2 * (p3 ^ a3 * p4 ^ a4) by rw [hm2_eq]; ring]
      exact lt_mul_of_one_lt_right hm2_pos htail_gt1
    have hm2_d := hdef m2 hm2_mem
    have hm2_split : ∑ d ∈ m2.divisors, d = (∑ d ∈ m2.properDivisors, d) + m2 := by
      rw [← Nat.insert_self_properDivisors hm2_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm2_sig : ∑ d ∈ m2.divisors, d = 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      have hpw2 : L2.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L2]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl <;> omega
        · intro x hx; subst hx; omega
        · intro _ hx; exact False.elim hx
      have hpr2 : ∀ x ∈ L2, x.1.Prime := by
        intro x hx; simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
      have h := sum_divisors_pair_list L2 hpw2 hpr2
      change ∑ d ∈ m2.divisors, d = _ at h
      rw [h]; dsimp only [L2]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 3 = 40 := by decide
      have h7s : sigmaPE 7 1 = 8 := by decide
      rw [h3s, h7s]; ring
    rw [← hm2_sig, ← hm2_eq, hm2_split, two_mul]
    exact Nat.add_lt_add_right hm2_d m2
  have hM_def : 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    set LM : List (ℕ × ℕ) := [(3, 3), (7, 1), (19, e19), (23, e23), (31, e31), (43, e43), (p1, a1), (p2, a2), (p3, a3)]
    set M := (LM.map fun (p, k) => p ^ k).prod
    have hM_eq : M = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [M, LM]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hM_pos : 0 < M := by
      rw [hM_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)
    have hp4a_gt1 : 1 < p4 ^ a4 := Nat.lt_of_lt_of_le (by decide) hp4a
    have hM_mem : M ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4, by rw [hn_eq, hM_eq]⟩, ?_⟩
      rw [hn_eq, ← hM_eq]
      exact lt_mul_of_one_lt_right hM_pos hp4a_gt1
    have hM_d := hdef M hM_mem
    have hM_split : ∑ d ∈ M.divisors, d = (∑ d ∈ M.properDivisors, d) + M := by
      rw [← Nat.insert_self_properDivisors hM_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hM_sig : ∑ d ∈ M.divisors, d = 320 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      have hpwM : LM.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [LM]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl <;> omega
        · intro x hx; subst hx; omega
        · intro _ hx; exact False.elim hx
      have hprM : ∀ x ∈ LM, x.1.Prime := by
        intro x hx; simp only [LM, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
        · exact hp3_p
      have h := sum_divisors_pair_list LM hpwM hprM
      change ∑ d ∈ M.divisors, d = _ at h
      rw [h]; dsimp only [LM]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 3 = 40 := by decide
      have h7s : sigmaPE 7 1 = 8 := by decide
      rw [h3s, h7s]; ring
    rw [← hM_sig, ← hM_eq, hM_split, two_mul]
    exact Nat.add_lt_add_right hM_d M
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_pos : 0 < Δ := Nat.sub_pos_of_lt hAb_div
  by_cases h19 : 19 ≤ Δ
  · obtain ⟨T, hT, hs⟩ := case_large_delta he19_lo he23_lo he31_lo he43_lo
      ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_p hp2_p hp3_p hp4_p hp1_83 hp1_hi hp2_89 hp2_hi hp3_97 hp3_hi hp4_hi
      hp12 hp23 hp34 hn_eq hDel_lt h19
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  · -- 4 ∣ 320 ∣ σ(n) and Odd n force Δ % 4 = 2
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((((((by decide : Odd 189).mul ((by decide : Odd 19).pow)).mul
        ((by decide : Odd 23).pow)).mul ((by decide : Odd 31).pow)).mul
        ((by decide : Odd 43).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact ⟨80 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
    have hsig_d : ∑ d ∈ n.divisors, d = 2 * n + Δ := by
      have hsub := Nat.sub_add_cancel (Nat.le_of_lt hAb_div)
      change Δ + 2 * n = _ at hsub; rw [add_comm] at hsub; exact hsub.symm
    have hΔ_mod4 : Δ % 4 = 2 := by
      rcases hn_odd with ⟨kn, hkn⟩
      rcases h4_sig with ⟨ks, hks⟩
      have heq : 4 * ks = 2 * (2 * kn + 1) + Δ := by rw [← hks, ← hkn]; exact hsig_d
      omega
    have hsmall : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 := by omega
    rcases hsmall with h2 | h6 | h10 | h14 | h18
    · exact no_small_delta he19_lo he23_lo he31_lo he43_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp2_89 hp3_97 hp4_101 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hm1_def hm2_def hM_def (Or.inl h2) hsig_d
    · exact no_small_delta he19_lo he23_lo he31_lo he43_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp2_89 hp3_97 hp4_101 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hm1_def hm2_def hM_def (Or.inr (Or.inl h6)) hsig_d
    · -- Δ = 10 = 1 + 9
      have hn_gt_9 : 9 < n := by
        have h1 : 110096469 ≤ n := by
          rw [hn_eq]
          have ht : 1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _))
              (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
          calc 110096469 = 110096469 * 1 := by ring
            _ ≤ (189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.mul_le_mul hpref_ge ht
            _ = 189 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        exact Nat.lt_of_lt_of_le (by decide) h1
      have h9_n : 9 ∣ n := ⟨21 * 19 ^ e19 * 23 ^ e23 * 31 ^ e31 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
      have hsub : ({1, 9} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, Nat.lt_trans (by decide : 1 < 9) hn_gt_9⟩
        · exact Nat.mem_properDivisors.mpr ⟨h9_n, hn_gt_9⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hsub
        (by rw [Finset.sum_pair (by decide)]; exact h10.symm))
    · exact no_small_delta he19_lo he23_lo he31_lo he43_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp2_89 hp3_97 hp4_101 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hm1_def hm2_def hM_def (Or.inr (Or.inr (Or.inl h14))) hsig_d
    · exact no_small_delta he19_lo he23_lo he31_lo he43_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_83 hp2_89 hp3_97 hp4_101 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hm1_def hm2_def hM_def (Or.inr (Or.inr (Or.inr h18))) hsig_d

end Erdos470Box83P43H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 :=
  Erdos470Box83P43H3.h3_proof
