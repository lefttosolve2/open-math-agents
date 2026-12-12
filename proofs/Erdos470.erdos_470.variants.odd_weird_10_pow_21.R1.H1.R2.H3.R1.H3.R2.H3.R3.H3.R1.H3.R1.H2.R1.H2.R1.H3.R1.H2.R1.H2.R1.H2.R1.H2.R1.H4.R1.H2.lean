import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob 91f851cbd06b805042863b392eb7d635616ddc6e);
-- adapted from our checked four-tail symbolic interval-lifting certificates:
-- 35 proper divisors of 135975 = 3*5^2*7^2*37 cover [18, 132591], and six multiplicative
-- lifts (7^(e7-2), 37^(e37-1), p1^a1, p2^a2, p3^a3, p4^a4) close all Δ ≥ 18 uniformly;
-- Δ % 4 = 2 reduces Δ < 18 to Δ ∈ {2, 6, 10, 14}; Δ = 6 = 1+5 and Δ = 10 = 3+7 are
-- closed directly; Δ ∈ {2, 14} forces 3, 5, 37 ∤ σ(n) and σ(n) ≡ 2 (mod 3), leaving
-- six bounded prefix families eliminated by pure kernel-decided divisibility / QR checks.

/-!
# Box Closure (`3^1, 5^2, 7^(≥2), 37^(≥1)` and Four Primes `≥ 213`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2`:
no odd weird `n < 10^21` with primitive abundance (all proper divisors deficient),
prime-power factorization `[(3, 1), (5, 2), (7, e7), (37, e37), (p1, a1), (p2, a2), (p3, a3), (p4, a4)]`,
`e7 ≥ 2`, `e37 ≥ 1`, and odd primes `213 ≤ p1 < p2 < p3 < p4` exists.
-/

namespace Erdos470Box213P37H2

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
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private lemma abundance_product_bound {e7 e37 p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (75 * 6 * 36 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (124 * 7 * 37 * b1 * b2 * b3 * b4) := by
  have h7 := sigmaPE_mul_sub_lt_of_le (b := 7) (by decide) le_rfl e7
  have h37 := sigmaPE_mul_sub_lt_of_le (b := 37) (by decide) le_rfl e37
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h7 h37) ht1) ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 124 * 75)
  calc (124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (75 * 6 * 36 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = (124 * 75) * ((((((sigmaPE 7 e7 * 6) * (sigmaPE 37 e37 * 36)) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (124 * 75) * ((((((7 ^ e7 * 7) * (37 ^ e37 * 37)) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
    _ = (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (124 * 7 * 37 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_general {e7 e37 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_223 : 223 ≤ p1) (hp2_227 : 227 ≤ p2) (hp3_229 : 229 ≤ p3) (hp4_233 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 452 ∧ p2 < 695 ∧
    50 * (124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e7 := e7) (e37 := e37)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 452) (b2 := 454) (b3 := 456) (b4 := 458) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    have hconst : 124 * 7 * 37 * 452 * 454 * 456 * 458 ≤ 2 * (75 * 6 * 36 * 451 * 453 * 455 * 457) := by norm_num
    have hlt : sn * (75 * 6 * 36 * 451 * 453 * 455 * 457) < (2 * n) * (75 * 6 * 36 * 451 * 453 * 455 * 457) := by
      calc sn * (75 * 6 * 36 * 451 * 453 * 455 * 457)
          < n * (124 * 7 * 37 * 452 * 454 * 456 * 458) := hprod
        _ ≤ n * (2 * (75 * 6 * 36 * 451 * 453 * 455 * 457)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (75 * 6 * 36 * 451 * 453 * 455 * 457) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e7 := e7) (e37 := e37)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 223) (b2 := 695) (b3 := 697) (b4 := 699) (by decide) (by decide) (by decide) (by decide)
      hp1_223 (by omega) (by omega) (by omega)
    have hconst : 124 * 7 * 37 * 223 * 695 * 697 * 699 ≤ 2 * (75 * 6 * 36 * 222 * 694 * 696 * 698) := by norm_num
    have hlt : sn * (75 * 6 * 36 * 222 * 694 * 696 * 698) < (2 * n) * (75 * 6 * 36 * 222 * 694 * 696 * 698) := by
      calc sn * (75 * 6 * 36 * 222 * 694 * 696 * 698)
          < n * (124 * 7 * 37 * 223 * 695 * 697 * 699) := hprod
        _ ≤ n * (2 * (75 * 6 * 36 * 222 * 694 * 696 * 698)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (75 * 6 * 36 * 222 * 694 * 696 * 698) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e7 := e7) (e37 := e37)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 223) (b2 := 227) (b3 := 229) (b4 := 233) (by decide) (by decide) (by decide) (by decide)
      hp1_223 hp2_227 hp3_229 hp4_233
    have hconst : 50 * (124 * 7 * 37 * 223 * 227 * 229 * 233) ≤
        101 * (75 * 6 * 36 * 222 * 226 * 228 * 232) := by norm_num
    have hlt : (50 * sn) * (75 * 6 * 36 * 222 * 226 * 228 * 232) <
        (101 * n) * (75 * 6 * 36 * 222 * 226 * 228 * 232) := by
      calc (50 * sn) * (75 * 6 * 36 * 222 * 226 * 228 * 232)
          = 50 * (sn * (75 * 6 * 36 * 222 * 226 * 228 * 232)) := by ring
        _ < 50 * (n * (124 * 7 * 37 * 223 * 227 * 229 * 233)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (50 * (124 * 7 * 37 * 223 * 227 * 229 * 233)) := by ring
        _ ≤ n * (101 * (75 * 6 * 36 * 222 * 226 * 228 * 232)) := Nat.mul_le_mul_left n hconst
        _ = (101 * n) * (75 * 6 * 36 * 222 * 226 * 228 * 232) := by ring
    have h50 : 50 * sn < 101 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 50 * (sn - 2 * n) + 50 * (2 * n) = 50 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h101 : 101 * n = n + 50 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h101]; exact h50)

private lemma fixed_base_ab_contra {B sB p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hB : 0 < B) (hsB : 0 < sB)
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4)
    (hconst : sB * b1 * b2 * b3 * b4 ≤ 2 * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)))
    (hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) : False := by
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht1 ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (Nat.mul_pos hsB hB)
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hprod : sn * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) < n * (sB * b1 * b2 * b3 * b4) := by
    calc sn * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
        = (sB * B) * ((((sigmaPE p1 a1 * (b1 - 1)) * (sigmaPE p2 a2 * (b2 - 1))) *
            (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by dsimp only [sn]; ring
      _ < (sB * B) * ((((p1 ^ a1 * b1) * (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
      _ = n * (sB * b1 * b2 * b3 * b4) := by dsimp only [n]; ring
  have hlt : sn * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
      (2 * n) * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) := by
    calc sn * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
        < n * (sB * b1 * b2 * b3 * b4) := hprod
      _ ≤ n * (2 * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * (B * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) := by ring
  exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)

private lemma two_tail_ab_gt {m2 sm2 p2 p3 a3 p4 a4 : ℕ}
    (hm2 : 0 < m2) (hsm2 : 0 < sm2)
    (hp2 : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (m2 * p3 ^ a3 * p4 ^ a4) < sm2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * m2 * (p2 + 1) * (p2 + 3) < sm2 * (p2 + 2) * (p2 + 4) := by
  have ht3 := sigmaPE_mul_sub_lt_of_le (b := p2 + 2) (by omega) hp23 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := p2 + 4) (by omega) (by omega) a4
  simp only [show p2 + 2 - 1 = p2 + 1 by omega, show p2 + 4 - 1 = p2 + 3 by omega] at ht3 ht4
  have hm := Nat.mul_lt_mul_of_lt_of_lt ht3 ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm hsm2
  have h1 : 2 * (m2 * p3 ^ a3 * p4 ^ a4) * ((p2 + 1) * (p2 + 3)) <
      (sm2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p2 + 1) * (p2 + 3)) :=
    Nat.mul_lt_mul_of_pos_right hAb (by positivity)
  have h2 : (sm2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p2 + 1) * (p2 + 3)) <
      (sm2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by
    calc (sm2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p2 + 1) * (p2 + 3))
        = sm2 * ((sigmaPE p3 a3 * (p2 + 1)) * (sigmaPE p4 a4 * (p2 + 3))) := by ring
      _ < sm2 * ((p3 ^ a3 * (p2 + 2)) * (p4 ^ a4 * (p2 + 4))) := hsc
      _ = (sm2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by ring
  have h3 : (2 * m2 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4) <
      (sm2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := by
    calc (2 * m2 * (p2 + 1) * (p2 + 3)) * (p3 ^ a3 * p4 ^ a4)
        = 2 * (m2 * p3 ^ a3 * p4 ^ a4) * ((p2 + 1) * (p2 + 3)) := by ring
      _ < (sm2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((p2 + 1) * (p2 + 3)) := h1
      _ < (sm2 * (p2 + 2) * (p2 + 4)) * (p3 ^ a3 * p4 ^ a4) := h2
  exact Nat.lt_of_mul_lt_mul_right h3

/- ### Part 2: Interval coverage engine and six-lift closure of `Δ ≥ 18` -/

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
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using h1)
      have hb_hi : b ≤ U' := by
        have h1 : t - L0 ≤ U' * q := by omega
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h1)
      obtain ⟨T1, hT1B, hT1sum⟩ := hB_cov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m' * q).properDivisors := by
        intro x hx
        have hxb := hB_sub x (hT1B hx)
        have hxm' : x ∣ m' := dvd_trans hxb.1 ⟨q ^ j, rfl⟩
        have hx_le : x ≤ m' := Nat.le_of_dvd hm'_pos hxm'
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm' ⟨q, rfl⟩, by nlinarith⟩
      have hT2'_sub : T2' ⊆ (m' * q).properDivisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxm := Nat.mem_properDivisors.mp (hT2m hx)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact (hB_sub _ (hT1B hx1)).2 ⟨y, mul_comm y q⟩
      have hT2'_sum : ∑ d ∈ T2', d = q * b := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private def divSmall7 : List ℕ := [37, 25, 15, 5, 3, 1]
private def div3675 : List ℕ := [3675, 1225, 735, 525, 245, 175, 147, 105, 75, 49, 35, 25, 21, 15, 7, 5, 3, 1]
private def div135975Prop : List ℕ := [45325, 27195, 19425, 9065, 6475, 5439, 3885, 3675, 2775, 1813, 1295, 1225, 925, 777, 735, 555, 525, 259, 245, 185, 175, 147, 111, 105, 75, 49, 37, 35, 25, 21, 15, 7, 5, 3, 1]

private lemma divSmall7_cov : ∀ t, 40 ≤ t → t ≤ 46 → ∃ T ⊆ divSmall7.toFinset, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval (by decide : divSmall7.Nodup)
    (by decide : coversInterval divSmall7 40 46 = true)

private lemma div3675_cov : ∀ t, 18 ≤ t → t ≤ 54 → ∃ T ⊆ div3675.toFinset, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval (by decide : div3675.Nodup)
    (by decide : coversInterval div3675 18 54 = true)

private lemma div135975_cov : ∀ t, 18 ≤ t → t ≤ 132591 → ∃ T ⊆ (135975 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hcov := finset_cover_of_coversInterval (by decide : div135975Prop.Nodup)
    (by decide : coversInterval div135975Prop 18 132591 = true)
  have hsub : div135975Prop.toFinset ⊆ (135975 : ℕ).properDivisors := by
    intro d hd
    have hall : div135975Prop.all (fun x => decide (135975 % x == 0) && decide (x < 135975)) = true := by decide
    have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := hcov t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma case_large_delta {e7 e37 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he7 : 2 ≤ e7) (he37 : 1 ≤ e37)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (_ha4 : 0 < a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 223 ≤ p1) (hp1_hi : p1 < 452)
    (hp2_lo : 227 ≤ p2) (hp2_hi : p2 < 695)
    (hp3_lo : 229 ≤ p3) (hp3_hi : p3 < 381159)
    (hp4_hi : p4 < 634416881)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hDel_lt : 50 * Δ < n) (h18 : 18 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  set k7 := e7 - 2
  set k37 := e37 - 1
  set m0 : ℕ := 135975
  set U0 : ℕ := 132591
  set m1 := m0 * 7 ^ k7
  set m2 := m1 * 37 ^ k37
  set m3 := m2 * p1 ^ a1
  set m4 := m3 * p2 ^ a2
  set m5 := m4 * p3 ^ a3
  have hm0_pos : 0 < m0 := by decide
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp1_p.pos _)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hp2_p.pos _)
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (pow_pos hp3_p.pos _)
  have hndvd_pr : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := fun hp hq hne hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  -- Lift 1: 7^k7 using divSmall7 (L0 = 40)
  have hB7_sub : ∀ b ∈ divSmall7.toFinset, b ∣ m0 ∧ ¬ 7 ∣ b := by
    intro b hb
    have hall : divSmall7.all (fun x => decide (135975 % x == 0) && decide (x % 7 != 0)) = true := by decide
    have h1 := List.all_eq_true.mp hall b (List.mem_toFinset.mp hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero h1.1, fun hd => h1.2 (Nat.mod_eq_zero_of_dvd hd)⟩
  have hcov1 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := divSmall7.toFinset) (L0 := 40)
      hm0_pos (by decide) hB7_sub (fun r hr1 hr2 => divSmall7_cov r hr1 (by omega))
      (by norm_num) div135975_cov k7
  have hU1_ge : U0 ≤ U0 * 7 ^ k7 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
  -- Lift 2: 37^k37 using div3675 (L0 = 18)
  have hB37_sub : ∀ b ∈ div3675.toFinset, b ∣ m1 ∧ ¬ 37 ∣ b := by
    intro b hb
    have hall : div3675.all (fun x => decide (135975 % x == 0) && decide (x % 37 != 0)) = true := by decide
    have h1 := List.all_eq_true.mp hall b (List.mem_toFinset.mp hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h1
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero h1.1) ⟨7 ^ k7, rfl⟩, fun hd => h1.2 (Nat.mod_eq_zero_of_dvd hd)⟩
  have hcov2 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 * 37 ^ k37 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := div3675.toFinset) (L0 := 18)
      hm1_pos (by decide) hB37_sub (fun r hr1 hr2 => div3675_cov r hr1 (by omega))
      (le_trans (by norm_num) (Nat.add_le_add_right hU1_ge 1)) hcov1 k37
  have hU2_ge : U0 ≤ U0 * 7 ^ k7 * 37 ^ k37 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  -- Coprimality helpers for p1, p2, p3, p4 against m2 = 135975 * 7^k7 * 37^k37
  have hp_nm2 : ∀ {p : ℕ}, p.Prime → 223 ≤ p → ¬ p ∣ m2 := by
    intro p hp hp223 hd
    have hd1 : p ∣ 135975 * 7 ^ k7 * 37 ^ k37 := hd
    rcases hp.dvd_mul.mp hd1 with h1 | h37
    · rcases hp.dvd_mul.mp h1 with h135 | h7
      · have h0 : p ∣ 3 * 5 * 5 * 7 * 7 * 37 := by simpa using h135
        rcases hp.dvd_mul.mp h0 with ha | h37'
        · rcases hp.dvd_mul.mp ha with hb | h7b
          · rcases hp.dvd_mul.mp hb with hc | h7a
            · rcases hp.dvd_mul.mp hc with hd' | h5b
              · rcases hp.dvd_mul.mp hd' with h3 | h5a
                · have := Nat.le_of_dvd (by decide) h3; omega
                · have := Nat.le_of_dvd (by decide) h5a; omega
              · have := Nat.le_of_dvd (by decide) h5b; omega
            · have := Nat.le_of_dvd (by decide) h7a; omega
          · have := Nat.le_of_dvd (by decide) h7b; omega
        · have := Nat.le_of_dvd (by decide) h37'; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h7); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h37); omega
  -- Lift 3: p1^a1
  have hp1_nm2 : ¬ p1 ∣ m2 := hp_nm2 hp1_p hp1_lo
  have hB2_sub : ∀ b ∈ m2.properDivisors, b ∣ m2 ∧ ¬ p1 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpd => hp1_nm2 (dvd_trans hpd (Nat.mem_properDivisors.mp hb).1)⟩
  have hB2_cov : ∀ r, 18 ≤ r → r ≤ 18 + p1 - 1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov2 r hr1 (le_trans (by omega : r ≤ U0) hU2_ge)
  have hU2_ok : 18 + p1 * 18 ≤ U0 * 7 ^ k7 * 37 ^ k37 + 1 :=
    le_trans (by omega : 18 + p1 * 18 ≤ U0 + 1) (Nat.add_le_add_right hU2_ge 1)
  have hcov3 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m2.properDivisors) (L0 := 18) hm2_pos (by omega) hB2_sub hB2_cov hU2_ok hcov2 a1
  have hU3_ge : 29567793 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 := by
    have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
    exact le_trans (by norm_num) (Nat.mul_le_mul hU2_ge hp1a)
  -- Lift 4: p2^a2
  have hp2_nm3 : ¬ p2 ∣ m3 := by
    intro h; rcases hp2_p.dvd_mul.mp h with hm2d | ha1d
    · exact hp_nm2 hp2_p (by omega) hm2d
    · exact hndvd_pr hp2_p hp1_p (by omega) (hp2_p.dvd_of_dvd_pow ha1d)
  have hB3_sub : ∀ b ∈ m3.properDivisors, b ∣ m3 ∧ ¬ p2 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpd => hp2_nm3 (dvd_trans hpd (Nat.mem_properDivisors.mp hb).1)⟩
  have hB3_cov : ∀ r, 18 ≤ r → r ≤ 18 + p2 - 1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov3 r hr1 (le_trans (by omega : r ≤ 29567793) hU3_ge)
  have hU3_ok : 18 + p2 * 18 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 + 1 :=
    le_trans (by omega : 18 + p2 * 18 ≤ 29567793 + 1) (Nat.add_le_add_right hU3_ge 1)
  have hcov4 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 18) hm3_pos (by omega) hB3_sub hB3_cov hU3_ok hcov3 a2
  have hU4_ge : 6711889011 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 := by
    have hp2a : 227 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
    exact le_trans (by norm_num) (Nat.mul_le_mul hU3_ge hp2a)
  -- Lift 5: p3^a3
  have hp3_nm4 : ¬ p3 ∣ m4 := by
    intro h; rcases hp3_p.dvd_mul.mp h with hm3d | ha2d
    · rcases hp3_p.dvd_mul.mp hm3d with hm2d | ha1d
      · exact hp_nm2 hp3_p (by omega) hm2d
      · exact hndvd_pr hp3_p hp1_p (by omega) (hp3_p.dvd_of_dvd_pow ha1d)
    · exact hndvd_pr hp3_p hp2_p (by omega) (hp3_p.dvd_of_dvd_pow ha2d)
  have hB4_sub : ∀ b ∈ m4.properDivisors, b ∣ m4 ∧ ¬ p3 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpd => hp3_nm4 (dvd_trans hpd (Nat.mem_properDivisors.mp hb).1)⟩
  have hB4_cov : ∀ r, 18 ≤ r → r ≤ 18 + p3 - 1 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov4 r hr1 (le_trans (by omega : r ≤ 6711889011) hU4_ge)
  have hU4_ok : 18 + p3 * 18 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 + 1 :=
    le_trans (by omega : 18 + p3 * 18 ≤ 6711889011 + 1) (Nat.add_le_add_right hU4_ge 1)
  have hcov5 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 →
      ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m4.properDivisors) (L0 := 18) hm4_pos (by omega) hB4_sub hB4_cov hU4_ok hcov4 a3
  have hU5_ge : 1537022583519 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hp3a : 229 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
    exact le_trans (by norm_num) (Nat.mul_le_mul hU4_ge hp3a)
  -- Lift 6: p4^a4
  have hp4_nm5 : ¬ p4 ∣ m5 := by
    intro h; rcases hp4_p.dvd_mul.mp h with hm4d | ha3d
    · rcases hp4_p.dvd_mul.mp hm4d with hm3d | ha2d
      · rcases hp4_p.dvd_mul.mp hm3d with hm2d | ha1d
        · exact hp_nm2 hp4_p (by omega) hm2d
        · exact hndvd_pr hp4_p hp1_p (by omega) (hp4_p.dvd_of_dvd_pow ha1d)
      · exact hndvd_pr hp4_p hp2_p (by omega) (hp4_p.dvd_of_dvd_pow ha2d)
    · exact hndvd_pr hp4_p hp3_p (by omega) (hp4_p.dvd_of_dvd_pow ha3d)
  have hB5_sub : ∀ b ∈ m5.properDivisors, b ∣ m5 ∧ ¬ p4 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpd => hp4_nm5 (dvd_trans hpd (Nat.mem_properDivisors.mp hb).1)⟩
  have hB5_cov : ∀ r, 18 ≤ r → r ≤ 18 + p4 - 1 → ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov5 r hr1 (le_trans (by omega : r ≤ 1537022583519) hU5_ge)
  have hU5_ok : 18 + p4 * 18 ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 + 1 :=
    le_trans (by omega : 18 + p4 * 18 ≤ 1537022583519 + 1) (Nat.add_le_add_right hU5_ge 1)
  have hcov6 : ∀ t, 18 ≤ t → t ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 →
      ∃ T ⊆ (m5 * p4 ^ a4).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m5.properDivisors) (L0 := 18) hm5_pos (by omega) hB5_sub hB5_cov hU5_ok hcov5 a4
  have hm5_eq : m5 * p4 ^ a4 = n := by
    have h7_eq : 49 * 7 ^ k7 = 7 ^ e7 := by
      have : 7 ^ 2 * 7 ^ k7 = 7 ^ (2 + k7) := (pow_add 7 2 k7).symm
      rw [show (49 : ℕ) = 7 ^ 2 by decide, this, show 2 + k7 = e7 by omega]
    have h37_eq : 37 * 37 ^ k37 = 37 ^ e37 := by rw [← pow_succ', Nat.sub_add_cancel he37]
    rw [hn_eq]; dsimp only [m5, m4, m3, m2, m1, m0]
    calc 135975 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
        = 75 * (49 * 7 ^ k7) * (37 * 37 ^ k37) * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
      _ = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [h7_eq, h37_eq]
  have hΔ_le : Δ ≤ U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    set U6 := U0 * 7 ^ k7 * 37 ^ k37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    have hEq : U0 * n = m0 * U6 := by
      rw [← hm5_eq]; dsimp only [U6, m5, m4, m3, m2, m1]; ring
    have h1 : (50 * U0) * Δ < U0 * n := by
      calc (50 * U0) * Δ = U0 * (50 * Δ) := by ring
        _ < U0 * n := Nat.mul_lt_mul_of_pos_left hDel_lt (by decide)
    have h2 : U0 * n ≤ (50 * U0) * U6 := by
      rw [hEq]; exact Nat.mul_le_mul_right U6 (by decide : m0 ≤ 50 * U0)
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2))
  obtain ⟨T, hT, hs⟩ := hcov6 Δ h18 hΔ_le
  rw [hm5_eq] at hT
  exact ⟨T, hT, hs⟩

/- ### Part 3: Elimination of `Δ ∈ {2, 14}` -/

private def qrPairs : List (ℕ × ℕ) := [(19, 199411), (107, 50079290986288516948354744811035), (89, 526807005835216593886842679), (37, 96068509339), (151, 425021430996567349671854096638566139059703607), (127, 30790515292689894969866990722818747159), (31, 303908791), (47, 4626135339999)]

private def notSqQR (x : ℕ) : Bool :=
  qrPairs.any fun (m, mask) => !Nat.testBit mask (x % m)

private lemma qrPairs_ok :
    qrPairs.all (fun (m, mask) => decide (0 < m) && (List.range m).all (fun r => Nat.testBit mask ((r * r) % m))) = true := by
  decide

private lemma notSqQR_sq_false (w : ℕ) : notSqQR (w * w) = false := by
  rw [notSqQR, Bool.eq_false_iff]
  intro h
  rw [List.any_eq_true] at h
  rcases h with ⟨⟨m, mask⟩, hmem, hbit⟩
  have hok := List.all_eq_true.mp qrPairs_ok (m, mask) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hr : w % m ∈ List.range m := List.mem_range.mpr (Nat.mod_lt w hok.1)
  have htrue := List.all_eq_true.mp hok.2 (w % m) hr
  rw [← Nat.mul_mod] at htrue
  simp [htrue] at hbit

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
private def noSmallFactor (p : ℕ) : Bool := smallPrimes.all fun d => p % d != 0
private def isCandA1 (p : ℕ) : Bool :=
  p % 3 == 1 && p % 5 != 4 && (p + 1) % 37 != 0 && noSmallFactor p
private def isCandA2 (p : ℕ) : Bool :=
  p % 3 == 2 && (p * p + p + 1) % 37 != 0 && noSmallFactor p

private lemma noSmallFactor_of_prime {p : ℕ} (hp : p.Prime) (hlo : 223 ≤ p) : noSmallFactor p = true := by
  rw [noSmallFactor, List.all_eq_true]
  intro d hd
  have hdb : 2 ≤ d ∧ d ≤ 53 := by
    have hall : smallPrimes.all (fun x => decide (2 ≤ x) && decide (x ≤ 53)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo => allPow2 f k lo && allPow2 f k (lo + 2 ^ k)

private lemma allPow2_sound {f : ℕ → Bool} :
    ∀ k lo, allPow2 f k lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, h, x, h1, h2 => by
    have : x = lo := by omega
    subst this; exact h
  | k + 1, lo, h, x, h1, h2 => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ k
    · exact allPow2_sound k lo h.1 x h1 hlt
    · exact allPow2_sound k (lo + 2 ^ k) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

private def pA1_418 : List ℕ := [223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397]
private def pA1_594 : List ℕ := [223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577]
private def pA1_2920 : List ℕ := [223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917]
private def pA1_3192 : List ℕ := [223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3187]
private def pA2_415 : List ℕ := [227, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 383, 389, 401]
private def pA2_587 : List ℕ := [227, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 557, 563, 569]
private def pA2_2920 : List ℕ := [227, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499, 1511, 1523, 1553, 1559, 1571, 1583, 1607, 1613, 1619, 1637, 1667, 1697, 1709, 1721, 1733, 1787, 1811, 1847, 1871, 1877, 1889, 1901, 1907, 1931, 1949, 1973, 1979, 1997, 2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099, 2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243, 2273, 2297, 2309, 2333, 2339, 2351, 2381, 2393, 2399, 2411, 2417, 2423, 2441, 2447, 2459, 2477, 2531, 2543, 2549, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699, 2729, 2741, 2753, 2777, 2789, 2819, 2837, 2843, 2861, 2879, 2897, 2903, 2909]

private lemma mem_pA1_418 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 418) (hc : isCandA1 p = true) : p ∈ pA1_418 := by
  have hall : allPow2 (fun x => !(x < 418) || !isCandA1 x || pA1_418.any (· == x)) 8 223 = true := by decide
  have hx := allPow2_sound 8 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA1_594 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 594) (hc : isCandA1 p = true) : p ∈ pA1_594 := by
  have hall : allPow2 (fun x => !(x < 594) || !isCandA1 x || pA1_594.any (· == x)) 9 223 = true := by decide
  have hx := allPow2_sound 9 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA1_2920 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 2920) (hc : isCandA1 p = true) : p ∈ pA1_2920 := by
  have hall : allPow2 (fun x => !(x < 2920) || !isCandA1 x || pA1_2920.any (· == x)) 12 223 = true := by decide
  have hx := allPow2_sound 12 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA1_3192 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 3192) (hc : isCandA1 p = true) : p ∈ pA1_3192 := by
  have hall : allPow2 (fun x => !(x < 3192) || !isCandA1 x || pA1_3192.any (· == x)) 12 223 = true := by decide
  have hx := allPow2_sound 12 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA2_415 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 415) (hc : isCandA2 p = true) : p ∈ pA2_415 := by
  have hall : allPow2 (fun x => !(x < 415) || !isCandA2 x || pA2_415.any (· == x)) 8 223 = true := by decide
  have hx := allPow2_sound 8 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA2_587 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 587) (hc : isCandA2 p = true) : p ∈ pA2_587 := by
  have hall : allPow2 (fun x => !(x < 587) || !isCandA2 x || pA2_587.any (· == x)) 9 223 = true := by decide
  have hx := allPow2_sound 9 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private lemma mem_pA2_2920 {p : ℕ} (hlo : 223 ≤ p) (hhi : p < 2920) (hc : isCandA2 p = true) : p ∈ pA2_2920 := by
  have hall : allPow2 (fun x => !(x < 2920) || !isCandA2 x || pA2_2920.any (· == x)) 12 223 = true := by decide
  have hx := allPow2_sound 12 223 hall p hlo (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hc] at hx
  rcases hx with (h1 | h2) | h3
  · omega
  · exact absurd h2 (by decide)
  · rcases List.any_eq_true.mp h3 with ⟨y, hy, heq⟩; rw [beq_iff_eq] at heq; rwa [← heq]

private abbrev lim21 : ℕ := 10 ^ 21
private abbrev base41 : ℕ := 6662775
private abbrev sbase41 : ℕ := 13198312
private abbrev base61 : ℕ := 326475975
private abbrev sbase61 : ℕ := 646754984
private abbrev base91 : ℕ := 111981259425
private abbrev sbase91 : ℕ := 221837228096

private def checkA4_1 (M sM p3 : ℕ) : Bool :=
  if M * (p3 + 2) >= lim21 then true
  else if sM >= 2 * M then true
  else
    let D := 2 * M - sM
    if D * (p3 + 2) > sM - 2 then true
    else if M * (sM - 14) >= lim21 * D then true
    else ((sM - 2) % D != 0) && ((sM - 14) % D != 0)

private def checkA4_2 (M sM p3 : ℕ) : Bool :=
  if M * (p3 + 2) * (p3 + 2) >= lim21 then true
  else if sM >= 2 * M then true
  else
    let D := 2 * M - sM
    if D * (p3 + 1) >= sM then true
    else
      let q := sM / D
      if M * q * q >= lim21 then true
      else
        notSqQR (sM * sM + 4 * D * (sM - 2)) &&
        notSqQR (sM * sM + 4 * D * (sM - 14))

private lemma checkA4_1_contra {M sM p3 p4 Δ : ℕ}
    (hck : checkA4_1 M sM p3 = true)
    (hp34 : p3 + 2 ≤ p4) (hDef : sM < 2 * M) (h14 : 14 < sM)
    (hlim : M * p4 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (heq : sM * (p4 + 1) = 2 * M * p4 + Δ) : False := by
  have hM_lt : ¬ (M * (p3 + 2) ≥ lim21) := by
    have : M * (p3 + 2) ≤ M * p4 := Nat.mul_le_mul_left M hp34
    dsimp only [lim21]; omega
  have hsM_lt : ¬ (sM ≥ 2 * M) := by omega
  set D := 2 * M - sM
  have hDp4 : D * p4 = sM - Δ := by
    have h1 : D * p4 + sM * p4 = 2 * M * p4 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hDef)]
    have h2 : sM * (p4 + 1) = sM * p4 + sM := by ring
    omega
  have hD_le : ¬ (D * (p3 + 2) > sM - 2) := by
    have h1 : D * (p3 + 2) ≤ D * p4 := Nat.mul_le_mul_left D hp34
    have h2 : sM - Δ ≤ sM - 2 := by rcases hΔ with rfl | rfl <;> omega
    omega
  have hM_lim : ¬ (M * (sM - 14) ≥ lim21 * D) := by
    have h1 : M * (sM - 14) ≤ M * (sM - Δ) := Nat.mul_le_mul_left M (by rcases hΔ with rfl | rfl <;> omega)
    have h2 : M * (sM - Δ) = (M * p4) * D := by rw [← hDp4]; ring
    have h3 : (M * p4) * D < lim21 * D := Nat.mul_lt_mul_of_pos_right hlim (by dsimp only [D]; omega)
    omega
  dsimp only [D] at hD_le hM_lim
  unfold checkA4_1 at hck
  simp only [hM_lt, hsM_lt, hD_le, hM_lim, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hck
  have hmod : (sM - Δ) % D = 0 := Nat.mod_eq_zero_of_dvd ⟨p4, hDp4.symm⟩
  rcases hΔ with rfl | rfl
  · exact hck.1 hmod
  · exact hck.2 hmod

private lemma checkA4_2_contra {M sM p3 p4 Δ : ℕ}
    (hck : checkA4_2 M sM p3 = true)
    (hp34 : p3 + 2 ≤ p4) (hDef : sM < 2 * M) (h14 : 14 < sM)
    (hlim : M * p4 ^ 2 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (heq : sM * (p4 ^ 2 + p4 + 1) = 2 * M * p4 ^ 2 + Δ) : False := by
  have hp4_sq : p4 ^ 2 = p4 * p4 := by ring
  have hM_lt : ¬ (M * (p3 + 2) * (p3 + 2) ≥ lim21) := by
    have h1 : (p3 + 2) * (p3 + 2) ≤ p4 * p4 := Nat.mul_le_mul hp34 hp34
    have h2 : M * (p3 + 2) * (p3 + 2) ≤ M * p4 ^ 2 := by
      rw [hp4_sq, mul_assoc]; exact Nat.mul_le_mul_left M h1
    dsimp only [lim21]; omega
  have hsM_lt : ¬ (sM ≥ 2 * M) := by omega
  set D := 2 * M - sM
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp4 : D * (p4 * p4) = sM * p4 + (sM - Δ) := by
    have h1 : D * (p4 * p4) + sM * (p4 * p4) = 2 * M * (p4 * p4) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hDef)]
    have h2 : sM * (p4 * p4 + p4 + 1) = sM * (p4 * p4) + sM * p4 + sM := by ring
    have heq' : sM * (p4 * p4 + p4 + 1) = 2 * M * (p4 * p4) + Δ := by rwa [hp4_sq] at heq
    omega
  have hD_lt_sM : ¬ (D * (p3 + 1) ≥ sM) := by
    have hAb : 2 * (M * p4 ^ 2) < sM * sigmaPE p4 2 := by
      have hs2 : sigmaPE p4 2 = p4 ^ 2 + p4 + 1 := by simp [sigmaPE]; ring
      have hmul2 : 2 * (M * p4 ^ 2) = 2 * M * p4 ^ 2 := by ring
      rw [hs2, hmul2, heq]; rcases hΔ with rfl | rfl <;> omega
    have hlt := sigmaPE_mul_sub_lt (p := p4) (by omega) 2
    have h1 : (2 * M * p4 ^ 2) * (p4 - 1) < (sM * p4) * p4 ^ 2 := by
      calc (2 * M * p4 ^ 2) * (p4 - 1)
          < (sM * sigmaPE p4 2) * (p4 - 1) := Nat.mul_lt_mul_of_pos_right (by simpa [mul_assoc] using hAb) (by omega)
        _ = sM * (sigmaPE p4 2 * (p4 - 1)) := by ring
        _ < sM * (p4 * p4 ^ 2) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = (sM * p4) * p4 ^ 2 := by ring
    have h2 : 2 * M * (p4 - 1) < sM * p4 := Nat.lt_of_mul_lt_mul_right (by
      calc (2 * M * (p4 - 1)) * p4 ^ 2 = (2 * M * p4 ^ 2) * (p4 - 1) := by ring
        _ < (sM * p4) * p4 ^ 2 := h1)
    have h3 : D * (p4 - 1) + sM * (p4 - 1) = 2 * M * (p4 - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hDef)]
    have h4 : sM * (p4 - 1) + sM = sM * p4 := by
      have : sM * (p4 - 1) + sM * 1 = sM * ((p4 - 1) + 1) := by rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p4)] using this
    have h5 : D * (p4 - 1) < sM := by omega
    have h6 : D * (p3 + 1) ≤ D * (p4 - 1) := Nat.mul_le_mul_left D (by omega)
    omega
  have hsM_lt_Dp4 : sM < D * p4 := by
    have h1 : sM * p4 < (D * p4) * p4 := by
      have : sM - Δ > 0 := by rcases hΔ with rfl | rfl <;> omega
      rw [mul_assoc]; omega
    exact Nat.lt_of_mul_lt_mul_right h1
  set q := sM / D
  have hq_le : q ≤ p4 := Nat.div_le_of_le_mul (le_of_lt hsM_lt_Dp4)
  have hMq_lt : ¬ (M * q * q ≥ lim21) := by
    have h1 : q * q ≤ p4 * p4 := Nat.mul_le_mul hq_le hq_le
    have h2 : M * q * q ≤ M * p4 ^ 2 := by rw [hp4_sq, mul_assoc]; exact Nat.mul_le_mul_left M h1
    dsimp only [lim21]; omega
  dsimp only [D] at hD_lt_sM
  dsimp only [q, D] at hMq_lt
  unfold checkA4_2 at hck
  simp only [hM_lt, hsM_lt, hD_lt_sM, hMq_lt, ↓reduceIte, Bool.and_eq_true] at hck
  have hge : sM ≤ 2 * D * p4 := by
    calc sM ≤ D * p4 := le_of_lt hsM_lt_Dp4
      _ ≤ 2 * (D * p4) := by omega
      _ = 2 * D * p4 := by ring
  set w := 2 * D * p4 - sM
  have hw_sq : w * w = sM * sM + 4 * D * (sM - Δ) := by
    have hw_add : w + sM = 2 * D * p4 := Nat.sub_add_cancel hge
    have h1 : (w + sM) * (w + sM) = 4 * D * (D * (p4 * p4)) := by rw [hw_add]; ring
    rw [hDp4] at h1
    have h2 : (w + sM) * (w + sM) = w * w + 2 * w * sM + sM * sM := by ring
    have h3 : 4 * D * (sM * p4 + (sM - Δ)) = 2 * (w + sM) * sM + 4 * D * (sM - Δ) := by rw [hw_add]; ring
    have h4 : 2 * (w + sM) * sM = 2 * w * sM + (sM * sM + sM * sM) := by ring
    omega
  have hfalse := notSqQR_sq_false w
  rw [hw_sq] at hfalse
  rcases hΔ with rfl | rfl
  · rw [hfalse] at hck; exact absurd hck.1 (by decide)
  · rw [hfalse] at hck; exact absurd hck.2 (by decide)

private def check91 : Bool :=
  pA1_418.all fun p1 =>
    let m1 := base91 * p1
    let sm1 := sbase91 * (p1 + 1)
    pA1_594.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2
        let sm2 := sm1 * (p2 + 1)
        if m2 * (p2 + 2) * (p2 + 4) >= lim21 then true
        else
          pA1_594.all fun p3 =>
            if p3 <= p2 then true
            else
              let M := m2 * p3
              if M * (p3 + 2) >= lim21 then true
              else sm2 * (p3 + 1) >= 2 * M

private def check61 : Bool :=
  pA1_418.all fun p1 =>
    let m1 := base61 * p1
    let sm1 := sbase61 * (p1 + 1)
    pA1_594.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2
        let sm2 := sm1 * (p2 + 1)
        if sm2 * (p2 + 2) * (p2 + 4) <= 2 * m2 * (p2 + 1) * (p2 + 3) then true
        else
          pA1_3192.all fun p3 =>
            if p3 <= p2 then true
            else checkA4_1 (m2 * p3) (sm2 * (p3 + 1)) p3

private def check41_2111 : Bool :=
  pA2_415.all fun p1 =>
    let m1 := base41 * p1 * p1
    let sm1 := sbase41 * (p1 * p1 + p1 + 1)
    pA1_594.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2
        let sm2 := sm1 * (p2 + 1)
        if sm2 * (p2 + 2) * (p2 + 4) <= 2 * m2 * (p2 + 1) * (p2 + 3) then true
        else
          pA1_2920.all fun p3 =>
            if p3 <= p2 then true
            else checkA4_1 (m2 * p3) (sm2 * (p3 + 1)) p3

private def check41_1211 : Bool :=
  pA1_418.all fun p1 =>
    let m1 := base41 * p1
    let sm1 := sbase41 * (p1 + 1)
    pA2_587.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2 * p2
        let sm2 := sm1 * (p2 * p2 + p2 + 1)
        if sm2 * (p2 + 2) * (p2 + 4) <= 2 * m2 * (p2 + 1) * (p2 + 3) then true
        else
          pA1_2920.all fun p3 =>
            if p3 <= p2 then true
            else checkA4_1 (m2 * p3) (sm2 * (p3 + 1)) p3

private def check41_1121 : Bool :=
  pA1_418.all fun p1 =>
    let m1 := base41 * p1
    let sm1 := sbase41 * (p1 + 1)
    pA1_594.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2
        let sm2 := sm1 * (p2 + 1)
        if sm2 * (p2 + 2) * (p2 + 4) <= 2 * m2 * (p2 + 1) * (p2 + 3) then true
        else
          pA2_2920.all fun p3 =>
            if p3 <= p2 then true
            else checkA4_1 (m2 * p3 * p3) (sm2 * (p3 * p3 + p3 + 1)) p3

private def check41_1112 : Bool :=
  pA1_418.all fun p1 =>
    let m1 := base41 * p1
    let sm1 := sbase41 * (p1 + 1)
    pA1_594.all fun p2 =>
      if p2 <= p1 then true
      else
        let m2 := m1 * p2
        let sm2 := sm1 * (p2 + 1)
        if sm2 * (p2 + 2) * (p2 + 4) <= 2 * m2 * (p2 + 1) * (p2 + 3) then true
        else
          pA1_2920.all fun p3 =>
            if p3 <= p2 then true
            else checkA4_2 (m2 * p3) (sm2 * (p3 + 1)) p3

private lemma check91_ok : check91 = true := by decide
private lemma check61_ok : check61 = true := by decide
private lemma check41_2111_ok : check41_2111 = true := by decide
private lemma check41_1211_ok : check41_1211 = true := by decide
private lemma check41_1121_ok : check41_1121 = true := by decide
private lemma check41_1112_ok : check41_1112 = true := by decide

private lemma cand_of_a1 {p : ℕ} (hp : p.Prime) (hlo : 223 ≤ p)
    (h3 : ¬ 3 ∣ sigmaPE p 1) (h5 : ¬ 5 ∣ sigmaPE p 1) (h37 : ¬ 37 ∣ sigmaPE p 1) :
    isCandA1 p = true ∧ sigmaPE p 1 % 3 = 2 := by
  have hs1 : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
  rw [hs1] at h3 h5 h37 ⊢
  have hp3 : p % 3 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hmod3 : p % 3 = 1 := by
    have : (p + 1) % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hmod5 : p % 5 ≠ 4 := fun h4 => h5 (Nat.dvd_of_mod_eq_zero (by omega))
  have hmod37 : (p + 1) % 37 ≠ 0 := fun h0 => h37 (Nat.dvd_of_mod_eq_zero h0)
  have hsf := noSmallFactor_of_prime hp hlo
  refine ⟨?_, by omega⟩
  simp only [isCandA1, hsf, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨hmod3, hmod5⟩, hmod37⟩, trivial⟩

private lemma cand_of_a2 {p : ℕ} (hp : p.Prime) (hlo : 223 ≤ p)
    (h3 : ¬ 3 ∣ sigmaPE p 2) (h37 : ¬ 37 ∣ sigmaPE p 2) :
    isCandA2 p = true ∧ sigmaPE p 2 % 3 = 1 := by
  have hs2 : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
  rw [hs2] at h3 h37 ⊢
  have hp3 : p % 3 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hsq : (p * p + p + 1) % 3 = ((p % 3) * (p % 3) + p % 3 + 1) % 3 := by
    set q := p / 3; set r := p % 3
    have h1 : p = 3 * q + r := (Nat.div_add_mod p 3).symm
    have h2 : p * p + p + 1 = 3 * (3 * q * q + 2 * q * r + q) + (r * r + r + 1) := by
      conv_lhs => rw [h1]
      ring
    rw [h2, Nat.mul_add_mod]
  have hmod3 : p % 3 = 2 := by
    have hne : (p * p + p + 1) % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
    have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hr with h1 | h2
    · rw [h1] at hsq; omega
    · exact h2
  have hs2_mod3 : (p * p + p + 1) % 3 = 1 := by rw [hsq, hmod3]
  have hmod37 : (p * p + p + 1) % 37 ≠ 0 := fun h0 => h37 (Nat.dvd_of_mod_eq_zero h0)
  have hsf := noSmallFactor_of_prime hp hlo
  refine ⟨?_, hs2_mod3⟩
  simp only [isCandA2, hsf, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨hmod3, hmod37⟩, trivial⟩

private lemma mod15_of_a3 {p : ℕ} (hp : p.Prime) (hlo : 223 ≤ p)
    (h3 : ¬ 3 ∣ sigmaPE p 3) (h5 : ¬ 5 ∣ sigmaPE p 3) :
    p % 3 = 1 ∧ p % 5 = 1 := by
  have hs3 : sigmaPE p 3 = (p + 1) * (p * p + 1) := by simp [sigmaPE]; ring
  rw [hs3] at h3 h5
  have h3p1 : ¬ 3 ∣ (p + 1) := fun h => h3 (dvd_mul_of_dvd_left h _)
  have h5p1 : ¬ 5 ∣ (p + 1) := fun h => h5 (dvd_mul_of_dvd_left h _)
  have h5sq : ¬ 5 ∣ (p * p + 1) := fun h => h5 (dvd_mul_of_dvd_right h _)
  have hp3 : p % 3 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp5 : p % 5 ≠ 0 := fun h0 => by
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hmod3 : p % 3 = 1 := by
    have : (p + 1) % 3 ≠ 0 := fun h0 => h3p1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hsq5 : (p * p + 1) % 5 = ((p % 5) * (p % 5) + 1) % 5 := by
    set q := p / 5; set r := p % 5
    have h1 : p = 5 * q + r := (Nat.div_add_mod p 5).symm
    have h2 : p * p + 1 = 5 * (5 * q * q + 2 * q * r) + (r * r + 1) := by
      conv_lhs => rw [h1]
      ring
    rw [h2, Nat.mul_add_mod]
  have hmod5 : p % 5 = 1 := by
    have h4 : p % 5 ≠ 4 := fun h => h5p1 (Nat.dvd_of_mod_eq_zero (by omega))
    have hsq : (p * p + 1) % 5 ≠ 0 := fun h0 => h5sq (Nat.dvd_of_mod_eq_zero h0)
    have hr : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by omega
    rcases hr with h1 | h2 | h3'
    · exact h1
    · exfalso; rw [h2] at hsq5; omega
    · exfalso; rw [h3'] at hsq5; omega
  exact ⟨hmod3, hmod5⟩

private lemma p_ge_241 {p : ℕ} (hp : p.Prime) (hlo : 225 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) : 241 ≤ p := by
  by_contra hlt; have : p < 241 := Nat.lt_of_not_ge hlt
  interval_cases p <;> first | omega | (norm_num at hp)

private lemma p_ge_271 {p : ℕ} (hp : p.Prime) (hlo : 243 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) : 271 ≤ p := by
  by_contra hlt; have : p < 271 := Nat.lt_of_not_ge hlt
  interval_cases p <;> first | omega | (norm_num at hp)

private lemma p_ge_277 {p : ℕ} (_hp : p.Prime) (hlo : 273 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) : 277 ≤ p := by
  by_contra hlt; have : p < 277 := Nat.lt_of_not_ge hlt
  interval_cases p <;> omega

private lemma mul_mod3_eq {a b c d e : ℕ} :
    (a * b * c * d * e) % 3 =
      ((a % 3) * (b % 3) * (c % 3) * (d % 3) * (e % 3)) % 3 := by
  simp [Nat.mul_mod]

private lemma split_exp_le1 {a1 a2 a3 a4 : ℕ} (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (h : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) ≤ 1) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by omega

private lemma split_exp_le2 {a1 a2 a3 a4 : ℕ} (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (h : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) ≤ 2) :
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
  have ha1 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
  have ha2 : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
  have ha3 : a3 = 1 ∨ a3 = 2 ∨ a3 = 3 := by omega
  have ha4 : a4 = 1 ∨ a4 = 2 ∨ a4 = 3 := by omega
  rcases ha1 with rfl|rfl|rfl <;> rcases ha2 with rfl|rfl|rfl <;> rcases ha3 with rfl|rfl|rfl <;> rcases ha4 with rfl|rfl|rfl <;> simp_all

private lemma mod_of_two_mul_add {S n q Δ : ℕ} (hdiv : q ∣ n) (heq : S = 2 * n + Δ) :
    S % q = Δ % q := by
  rcases hdiv with ⟨k, rfl⟩
  rw [heq, show 2 * (q * k) + Δ = q * (2 * k) + Δ by ring, Nat.mul_add_mod]

private lemma elim_91 {p1 p2 p3 p4 : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (_hp3_lo : 229 ≤ p3) (_hp4_lo : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA1 p1 = true) (hc2 : isCandA1 p2 = true) (hc3 : isCandA1 p3 = true)
    (hlim : base91 * p1 * p2 * p3 * p4 < 10 ^ 21)
    (hAb : 2 * (base91 * p1 * p2 * p3 * p4) < sbase91 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1)
    (hDef : sbase91 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (base91 * p1 * p2 * p3)) : False := by
  have hp1_hi : p1 < 418 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base91) (sB := sbase91) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 418) (b2 := 420) (b3 := 422) (b4 := 424) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 594 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base91) (sB := sbase91) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 594) (b3 := 596) (b4 := 598) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 594 := by
    by_contra hge
    have hge_n : 10 ^ 21 ≤ base91 * p1 * p2 * p3 * p4 := by
      have hp3' : 594 ≤ p3 := by omega
      have hp4' : 596 ≤ p4 := by omega
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base91 hp1_lo) hp2_lo) hp3') hp4')
    omega
  have hm1 : p1 ∈ pA1_418 := mem_pA1_418 hp1_lo hp1_hi hc1
  have hm2 : p2 ∈ pA1_594 := mem_pA1_594 (by omega) hp2_hi hc2
  have hm3 : p3 ∈ pA1_594 := mem_pA1_594 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check91_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hnot_lim2 : ¬ (base91 * p1 * p2 * (p2 + 2) * (p2 + 4) ≥ lim21) := by
    have hle : base91 * p1 * p2 * (p2 + 2) * (p2 + 4) ≤ base91 * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (base91 * p1 * p2) hp23) (by omega)
    dsimp only [lim21]; omega
  simp only [hnot_lim2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  have hnot_lim3 : ¬ (base91 * p1 * p2 * p3 * (p3 + 2) ≥ lim21) := by
    have hle : base91 * p1 * p2 * p3 * (p3 + 2) ≤ base91 * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul_left _ hp34
    dsimp only [lim21]; omega
  simp only [hnot23, hnot_lim3, ↓reduceIte, decide_eq_true_eq] at h3
  omega

private lemma elim_61 {p1 p2 p3 p4 Δ : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (hp3_lo : 229 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA1 p1 = true) (hc2 : isCandA1 p2 = true) (hc3 : isCandA1 p3 = true)
    (hlim : base61 * p1 * p2 * p3 * p4 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (hAb : 2 * (base61 * p1 * p2 * p3 * p4) < sbase61 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1)
    (hDef : sbase61 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (base61 * p1 * p2 * p3))
    (heq : sbase61 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (base61 * p1 * p2 * p3 * p4) + Δ) : False := by
  have _ := hp3_lo
  have hp1_hi : p1 < 418 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base61) (sB := sbase61) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 418) (b2 := 420) (b3 := 422) (b4 := 424) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 594 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base61) (sB := sbase61) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 594) (b3 := 596) (b4 := 598) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 3192 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base61) (sB := sbase61) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 227) (b3 := 3192) (b4 := 3194) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo hp2_lo (by omega) (by omega) (by decide) (by simpa using hAb)
  have hm1 : p1 ∈ pA1_418 := mem_pA1_418 hp1_lo hp1_hi hc1
  have hm2 : p2 ∈ pA1_594 := mem_pA1_594 (by omega) hp2_hi hc2
  have hm3 : p3 ∈ pA1_3192 := mem_pA1_3192 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check61_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hm2_pos : 0 < base61 * p1 * p2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hsm2_pos : 0 < sbase61 * (p1 + 1) * (p2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hgt2 : 2 * (base61 * p1 * p2) * (p2 + 1) * (p2 + 3) < (sbase61 * (p1 + 1) * (p2 + 1)) * (p2 + 2) * (p2 + 4) :=
    two_tail_ab_gt (p2 := p2) (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1) hm2_pos hsm2_pos (by omega) hp23 hp34
      (by simpa [hs1, hs2] using hAb)
  have hnot_ab2 : ¬ (sbase61 * (p1 + 1) * (p2 + 1) * (p2 + 2) * (p2 + 4) ≤ 2 * (base61 * p1 * p2) * (p2 + 1) * (p2 + 3)) := by omega
  simp only [hnot_ab2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  simp only [hnot23, ↓reduceIte] at h3
  have h14 : 14 < sbase61 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    have : 1 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 14 < sbase61 := by decide
      _ = sbase61 * 1 := by ring
      _ ≤ sbase61 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left _ this
      _ = sbase61 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
  exact checkA4_1_contra h3 hp34 hDef h14 hlim hΔ (by simpa [mul_assoc] using heq)

private lemma elim_41_2111 {p1 p2 p3 p4 Δ : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA2 p1 = true) (hc2 : isCandA1 p2 = true) (hc3 : isCandA1 p3 = true)
    (hlim : base41 * p1 ^ 2 * p2 * p3 * p4 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (hAb : 2 * (base41 * p1 ^ 2 * p2 * p3 * p4) < sbase41 * sigmaPE p1 2 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1)
    (hDef : sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (base41 * p1 * p1 * p2 * p3))
    (heq : sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (base41 * p1 * p1 * p2 * p3 * p4) + Δ) : False := by
  have hp1_hi : p1 < 415 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 2) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 415) (b2 := 417) (b3 := 419) (b4 := 421) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 587 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 2) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 587) (b3 := 589) (b4 := 591) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 2920 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 2) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 227) (b3 := 2920) (b4 := 2922) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo hp2_lo (by omega) (by omega) (by decide) (by simpa using hAb)
  have hm1 : p1 ∈ pA2_415 := mem_pA2_415 hp1_lo hp1_hi hc1
  have hm2 : p2 ∈ pA1_594 := mem_pA1_594 (by omega) (by omega) hc2
  have hm3 : p3 ∈ pA1_2920 := mem_pA1_2920 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check41_2111_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hs1 : sigmaPE p1 2 = p1 * p1 + p1 + 1 := by simp [sigmaPE]; ring
  have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hsq1 : p1 ^ 2 = p1 * p1 := by ring
  have hm2_pos : 0 < base41 * p1 * p1 * p2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hsm2_pos : 0 < sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hgt2 : 2 * (base41 * p1 * p1 * p2) * (p2 + 1) * (p2 + 3) <
      (sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1)) * (p2 + 2) * (p2 + 4) :=
    two_tail_ab_gt (p2 := p2) (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1) hm2_pos hsm2_pos (by omega) hp23 hp34
      (by simpa [hs1, hs2, hsq1, mul_assoc] using hAb)
  have hnot_ab2 : ¬ (sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p2 + 2) * (p2 + 4) ≤
      2 * (base41 * p1 * p1 * p2) * (p2 + 1) * (p2 + 3)) := by omega
  simp only [hnot_ab2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  simp only [hnot23, ↓reduceIte] at h3
  have h14 : 14 < sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) := by
    have : 1 ≤ (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 14 < sbase41 := by decide
      _ = sbase41 * 1 := by ring
      _ ≤ sbase41 * ((p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left _ this
      _ = sbase41 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
  exact checkA4_1_contra h3 hp34 hDef h14 (by simpa [hsq1, mul_assoc] using hlim) hΔ (by simpa [mul_assoc] using heq)

private lemma elim_41_1211 {p1 p2 p3 p4 Δ : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA1 p1 = true) (hc2 : isCandA2 p2 = true) (hc3 : isCandA1 p3 = true)
    (hlim : base41 * p1 * p2 ^ 2 * p3 * p4 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (hAb : 2 * (base41 * p1 * p2 ^ 2 * p3 * p4) < sbase41 * sigmaPE p1 1 * sigmaPE p2 2 * sigmaPE p3 1 * sigmaPE p4 1)
    (hDef : sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) < 2 * (base41 * p1 * p2 * p2 * p3))
    (heq : sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (base41 * p1 * p2 * p2 * p3 * p4) + Δ) : False := by
  have hp1_hi : p1 < 415 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 2)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 415) (b2 := 417) (b3 := 419) (b4 := 421) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 587 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 2)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 587) (b3 := 589) (b4 := 591) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 2920 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 2)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 227) (b3 := 2920) (b4 := 2922) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo hp2_lo (by omega) (by omega) (by decide) (by simpa using hAb)
  have hm1 : p1 ∈ pA1_418 := mem_pA1_418 hp1_lo (by omega) hc1
  have hm2 : p2 ∈ pA2_587 := mem_pA2_587 (by omega) hp2_hi hc2
  have hm3 : p3 ∈ pA1_2920 := mem_pA1_2920 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check41_1211_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hs2 : sigmaPE p2 2 = p2 * p2 + p2 + 1 := by simp [sigmaPE]; ring
  have hsq2 : p2 ^ 2 = p2 * p2 := by ring
  have hm2_pos : 0 < base41 * p1 * p2 * p2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hsm2_pos : 0 < sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hgt2 : 2 * (base41 * p1 * p2 * p2) * (p2 + 1) * (p2 + 3) <
      (sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1)) * (p2 + 2) * (p2 + 4) :=
    two_tail_ab_gt (p2 := p2) (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 1) hm2_pos hsm2_pos (by omega) hp23 hp34
      (by simpa [hs1, hs2, hsq2, mul_assoc] using hAb)
  have hnot_ab2 : ¬ (sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p2 + 2) * (p2 + 4) ≤
      2 * (base41 * p1 * p2 * p2) * (p2 + 1) * (p2 + 3)) := by omega
  simp only [hnot_ab2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  simp only [hnot23, ↓reduceIte] at h3
  have h14 : 14 < sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) := by
    have : 1 ≤ (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 14 < sbase41 := by decide
      _ = sbase41 * 1 := by ring
      _ ≤ sbase41 * ((p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left _ this
      _ = sbase41 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) := by ring
  exact checkA4_1_contra h3 hp34 hDef h14 (by simpa [hsq2, mul_assoc] using hlim) hΔ (by simpa [mul_assoc] using heq)

private lemma elim_41_1121 {p1 p2 p3 p4 Δ : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA1 p1 = true) (hc2 : isCandA1 p2 = true) (hc3 : isCandA2 p3 = true)
    (hlim : base41 * p1 * p2 * p3 ^ 2 * p4 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (hAb : 2 * (base41 * p1 * p2 * p3 ^ 2 * p4) < sbase41 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 2 * sigmaPE p4 1)
    (hDef : sbase41 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) < 2 * (base41 * p1 * p2 * p3 * p3))
    (heq : sbase41 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) = 2 * (base41 * p1 * p2 * p3 * p3 * p4) + Δ) : False := by
  have hp1_hi : p1 < 415 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 2) (p4 := p4) (a4 := 1)
      (b1 := 415) (b2 := 417) (b3 := 419) (b4 := 421) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 587 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 2) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 587) (b3 := 589) (b4 := 591) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 2920 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 2) (p4 := p4) (a4 := 1)
      (b1 := 223) (b2 := 227) (b3 := 2920) (b4 := 2922) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo hp2_lo (by omega) (by omega) (by decide) (by simpa using hAb)
  have hm1 : p1 ∈ pA1_418 := mem_pA1_418 hp1_lo (by omega) hc1
  have hm2 : p2 ∈ pA1_594 := mem_pA1_594 (by omega) (by omega) hc2
  have hm3 : p3 ∈ pA2_2920 := mem_pA2_2920 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check41_1121_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hsq3 : p3 ^ 2 = p3 * p3 := by ring
  have hm2_pos : 0 < base41 * p1 * p2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hsm2_pos : 0 < sbase41 * (p1 + 1) * (p2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hgt2 : 2 * (base41 * p1 * p2) * (p2 + 1) * (p2 + 3) <
      (sbase41 * (p1 + 1) * (p2 + 1)) * (p2 + 2) * (p2 + 4) :=
    two_tail_ab_gt (p2 := p2) (p3 := p3) (a3 := 2) (p4 := p4) (a4 := 1) hm2_pos hsm2_pos (by omega) hp23 hp34
      (by simpa [hs1, hs2] using hAb)
  have hnot_ab2 : ¬ (sbase41 * (p1 + 1) * (p2 + 1) * (p2 + 2) * (p2 + 4) ≤
      2 * (base41 * p1 * p2) * (p2 + 1) * (p2 + 3)) := by omega
  simp only [hnot_ab2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  simp only [hnot23, ↓reduceIte] at h3
  have h14 : 14 < sbase41 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) := by
    have : 1 ≤ (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 14 < sbase41 := by decide
      _ = sbase41 * 1 := by ring
      _ ≤ sbase41 * ((p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1)) := Nat.mul_le_mul_left _ this
      _ = sbase41 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) := by ring
  exact checkA4_1_contra h3 hp34 hDef h14 (by simpa [hsq3, mul_assoc] using hlim) hΔ (by simpa [mul_assoc] using heq)

private lemma elim_41_1112 {p1 p2 p3 p4 Δ : ℕ}
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hc1 : isCandA1 p1 = true) (hc2 : isCandA1 p2 = true) (hc3 : isCandA1 p3 = true)
    (hlim : base41 * p1 * p2 * p3 * p4 ^ 2 < 10 ^ 21) (hΔ : Δ = 2 ∨ Δ = 14)
    (hAb : 2 * (base41 * p1 * p2 * p3 * p4 ^ 2) < sbase41 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 2)
    (hDef : sbase41 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (base41 * p1 * p2 * p3))
    (heq : sbase41 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 ^ 2 + p4 + 1) = 2 * (base41 * p1 * p2 * p3) * p4 ^ 2 + Δ) : False := by
  have hp1_hi : p1 < 415 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 2)
      (b1 := 415) (b2 := 417) (b3 := 419) (b4 := 421) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp2_hi : p2 < 587 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 2)
      (b1 := 223) (b2 := 587) (b3 := 589) (b4 := 591) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo (by omega) (by omega) (by omega) (by decide) (by simpa using hAb)
  have hp3_hi : p3 < 2920 := by
    by_contra hge
    exact fixed_base_ab_contra (B := base41) (sB := sbase41) (p1 := p1) (a1 := 1) (p2 := p2) (a2 := 1)
      (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 2)
      (b1 := 223) (b2 := 227) (b3 := 2920) (b4 := 2922) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp1_lo hp2_lo (by omega) (by omega) (by decide) (by simpa using hAb)
  have hm1 : p1 ∈ pA1_418 := mem_pA1_418 hp1_lo (by omega) hc1
  have hm2 : p2 ∈ pA1_594 := mem_pA1_594 (by omega) (by omega) hc2
  have hm3 : p3 ∈ pA1_2920 := mem_pA1_2920 (by omega) hp3_hi hc3
  have h1 := List.all_eq_true.mp check41_1112_ok p1 hm1
  have h2 := List.all_eq_true.mp h1 p2 hm2
  have hnot12 : ¬ (p2 ≤ p1) := by omega
  simp only [hnot12, ↓reduceIte] at h2
  have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
  have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
  have hm2_pos : 0 < base41 * p1 * p2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hsm2_pos : 0 < sbase41 * (p1 + 1) * (p2 + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hgt2 : 2 * (base41 * p1 * p2) * (p2 + 1) * (p2 + 3) <
      (sbase41 * (p1 + 1) * (p2 + 1)) * (p2 + 2) * (p2 + 4) :=
    two_tail_ab_gt (p2 := p2) (p3 := p3) (a3 := 1) (p4 := p4) (a4 := 2) hm2_pos hsm2_pos (by omega) hp23 hp34
      (by simpa [hs1, hs2] using hAb)
  have hnot_ab2 : ¬ (sbase41 * (p1 + 1) * (p2 + 1) * (p2 + 2) * (p2 + 4) ≤
      2 * (base41 * p1 * p2) * (p2 + 1) * (p2 + 3)) := by omega
  simp only [hnot_ab2, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 p3 hm3
  have hnot23 : ¬ (p3 ≤ p2) := by omega
  simp only [hnot23, ↓reduceIte] at h3
  have h14 : 14 < sbase41 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    have : 1 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
    calc 14 < sbase41 := by decide
      _ = sbase41 * 1 := by ring
      _ ≤ sbase41 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) := Nat.mul_le_mul_left _ this
      _ = sbase41 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
  exact checkA4_2_contra h3 hp34 hDef h14 hlim hΔ heq

private lemma extra_pow_ge {p1 a1 p2 a2 p3 a3 p4 a4 E : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (hp3_lo : 229 ≤ p3) (hp4_lo : 233 ≤ p4)
    (hE : E ≤ (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) :
    223 ^ E * 2700984697 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
  have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha2]
  have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha3]
  have h4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha4]
  have hpow : 223 ^ E ≤ p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) := by
    calc 223 ^ E ≤ 223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) := Nat.pow_le_pow_right (by decide) hE
      _ = 223 ^ (a1 - 1) * 223 ^ (a2 - 1) * 223 ^ (a3 - 1) * 223 ^ (a4 - 1) := by rw [pow_add, pow_add, pow_add]
      _ ≤ p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.pow_le_pow_left hp1_lo _) (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
  have hbase4 : 2700984697 ≤ p1 * p2 * p3 * p4 :=
    le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_lo hp2_lo) hp3_lo) hp4_lo)
  rw [h1, h2, h3, h4]
  calc 223 ^ E * 2700984697
      ≤ (p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1)) * (p1 * p2 * p3 * p4) :=
        Nat.mul_le_mul hpow hbase4
    _ = p1 * p1 ^ (a1 - 1) * (p2 * p2 ^ (a2 - 1)) * (p3 * p3 ^ (a3 - 1)) * (p4 * p4 ^ (a4 - 1)) := by ring

private lemma kill_a3_41 {p1 p2 p3 p4 k : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 223 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hk : k = p1 ∨ k = p2 ∨ k = p3 ∨ k = p4) (hk3 : k % 3 = 1) (hk5 : k % 5 = 1)
    (_h13 : p1 % 3 = 1) (_h15 : p1 % 5 ≠ 4) (h23 : p2 % 3 = 1) (h25 : p2 % 5 ≠ 4)
    (h33 : p3 % 3 = 1) (h35 : p3 % 5 ≠ 4) (h43 : p4 % 3 = 1) (h45 : p4 % 5 ≠ 4)
    (hlt : base41 * k ^ 2 * (p1 * p2 * p3 * p4) < 10 ^ 21) : False := by
  have hp2_241 : 241 ≤ p2 := p_ge_241 hp2_p (by omega) h23 h25
  have hp3_271 : 271 ≤ p3 := p_ge_271 hp3_p (by omega) h33 h35
  have hp4_277 : 277 ≤ p4 := p_ge_277 hp4_p (by omega) h43 h45
  have hk_241 : 241 ≤ k := by
    rcases hk with rfl | rfl | rfl | rfl
    · have : k ≠ 223 := by omega
      exact p_ge_241 hp1_p (by omega) hk3 (by omega)
    · exact hp2_241
    · omega
    · omega
  have hge_big : 10 ^ 21 ≤ base41 * k ^ 2 * (p1 * p2 * p3 * p4) := by
    have hk2 : 241 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk_241 2
    have hprod4 : 223 * 241 * 271 * 277 ≤ p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_lo hp2_241) hp3_271) hp4_277
    exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left base41 hk2) hprod4)
  omega

private lemma no_delta_41 {p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (hp3_lo : 229 ≤ p3) (hp4_lo : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (h3_1 : ¬ 3 ∣ sigmaPE p1 a1) (h3_2 : ¬ 3 ∣ sigmaPE p2 a2) (h3_3 : ¬ 3 ∣ sigmaPE p3 a3) (h3_4 : ¬ 3 ∣ sigmaPE p4 a4)
    (h5_1 : ¬ 5 ∣ sigmaPE p1 a1) (h5_2 : ¬ 5 ∣ sigmaPE p2 a2) (h5_3 : ¬ 5 ∣ sigmaPE p3 a3) (h5_4 : ¬ 5 ∣ sigmaPE p4 a4)
    (h37_1 : ¬ 37 ∣ sigmaPE p1 a1) (h37_2 : ¬ 37 ∣ sigmaPE p2 a2) (h37_3 : ¬ 37 ∣ sigmaPE p3 a3) (h37_4 : ¬ 37 ∣ sigmaPE p4 a4)
    (hsig_m3 : (sbase41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) % 3 = 2)
    (hn_lt : base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 10 ^ 21)
    (hAb : 2 * (base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sbase41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hM_def : sbase41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hΔ_eq : sbase41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 14) : False := by
  have hE_le2 : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) ≤ 2 := by
    by_contra hgt
    have h3p := extra_pow_ge ha1 ha2 ha3 ha4 hp1_lo hp2_lo hp3_lo hp4_lo (by omega : 3 ≤ _)
    have hge_n : 10 ^ 21 ≤ base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc 10 ^ 21 ≤ base41 * (223 ^ 3 * 2700984697) := by norm_num
        _ ≤ base41 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ h3p
        _ = base41 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    omega
  have hE_cases := split_exp_le2 ha1 ha2 ha3 ha4 hE_le2
  rcases hE_cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have hc1 := (cand_of_a2 hp1_p hp1_lo h3_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hs1 : sigmaPE p1 2 = p1 * p1 + p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hsq1 : p1 ^ 2 = p1 * p1 := by ring
    exact elim_41_2111 hp1_lo hp2_lo hp12 hp23 hp34 hc1 hc2 hc3
      (by simpa using hn_lt) hΔ (by simpa using hAb)
      (by simpa [hs1, hs2, hs3, hsq1, mul_assoc] using hM_def)
      (by simpa [hs1, hs2, hs3, hs4, hsq1, mul_assoc] using hΔ_eq)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a2 hp2_p (by omega) h3_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 2 = p2 * p2 + p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hsq2 : p2 ^ 2 = p2 * p2 := by ring
    exact elim_41_1211 hp1_lo hp2_lo hp12 hp23 hp34 hc1 hc2 hc3
      (by simpa using hn_lt) hΔ (by simpa using hAb)
      (by simpa [hs1, hs2, hs3, hsq2, mul_assoc] using hM_def)
      (by simpa [hs1, hs2, hs3, hs4, hsq2, mul_assoc] using hΔ_eq)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a2 hp3_p (by omega) h3_3 h37_3).1
    have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 2 = p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have hsq3 : p3 ^ 2 = p3 * p3 := by ring
    exact elim_41_1121 hp1_lo hp2_lo hp12 hp23 hp34 hc1 hc2 hc3
      (by simpa using hn_lt) hΔ (by simpa using hAb)
      (by simpa [hs1, hs2, hs3, hsq3, mul_assoc] using hM_def)
      (by simpa [hs1, hs2, hs3, hs4, hsq3, mul_assoc] using hΔ_eq)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 2 = p4 ^ 2 + p4 + 1 := by simp [sigmaPE]; ring
    exact elim_41_1112 hp1_lo hp2_lo hp12 hp23 hp34 hc1 hc2 hc3
      (by simpa using hn_lt) hΔ (by simpa using hAb)
      (by simpa [hs1, hs2, hs3] using hM_def)
      (by rw [hs1, hs2, hs3, hs4] at hΔ_eq; simpa [mul_assoc] using hΔ_eq)
  · have m1 := (cand_of_a2 hp1_p hp1_lo h3_1 h37_1).2
    have m2 := (cand_of_a2 hp2_p (by omega) h3_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a2 hp1_p hp1_lo h3_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a2 hp3_p (by omega) h3_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a2 hp1_p hp1_lo h3_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a2 hp4_p (by omega) h3_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a2 hp2_p (by omega) h3_2 h37_2).2
    have m3 := (cand_of_a2 hp3_p (by omega) h3_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a2 hp2_p (by omega) h3_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a2 hp4_p (by omega) h3_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a2 hp3_p (by omega) h3_3 h37_3).2
    have m4 := (cand_of_a2 hp4_p (by omega) h3_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · obtain ⟨h13, h15⟩ := mod15_of_a3 hp1_p hp1_lo h3_1 h5_1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hc4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).1
    simp only [isCandA1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc2 hc3 hc4
    exact kill_a3_41 hp1_p hp2_p hp3_p hp4_p hp1_lo hp12 hp23 hp34 (Or.inl rfl) h13 h15 h13 (by omega)
      hc2.1.1.1 hc2.1.1.2 hc3.1.1.1 hc3.1.1.2 hc4.1.1.1 hc4.1.1.2 (by convert hn_lt using 1; ring)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    obtain ⟨h23, h25⟩ := mod15_of_a3 hp2_p (by omega) h3_2 h5_2
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hc4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).1
    simp only [isCandA1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc1 hc3 hc4
    exact kill_a3_41 hp1_p hp2_p hp3_p hp4_p hp1_lo hp12 hp23 hp34 (Or.inr (Or.inl rfl)) h23 h25
      hc1.1.1.1 hc1.1.1.2 h23 (by omega) hc3.1.1.1 hc3.1.1.2 hc4.1.1.1 hc4.1.1.2 (by convert hn_lt using 1; ring)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    obtain ⟨h33, h35⟩ := mod15_of_a3 hp3_p (by omega) h3_3 h5_3
    have hc4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).1
    simp only [isCandA1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc1 hc2 hc4
    exact kill_a3_41 hp1_p hp2_p hp3_p hp4_p hp1_lo hp12 hp23 hp34 (Or.inr (Or.inr (Or.inl rfl))) h33 h35
      hc1.1.1.1 hc1.1.1.2 hc2.1.1.1 hc2.1.1.2 h33 (by omega) hc4.1.1.1 hc4.1.1.2 (by convert hn_lt using 1; ring)
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    obtain ⟨h43, h45⟩ := mod15_of_a3 hp4_p (by omega) h3_4 h5_4
    simp only [isCandA1, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc1 hc2 hc3
    exact kill_a3_41 hp1_p hp2_p hp3_p hp4_p hp1_lo hp12 hp23 hp34 (Or.inr (Or.inr (Or.inr rfl))) h43 h45
      hc1.1.1.1 hc1.1.1.2 hc2.1.1.1 hc2.1.1.2 hc3.1.1.1 hc3.1.1.2 h43 (by omega) (by convert hn_lt using 1; ring)

private lemma no_delta_61 {p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (hp3_lo : 229 ≤ p3) (hp4_lo : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (h3_1 : ¬ 3 ∣ sigmaPE p1 a1) (h3_2 : ¬ 3 ∣ sigmaPE p2 a2) (h3_3 : ¬ 3 ∣ sigmaPE p3 a3) (h3_4 : ¬ 3 ∣ sigmaPE p4 a4)
    (h5_1 : ¬ 5 ∣ sigmaPE p1 a1) (h5_2 : ¬ 5 ∣ sigmaPE p2 a2) (h5_3 : ¬ 5 ∣ sigmaPE p3 a3) (h5_4 : ¬ 5 ∣ sigmaPE p4 a4)
    (h37_1 : ¬ 37 ∣ sigmaPE p1 a1) (h37_2 : ¬ 37 ∣ sigmaPE p2 a2) (h37_3 : ¬ 37 ∣ sigmaPE p3 a3) (h37_4 : ¬ 37 ∣ sigmaPE p4 a4)
    (hsig_m3 : (sbase61 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) % 3 = 2)
    (hn_lt : base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 10 ^ 21)
    (hAb : 2 * (base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sbase61 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hM_def : sbase61 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hΔ_eq : sbase61 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 14) : False := by
  have hE_le1 : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) ≤ 1 := by
    by_contra hgt
    have h2p := extra_pow_ge ha1 ha2 ha3 ha4 hp1_lo hp2_lo hp3_lo hp4_lo (by omega : 2 ≤ _)
    have hge_n : 10 ^ 21 ≤ base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      calc 10 ^ 21 ≤ base61 * (223 ^ 2 * 2700984697) := by norm_num
        _ ≤ base61 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ h2p
        _ = base61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    omega
  have hE_cases := split_exp_le1 ha1 ha2 ha3 ha4 hE_le1
  rcases hE_cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
    have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
    have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
    have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    exact elim_61 hp1_lo hp2_lo hp3_lo hp12 hp23 hp34 hc1 hc2 hc3
      (by simpa using hn_lt) hΔ (by simpa using hAb)
      (by simpa [hs1, hs2, hs3] using hM_def)
      (by simpa [hs1, hs2, hs3, hs4] using hΔ_eq)
  · have m1 := (cand_of_a2 hp1_p hp1_lo h3_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a2 hp2_p (by omega) h3_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a2 hp3_p (by omega) h3_3 h37_3).2
    have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3
  · have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
    have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
    have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
    have m4 := (cand_of_a2 hp4_p (by omega) h3_4 h37_4).2
    rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_m3
    norm_num at hsig_m3

private lemma no_delta_2_or_14 {e7 e37 p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he7 : 2 ≤ e7) (he37 : 1 ≤ e37)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_lo : 223 ≤ p1) (hp2_lo : 227 ≤ p2) (hp3_lo : 229 ≤ p3) (hp4_lo : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hn_eq : n = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hn_lt : n < 10 ^ 21) (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    (hM_def : 124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hΔ_eq : ∑ d ∈ n.divisors, d = 2 * n + Δ) (hΔ : Δ = 2 ∨ Δ = 14) : False := by
  have h3_n : 3 ∣ n := by rw [hn_eq]; exact ⟨25 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have h5_n : 5 ∣ n := by rw [hn_eq]; exact ⟨15 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have h37_n : 37 ∣ n := by
    rcases dvd_pow_self 37 (by omega : e37 ≠ 0) with ⟨c, hc⟩
    rw [hn_eq, hc]; exact ⟨75 * 7 ^ e7 * c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hsig_mod3 : (∑ d ∈ n.divisors, d) % 3 = 2 := by
    rw [mod_of_two_mul_add h3_n hΔ_eq]; rcases hΔ with rfl | rfl <;> decide
  have hndvd3_sig : ¬ 3 ∣ ∑ d ∈ n.divisors, d := fun h => by
    have h0 := Nat.mod_eq_zero_of_dvd h; rw [hsig_mod3] at h0; exact absurd h0 (by decide)
  have hndvd5_sig : ¬ 5 ∣ ∑ d ∈ n.divisors, d := fun h => by
    have h0 := Nat.mod_eq_zero_of_dvd h; rw [mod_of_two_mul_add h5_n hΔ_eq] at h0
    rcases hΔ with rfl | rfl <;> exact absurd h0 (by decide)
  have hndvd37_sig : ¬ 37 ∣ ∑ d ∈ n.divisors, d := fun h => by
    have h0 := Nat.mod_eq_zero_of_dvd h; rw [mod_of_two_mul_add h37_n hΔ_eq] at h0
    rcases hΔ with rfl | rfl <;> exact absurd h0 (by decide)
  have hndvd_fac : ∀ {q : ℕ}, ¬ q ∣ ∑ d ∈ n.divisors, d →
      ¬ q ∣ sigmaPE 7 e7 ∧ ¬ q ∣ sigmaPE 37 e37 ∧
      ¬ q ∣ sigmaPE p1 a1 ∧ ¬ q ∣ sigmaPE p2 a2 ∧ ¬ q ∣ sigmaPE p3 a3 ∧ ¬ q ∣ sigmaPE p4 a4 := by
    intro q hnq; rw [hsig_eq] at hnq
    refine ⟨fun h => hnq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _),
      fun h => hnq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _),
      fun h => hnq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _),
      fun h => hnq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _),
      fun h => hnq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _),
      fun h => hnq (dvd_mul_of_dvd_right h _)⟩
  obtain ⟨h3_7, h3_37, h3_1, h3_2, h3_3, h3_4⟩ := hndvd_fac hndvd3_sig
  obtain ⟨h5_7, h5_37, h5_1, h5_2, h5_3, h5_4⟩ := hndvd_fac hndvd5_sig
  obtain ⟨_, _, h37_1, h37_2, h37_3, h37_4⟩ := hndvd_fac hndvd37_sig
  have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hp2a : 227 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hp3a : 229 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have hp4a : 233 ≤ p4 ^ a4 := le_trans hp4_lo (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4)
  have h37_pow : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37
  have he7_le9 : e7 ≤ 9 := by
    by_contra hgt
    have h7p : 7 ^ 10 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7p) h37_pow) hp1a) hp2a) hp3a) hp4a)
    omega
  have he7_cases : e7 = 4 ∨ e7 = 6 ∨ e7 = 9 := by
    interval_cases e7
    · exact absurd (by decide : 3 ∣ sigmaPE 7 2) h3_7
    · exact absurd (by decide : 5 ∣ sigmaPE 7 3) h5_7
    · left; rfl
    · exact absurd (by decide : 3 ∣ sigmaPE 7 5) h3_7
    · right; left; rfl
    · exact absurd (by decide : 5 ∣ sigmaPE 7 7) h5_7
    · exact absurd (by decide : 3 ∣ sigmaPE 7 8) h3_7
    · right; right; rfl
  have he7_ge4 : 4 ≤ e7 := by rcases he7_cases with rfl | rfl | rfl <;> omega
  have he37_le4 : e37 ≤ 4 := by
    by_contra hgt
    have h7p : 7 ^ 4 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7_ge4
    have h37p : 37 ^ 5 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by decide) (by omega)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7p) h37p) hp1a) hp2a) hp3a) hp4a)
    omega
  have he37_cases : e37 = 1 ∨ e37 = 4 := by
    interval_cases e37
    · left; rfl
    · exact absurd (by decide : 3 ∣ sigmaPE 37 2) h3_37
    · exact absurd (by decide : 5 ∣ sigmaPE 37 3) h5_37
    · right; rfl
  rcases he7_cases with rfl | rfl | rfl
  · rcases he37_cases with rfl | rfl
    · have hbase_eq : 75 * 7 ^ 4 * 37 ^ 1 = base41 := by decide
      have hsbase_eq : 124 * sigmaPE 7 4 * sigmaPE 37 1 = sbase41 := by decide
      rw [hsig_eq, hsbase_eq] at hAb hΔ_eq hsig_mod3
      rw [hn_eq, hbase_eq] at hn_lt hAb hΔ_eq
      rw [hbase_eq, hsbase_eq] at hM_def
      exact no_delta_41 ha1 ha2 ha3 ha4 hp1_p hp2_p hp3_p hp4_p hp1_lo hp2_lo hp3_lo hp4_lo
        hp12 hp23 hp34 h3_1 h3_2 h3_3 h3_4 h5_1 h5_2 h5_3 h5_4 h37_1 h37_2 h37_3 h37_4
        hsig_mod3 hn_lt hAb hM_def hΔ_eq hΔ
    · have hE0 : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) = 0 := by
        by_contra hne
        have h1p := extra_pow_ge ha1 ha2 ha3 ha4 hp1_lo hp2_lo hp3_lo hp4_lo (by omega : 1 ≤ _)
        have hge_n : 10 ^ 21 ≤ n := by
          rw [hn_eq]
          have hb : 75 * 7 ^ 4 * 37 ^ 4 = 337489542075 := by norm_num
          rw [hb]
          calc 10 ^ 21 ≤ 337489542075 * (223 ^ 1 * 2700984697) := by norm_num
            _ ≤ 337489542075 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ h1p
            _ = 337489542075 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        omega
      have ha1_1 : a1 = 1 := by omega
      have ha2_1 : a2 = 1 := by omega
      have ha3_1 : a3 = 1 := by omega
      have ha4_1 : a4 = 1 := by omega
      subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1
      have m1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).2
      have m2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).2
      have m3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).2
      have m4 := (cand_of_a1 hp4_p (by omega) h3_4 h5_4 h37_4).2
      have hsb : 124 * sigmaPE 7 4 * sigmaPE 37 4 = 669022782604 := by decide
      rw [hsig_eq, hsb] at hsig_mod3
      rw [mul_mod3_eq, m1, m2, m3, m4] at hsig_mod3
      norm_num at hsig_mod3
  · rcases he37_cases with rfl | rfl
    · have hbase_eq : 75 * 7 ^ 6 * 37 ^ 1 = base61 := by decide
      have hsbase_eq : 124 * sigmaPE 7 6 * sigmaPE 37 1 = sbase61 := by decide
      rw [hsig_eq, hsbase_eq] at hAb hΔ_eq hsig_mod3
      rw [hn_eq, hbase_eq] at hn_lt hAb hΔ_eq
      rw [hbase_eq, hsbase_eq] at hM_def
      exact no_delta_61 ha1 ha2 ha3 ha4 hp1_p hp2_p hp3_p hp4_p hp1_lo hp2_lo hp3_lo hp4_lo
        hp12 hp23 hp34 h3_1 h3_2 h3_3 h3_4 h5_1 h5_2 h5_3 h5_4 h37_1 h37_2 h37_3 h37_4
        hsig_mod3 hn_lt hAb hM_def hΔ_eq hΔ
    · have hge_n : 10 ^ 21 ≤ n := by
        rw [hn_eq]
        exact le_trans (by norm_num)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (75 * 7 ^ 6 * 37 ^ 4) hp1a) hp2a) hp3a) hp4a)
      omega
  · rcases he37_cases with rfl | rfl
    · have hbase_eq : 75 * 7 ^ 9 * 37 ^ 1 = base91 := by decide
      have hsbase_eq : 124 * sigmaPE 7 9 * sigmaPE 37 1 = sbase91 := by decide
      have hE0 : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) = 0 := by
        by_contra hne
        have h1p := extra_pow_ge ha1 ha2 ha3 ha4 hp1_lo hp2_lo hp3_lo hp4_lo (by omega : 1 ≤ _)
        have hge_n : 10 ^ 21 ≤ n := by
          rw [hn_eq, hbase_eq]
          calc 10 ^ 21 ≤ base91 * (223 ^ 1 * 2700984697) := by norm_num
            _ ≤ base91 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ h1p
            _ = base91 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        omega
      have ha1_1 : a1 = 1 := by omega
      have ha2_1 : a2 = 1 := by omega
      have ha3_1 : a3 = 1 := by omega
      have ha4_1 : a4 = 1 := by omega
      subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1
      have hc1 := (cand_of_a1 hp1_p hp1_lo h3_1 h5_1 h37_1).1
      have hc2 := (cand_of_a1 hp2_p (by omega) h3_2 h5_2 h37_2).1
      have hc3 := (cand_of_a1 hp3_p (by omega) h3_3 h5_3 h37_3).1
      rw [hsig_eq, hsbase_eq] at hAb
      rw [hn_eq, hbase_eq] at hn_lt hAb
      rw [hbase_eq, hsbase_eq] at hM_def
      have hs1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
      have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
      have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
      exact elim_91 hp1_lo hp2_lo hp3_lo hp4_lo hp12 hp23 hp34 hc1 hc2 hc3
        (by simpa using hn_lt) (by simpa using hAb) (by simpa [hs1, hs2, hs3] using hM_def)
    · have hge_n : 10 ^ 21 ≤ n := by
        rw [hn_eq]
        exact le_trans (by norm_num)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (75 * 7 ^ 9 * 37 ^ 4) hp1a) hp2a) hp3a) hp4a)
      omega

/- ### Part 4: Main theorem -/

private lemma prime_ge_223 {p : ℕ} (hp : p.Prime) (h : 213 ≤ p) : 223 ≤ p := by
  by_contra hlt; have : p < 223 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_227 {p : ℕ} (hp : p.Prime) (h : 225 ≤ p) : 227 ≤ p := by
  by_contra hlt; have : p < 227 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_233 {p : ℕ} (hp : p.Prime) (h : 231 ≤ p) : 233 ≤ p := by
  by_contra hlt; have : p < 233 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e7⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e37⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_eq : e5 = 2 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he7_lo : 2 ≤ e7 := hx3.2.2.1
  have hx4_eq : x4 = 37 := hx4.2.1.symm
  have he37_lo : 1 ≤ e37 := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_213, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp1_223 : 223 ≤ p1 := prime_ge_223 hp1_p hp1_213
  have hp2_227 : 227 ≤ p2 := prime_ge_227 hp2_p (by omega)
  have hp3_229 : 229 ≤ p3 := by omega
  have hp4_233 : 233 ≤ p4 := prime_ge_233 hp4_p (by omega)
  have hn_eq : n = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := by decide
    have h5s : sigmaPE 5 2 = 31 := by decide
    rw [h3s, h5s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
    have : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
    have : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
    have : 0 < p4 ^ a4 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  obtain ⟨hp1_hi, hp2_hi, hDel_lt⟩ :=
    tail_bounds_general hp1_223 hp2_227 hp3_229 hp4_233 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  have h7_49 : 49 ≤ 7 ^ e7 := le_trans (by decide : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he7_lo)
  have h37_ge : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo
  have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_223 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2a : 227 ≤ p2 ^ a2 := le_trans hp2_227 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3a : 229 ≤ p3 ^ a3 := le_trans hp3_229 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp3_hi : p3 < 381159 := by
    by_contra hge
    have hp3_ge : 381159 ≤ p3 := Nat.le_of_not_lt hge
    have hp3a' : 381159 ≤ p3 ^ a3 := le_trans hp3_ge (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4a' : 381161 ≤ p4 ^ a4 := le_trans (by omega : 381161 ≤ p4) (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_49) h37_ge) hp1a) hp2a) hp3a') hp4a')
    exact not_lt_of_ge hge_n hn_lt
  have hp4_hi : p4 < 634416881 := by
    by_contra hge
    have hp4_ge : 634416881 ≤ p4 := Nat.le_of_not_lt hge
    have hp4a' : 634416881 ≤ p4 ^ a4 := le_trans hp4_ge (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left 75 h7_49) h37_ge) hp1a) hp2a) hp3a) hp4a')
    exact not_lt_of_ge hge_n hn_lt
  -- Proper divisor M = n / p4^a4 is deficient
  have hM_def : 124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    set LM : List (ℕ × ℕ) := [(3, 1), (5, 2), (7, e7), (37, e37), (p1, a1), (p2, a2), (p3, a3)]
    set M := (LM.map fun (p, e) => p ^ e).prod
    have hM_eq : M = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [M, LM]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hM_pos : 0 < M := by
      rw [hM_eq]; have : 0 < p1 ^ a1 := pow_pos hp1_p.pos _; have : 0 < p2 ^ a2 := pow_pos hp2_p.pos _
      have : 0 < p3 ^ a3 := pow_pos hp3_p.pos _; positivity
    have hp4a_gt1 : 1 < p4 ^ a4 := by
      have : 233 ≤ p4 ^ a4 := le_trans hp4_233 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
      omega
    have hM_mem : M ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4, by rw [hn_eq, hM_eq]⟩, ?_⟩
      rw [hn_eq, ← hM_eq]; nlinarith
    have hM_d := hdef M hM_mem
    have hM_split : ∑ d ∈ M.divisors, d = (∑ d ∈ M.properDivisors, d) + M := by
      rw [← Nat.insert_self_properDivisors hM_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hM_sig : ∑ d ∈ M.divisors, d =
        124 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      have hpwM : LM.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [LM]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl|rfl <;> omega
        · intro x hx; rcases hx with rfl|rfl <;> omega
        · intro x hx; subst hx; omega
        · intro _ hx; exact False.elim hx
      have hprM : ∀ x ∈ LM, x.1.Prime := by
        intro x hx; simp only [LM, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
        · exact hp3_p
      have h := sum_divisors_pair_list LM hpwM hprM
      change ∑ d ∈ M.divisors, d = _ at h
      rw [h]
      dsimp only [LM]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      have h5s : sigmaPE 5 2 = 31 := by decide
      rw [h3s, h5s]; ring
    have hM_lt : ∑ d ∈ M.properDivisors, d < M := hM_d
    rw [← hM_sig, ← hM_eq]; omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨31 * sigmaPE 7 e7 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact ((((((by decide : Odd 75).mul (Odd.pow (by decide : Odd 7))).mul (Odd.pow (by decide : Odd 37))).mul
      (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  have hn_gt_10 : 10 < n := by
    have h1 : 75 ≤ n := by
      rw [hn_eq]
      have : 1 ≤ 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have h7p : 0 < 7 ^ e7 := pow_pos (by decide) _
        have h37p : 0 < 37 ^ e37 := pow_pos (by decide) _
        have h1p : 0 < p1 ^ a1 := pow_pos hp1_p.pos _
        have h2p : 0 < p2 ^ a2 := pow_pos hp2_p.pos _
        have h3p : 0 < p3 ^ a3 := pow_pos hp3_p.pos _
        have h4p : 0 < p4 ^ a4 := pow_pos hp4_p.pos _
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h7p h37p) h1p) h2p) h3p) h4p
      calc 75 = 75 * 1 := by ring
        _ ≤ 75 * (7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left 75 this
        _ = 75 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    omega
  by_cases h18 : 18 ≤ Δ
  · obtain ⟨T, hT, hs⟩ := case_large_delta he7_lo he37_lo ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_p hp2_p hp3_p hp4_p hp1_223 hp1_hi hp2_227 hp2_hi hp3_229 hp3_hi hp4_hi
      hp12 hp23 hp34 hn_eq hDel_lt h18
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  · have hsmall : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 := by omega
    rcases hsmall with h2 | h6 | h10 | h14
    · exact no_delta_2_or_14 he7_lo he37_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_223 hp2_227 hp3_229 hp4_233 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hM_def (by dsimp only [Δ] at h2; omega) (Or.inl h2)
    · have hsub : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
        · exact Nat.mem_properDivisors.mpr
            ⟨⟨15 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hsub (by rw [Finset.sum_pair (by decide)]; omega))
    · have hsub : ({3, 7} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr
            ⟨⟨25 * 7 ^ e7 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
        · rcases dvd_pow_self 7 (by omega : e7 ≠ 0) with ⟨c, hc⟩
          exact Nat.mem_properDivisors.mpr
            ⟨⟨75 * c * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hc]; ring⟩, by omega⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hsub (by rw [Finset.sum_pair (by decide)]; omega))
    · exact no_delta_2_or_14 he7_lo he37_lo ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_p hp2_p hp3_p hp4_p hp1_223 hp2_227 hp3_229 hp4_233 hp12 hp23 hp34
        hn_eq hsig_eq hn_lt hAb_div hM_def (by dsimp only [Δ] at h14; omega) (Or.inr h14)

end Erdos470Box213P37H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  Erdos470Box213P37H2.h2_proof
