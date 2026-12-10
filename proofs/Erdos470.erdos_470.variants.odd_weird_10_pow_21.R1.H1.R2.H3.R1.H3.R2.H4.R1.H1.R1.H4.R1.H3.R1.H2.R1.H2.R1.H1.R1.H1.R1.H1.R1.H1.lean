import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier (blob c8bfccfd9d1e6bacb82810a3b1d49840f8c78357);
-- adapted from our checked cutoff-333 sibling (R1.H1.R1.H1.R1.H2.R1.H1);
-- pure symbolic interval-coverage proof (zero DFS, zero prime-tail enumeration):
-- Δ ≡ 6 (mod 12) with Δ < 936 is closed unconditionally by D315 ∪ {311} alone (zero gaps, zero exceptions),
-- continuous seed [936, 2495] on D315 ∪ {311, p₁, p₂, 3*311, 3*p₁} + 44-divisor chain reaches
-- [936, 100 * 311 * p₁ * p₂], and five lifts (p₂^(a₂-1), 311^(e-1), p₁^(a₁-1), p₃^a₃, p₄^a₄) reach
-- 100 * n / 315 > n / 82 > Δ(n).

/-!
# Box Closure (`3^2, 5^1, 7^1, 311^(≥1)` and Four Primes `≥ 313`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1`:
no odd weird `n < 10^21` with prime-power factorization
`[(3, 2), (5, 1), (7, 1), (311, e), (p₁, a₁), (p₂, a₂), (p₃, a₃), (p₄, a₄)]`
and odd primes `313 ≤ p₁ < p₂ < p₃ < p₄` exists.
-/

namespace Erdos470Box313P311H1

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and abundance inequalities -/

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




private lemma abundance_product_bound {e p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (315 * 310 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 311 * b1 * b2 * b3 * b4) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 311) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (315 * 310 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = (624 * 315) * (((((sigmaPE 311 e * 310) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((311 ^ e * 311) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
    _ = (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 311 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_313 : 313 ≤ p1) (hp2_317 : 317 ≤ p2) (hp3_331 : 331 ≤ p3) (hp4_337 : 337 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 628 ∧ p2 < 952 ∧
    82 * (624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 628) (b2 := 630) (b3 := 632) (b4 := 634) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    have hconst : 624 * 311 * 628 * 630 * 632 * 634 ≤ 2 * (315 * 310 * 627 * 629 * 631 * 633) := by norm_num
    have hlt : sn * (315 * 310 * 627 * 629 * 631 * 633) < (2 * n) * (315 * 310 * 627 * 629 * 631 * 633) := by
      calc sn * (315 * 310 * 627 * 629 * 631 * 633)
          < n * (624 * 311 * 628 * 630 * 632 * 634) := hprod
        _ ≤ n * (2 * (315 * 310 * 627 * 629 * 631 * 633)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 310 * 627 * 629 * 631 * 633) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 313) (b2 := 952) (b3 := 954) (b4 := 956) (by decide) (by decide) (by decide) (by decide)
      hp1_313 (by omega) (by omega) (by omega)
    have hconst : 624 * 311 * 313 * 952 * 954 * 956 ≤ 2 * (315 * 310 * 312 * 951 * 953 * 955) := by norm_num
    have hlt : sn * (315 * 310 * 312 * 951 * 953 * 955) < (2 * n) * (315 * 310 * 312 * 951 * 953 * 955) := by
      calc sn * (315 * 310 * 312 * 951 * 953 * 955)
          < n * (624 * 311 * 313 * 952 * 954 * 956) := hprod
        _ ≤ n * (2 * (315 * 310 * 312 * 951 * 953 * 955)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 310 * 312 * 951 * 953 * 955) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 313) (b2 := 317) (b3 := 331) (b4 := 337) (by decide) (by decide) (by decide) (by decide)
      hp1_313 hp2_317 hp3_331 hp4_337
    have hconst : 82 * (624 * 311 * 313 * 317 * 331 * 337) ≤
        165 * (315 * 310 * 312 * 316 * 330 * 336) := by norm_num
    have hlt : (82 * sn) * (315 * 310 * 312 * 316 * 330 * 336) <
        (165 * n) * (315 * 310 * 312 * 316 * 330 * 336) := by
      calc (82 * sn) * (315 * 310 * 312 * 316 * 330 * 336)
          = 82 * (sn * (315 * 310 * 312 * 316 * 330 * 336)) := by ring
        _ < 82 * (n * (624 * 311 * 313 * 317 * 331 * 337)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (82 * (624 * 311 * 313 * 317 * 331 * 337)) := by ring
        _ ≤ n * (165 * (315 * 310 * 312 * 316 * 330 * 336)) := Nat.mul_le_mul_left n hconst
        _ = (165 * n) * (315 * 310 * 312 * 316 * 330 * 336) := by ring
    have h82 : 82 * sn < 165 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 82 * (sn - 2 * n) + 82 * (2 * n) = 82 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h165 : 165 * n = n + 82 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h165]; exact h82)

private lemma p2_lt_637_of_608 {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 608 ≤ p1) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 637 := by
  by_contra hge
  set n := 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 608) (b2 := 637) (b3 := 639) (b4 := 641) (by decide) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega) (by omega)
  have hconst : 624 * 311 * 608 * 637 * 639 * 641 ≤ 2 * (315 * 310 * 607 * 636 * 638 * 640) := by norm_num
  have hlt : sn * (315 * 310 * 607 * 636 * 638 * 640) < (2 * n) * (315 * 310 * 607 * 636 * 638 * 640) := by
    calc sn * (315 * 310 * 607 * 636 * 638 * 640)
        < n * (624 * 311 * 608 * 637 * 639 * 641) := hprod
      _ ≤ n * (2 * (315 * 310 * 607 * 636 * 638 * 640)) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * (315 * 310 * 607 * 636 * 638 * 640) := by ring
  exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)

private lemma p2_lt_635_of_612 {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 612 ≤ p1) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 635 := by
  by_contra hge
  set n := 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 612) (b2 := 635) (b3 := 637) (b4 := 639) (by decide) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega) (by omega)
  have hconst : 624 * 311 * 612 * 635 * 637 * 639 ≤ 2 * (315 * 310 * 611 * 634 * 636 * 638) := by norm_num
  have hlt : sn * (315 * 310 * 611 * 634 * 636 * 638) < (2 * n) * (315 * 310 * 611 * 634 * 636 * 638) := by
    calc sn * (315 * 310 * 611 * 634 * 636 * 638)
        < n * (624 * 311 * 612 * 635 * 637 * 639) := hprod
      _ ≤ n * (2 * (315 * 310 * 611 * 634 * 636 * 638)) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * (315 * 310 * 611 * 634 * 636 * 638) := by ring
  exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)

/- ### Part 2: Subset-sum interval coverage and multiplicative lifting -/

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

private lemma cover_insert_step {D : Finset ℕ} {x lo hi : ℕ}
    (hx : x ∉ D) (hle : lo + x ≤ hi + 1)
    (hcov : ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∀ t, lo ≤ t → t ≤ hi + x → ∃ T ⊆ insert x D, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle' : t ≤ hi
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle'
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x D), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert (fun hxT => hx (hT hxT)), hs]; omega

private def ChainOk (lo : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | hi, x :: rest => lo + x ≤ hi + 1 ∧ ChainOk lo (hi + x) rest

private lemma cover_extend_list {lo : ℕ} :
    ∀ (L : List ℕ) (D : Finset ℕ) (hi : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ D) → ChainOk lo hi L →
      (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) →
      ∀ t, lo ≤ t → t ≤ hi + L.sum → ∃ T ⊆ D ∪ L.toFinset, ∑ d ∈ T, d = t
  | [], D, hi, _, _, _, hcov, t, ht1, ht2 => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at ht2 ⊢
    exact hcov t ht1 ht2
  | x :: rest, D, hi, hnd, hdisj, hch, hcov, t, ht1, ht2 => by
    rw [List.nodup_cons] at hnd
    have hxD : x ∉ D := hdisj x (List.mem_cons_self ..)
    have hstep := cover_insert_step hxD hch.1 hcov
    have hdisj' : ∀ y ∈ rest, y ∉ insert x D := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyD
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hyD
    have ht2' : t ≤ (hi + x) + rest.sum := by simp only [List.sum_cons] at ht2; omega
    obtain ⟨T, hT, hs⟩ := cover_extend_list rest (insert x D) (hi + x) hnd.2 hdisj' hch.2 hstep t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hz ⊢
    tauto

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




/- ### Part 3: Base `315.divisors`, seed `[936, 2495]`, 44-divisor chain, and `cover_mul_pair_odd_631` -/

private def divList315 : List ℕ :=
  [315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]

private def D315 : Finset ℕ := divList315.toFinset

private lemma divList315_nodup : divList315.Nodup := by decide

private lemma mem_D315_dvd_le {d : ℕ} (hd : d ∈ D315) : d ∣ 315 ∧ d ≤ 315 := by
  have hall : divList315.all (fun x => decide (315 % x == 0) && decide (x ≤ 315)) = true := by decide
  have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma D315_cov_lo : ∀ t, 3 ≤ t → t ≤ 306 → ∃ T ⊆ D315, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList315_nodup (by decide : coversInterval divList315 3 306 = true)

private lemma D315_cov_hi : ∀ t, 318 ≤ t → t ≤ 621 → ∃ T ⊆ D315, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList315_nodup (by decide : coversInterval divList315 318 621 = true)

private lemma not_mem_D315_of_gt105_ne315 {x : ℕ} (h1 : 105 < x) (h2 : x ≠ 315) : x ∉ D315 := by
  intro hx
  have hall : divList315.all (fun y => decide (y ≤ 105) || decide (y == 315)) = true := by decide
  have hmem := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem
  omega

private lemma not_mem_D315_of_gt {x : ℕ} (hx : 315 < x) : x ∉ D315 :=
  not_mem_D315_of_gt105_ne315 (by omega) (by omega)

private lemma not_dvd_315_of_prime_ge_311 {q : ℕ} (hq_p : q.Prime) (hq_ge : 311 ≤ q) : ¬ q ∣ 315 := by
  intro hd
  have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by decide
  rw [h315] at hd
  rcases hq_p.dvd_mul.mp hd with h1 | h7
  · rcases hq_p.dvd_mul.mp h1 with h2 | h5
    · rcases hq_p.dvd_mul.mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by decide) h3; omega
      · have := Nat.le_of_dvd (by decide) h3; omega
    · have := Nat.le_of_dvd (by decide) h5; omega
  · have := Nat.le_of_dvd (by decide) h7; omega

private lemma add1_D315 {S : Finset ℕ} {a t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (ha_nD : a ∉ D315)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - a) (ha_le : a ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => ha_nD (hT h)
  refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
  · exact haS
  · exact hD (hT hzT)

private lemma add2_D315 {S : Finset ℕ} {a b t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (hbS : b ∈ S) (ha_nD : a ∉ D315) (hb_nD : b ∉ D315) (hab : a < b)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - (a + b)) (hab_le : a + b ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => ha_nD (hT h)
  have hb_n : b ∉ insert a T := fun h => by
    rcases Finset.mem_insert.mp h with hEq | hT2
    · omega
    · exact hb_nD (hT hT2)
  refine ⟨insert b (insert a T), ?_, by rw [Finset.sum_insert hb_n, Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact hbS
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact haS
    · exact hD (hT hz2)

private lemma add3_D315 {S : Finset ℕ} {a b c t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (ha_nD : a ∉ D315) (hb_nD : b ∉ D315) (hc_nD : c ∉ D315)
    (hab : a < b) (hbc : b < c)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - (a + b + c)) (habc_le : a + b + c ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => ha_nD (hT h)
  have hb_n : b ∉ insert a T := fun h => by
    rcases Finset.mem_insert.mp h with hEq | hT2
    · omega
    · exact hb_nD (hT hT2)
  have hc_n : c ∉ insert b (insert a T) := fun h => by
    rcases Finset.mem_insert.mp h with hEq | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with hEq2 | hT2
      · omega
      · exact hc_nD (hT hT2)
  refine ⟨insert c (insert b (insert a T)), ?_,
    by rw [Finset.sum_insert hc_n, Finset.sum_insert hb_n, Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact hcS
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact hbS
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact haS
      · exact hD (hT hz3)

private lemma cov_seed_2178_313 :
    ∀ t, 936 ≤ t → t ≤ 2178 →
      ∃ T ⊆ insert (3 * 313) (insert (3 * 311) (insert 313 (insert 311 D315))), ∑ d ∈ T, d = t := by
  have hcov := finset_cover_of_coversInterval
    (L := [3 * 313, 3 * 311, 313, 311] ++ divList315) (lo := 936) (hi := 2178)
    (by decide) (by decide)
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := hcov t ht1 ht2
  refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
  intro z hz
  simp only [List.mem_toFinset, List.cons_append, List.nil_append, List.mem_cons] at hz
  simp only [D315, Finset.mem_insert, List.mem_toFinset]
  exact hz

private lemma cov_seed_2178 {p1 : ℕ} (hp1_split : p1 = 313 ∨ 317 ≤ p1) (hp1_hi : p1 ≤ 611) :
    ∀ t, 936 ≤ t → t ≤ 2178 →
      ∃ T ⊆ insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315))),
        ∑ d ∈ T, d = t := by
  rcases hp1_split with rfl | hp1_317
  · exact cov_seed_2178_313
  · let S : Finset ℕ := insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315)))
    have hD : D315 ⊆ S := by
      intro z hz; simp only [S, Finset.mem_insert]; right; right; right; right; exact hz
    have h311 : 311 ∈ S := by simp [S]
    have hp1S : p1 ∈ S := by simp [S]
    have h3_311 : 3 * 311 ∈ S := by simp [S]
    have h3_p1 : 3 * p1 ∈ S := by simp [S]
    have h311_nD : 311 ∉ D315 := not_mem_D315_of_gt105_ne315 (by decide) (by decide)
    have hp1_nD : p1 ∉ D315 := not_mem_D315_of_gt (by omega)
    have h3_311_nD : 3 * 311 ∉ D315 := not_mem_D315_of_gt (by decide)
    have h3_p1_nD : 3 * p1 ∉ D315 := not_mem_D315_of_gt (by omega)
    intro t ht1 ht2
    by_cases h1 : t ≤ 1239
    · exact add1_D315 hD h3_311 h3_311_nD (D315_cov_lo (t - 3 * 311) (by omega) (by omega)) (by omega)
    · by_cases h2 : t ≤ 1250
      · by_cases hp1_s : p1 ≤ 412
        · exact add1_D315 hD h3_p1 h3_p1_nD (D315_cov_lo (t - 3 * p1) (by omega) (by omega)) (by omega)
        · exact add2_D315 hD h311 hp1S h311_nD hp1_nD (by omega)
            (D315_cov_hi (t - (311 + p1)) (by omega) (by omega)) (by omega)
      · by_cases h3 : t ≤ 1554
        · exact add1_D315 hD h3_311 h3_311_nD (D315_cov_hi (t - 3 * 311) (by omega) (by omega)) (by omega)
        · by_cases h4 : t ≤ 1561
          · by_cases hp1_s : p1 ≤ 412
            · exact add2_D315 hD h311 h3_p1 h311_nD h3_p1_nD (by omega)
                (D315_cov_lo (t - (311 + 3 * p1)) (by omega) (by omega)) (by omega)
            · exact add2_D315 hD hp1S h3_311 hp1_nD h3_311_nD (by omega)
                (D315_cov_lo (t - (p1 + 3 * 311)) (by omega) (by omega)) (by omega)
          · by_cases h5 : t ≤ 1865
            · exact add2_D315 hD h311 h3_311 h311_nD h3_311_nD (by decide)
                (D315_cov_hi (t - (311 + 3 * 311)) (by omega) (by omega)) (by omega)
            · by_cases h6 : t ≤ 4 * 311 + p1 + 306
              · exact add3_D315 hD h311 hp1S h3_311 h311_nD hp1_nD h3_311_nD (by omega) (by omega)
                  (D315_cov_lo (t - (311 + p1 + 3 * 311)) (by omega) (by omega)) (by omega)
              · by_cases h7 : t ≤ 4 * 311 + p1 + 317
                · by_cases hp1_s : p1 ≤ 412
                  · exact add3_D315 hD h311 hp1S h3_p1 h311_nD hp1_nD h3_p1_nD (by omega) (by omega)
                      (D315_cov_lo (t - (311 + p1 + 3 * p1)) (by omega) (by omega)) (by omega)
                  · by_cases hp1_m : p1 ≤ 461
                    · exact add2_D315 hD h311 h3_p1 h311_nD h3_p1_nD (by omega)
                        (D315_cov_hi (t - (311 + 3 * p1)) (by omega) (by omega)) (by omega)
                    · by_cases hp1_m2 : p1 ≤ 516
                      · exact add2_D315 hD hp1S h3_p1 hp1_nD h3_p1_nD (by omega)
                          (D315_cov_lo (t - (p1 + 3 * p1)) (by omega) (by omega)) (by omega)
                      · exact add2_D315 hD h311 h3_p1 h311_nD h3_p1_nD (by omega)
                          (D315_cov_lo (t - (311 + 3 * p1)) (by omega) (by omega)) (by omega)
                · by_cases h8 : t ≤ 4 * 311 + p1 + 621
                  · exact add3_D315 hD h311 hp1S h3_311 h311_nD hp1_nD h3_311_nD (by omega) (by omega)
                      (D315_cov_hi (t - (311 + p1 + 3 * 311)) (by omega) (by omega)) (by omega)
                  · exact add2_D315 hD h3_311 h3_p1 h3_311_nD h3_p1_nD (by omega)
                      (D315_cov_lo (t - (3 * 311 + 3 * p1)) (by omega) (by omega)) (by omega)

private lemma cov_seed_2495_concrete (p1 p2 : ℕ)
    (hnd : ([p2, 3 * p1, 3 * 311, p1, 311] ++ divList315).Nodup)
    (hcov : coversInterval ([p2, 3 * p1, 3 * 311, p1, 311] ++ divList315) 936 2495 = true) :
    ∀ t, 936 ≤ t → t ≤ 2495 →
      ∃ T ⊆ insert p2 (insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315)))),
        ∑ d ∈ T, d = t := by
  have hc := finset_cover_of_coversInterval hnd hcov
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := hc t ht1 ht2
  refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
  intro z hz
  simp only [List.mem_toFinset, List.cons_append, List.nil_append, List.mem_cons] at hz
  simp only [D315, Finset.mem_insert, List.mem_toFinset]
  exact hz

private lemma cov_seed_2495 {p1 p2 : ℕ}
    (hp1_split : p1 = 313 ∨ 317 ≤ p1) (hp1_hi : p1 < 628)
    (hp2_p : p2.Prime) (hp2_lo : 317 ≤ p2) (hp2_hi : p2 < 952) (hp12 : p1 + 2 ≤ p2)
    (hhi_pairs : 612 ≤ p1 →
      (p1 = 613 ∧ p2 = 617) ∨ (p1 = 613 ∧ p2 = 619) ∨ (p1 = 613 ∧ p2 = 631) ∨
      (p1 = 617 ∧ p2 = 619) ∨ (p1 = 617 ∧ p2 = 631) ∨ (p1 = 619 ∧ p2 = 631)) :
    ∀ t, 936 ≤ t → t ≤ 2495 →
      ∃ T ⊆ insert p2 (insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315)))),
        ∑ d ∈ T, d = t := by
  by_cases hp1_le : p1 ≤ 611
  · let Sbase : Finset ℕ := insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315)))
    have hp2_n3 : ¬ 3 ∣ p2 := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp2_p).mp hd; omega
    have hnot : p2 ∉ Sbase := by
      intro h; simp only [Sbase, Finset.mem_insert] at h
      rcases h with h1 | h2 | h3 | h4 | hd
      · exact hp2_n3 ⟨p1, h1⟩
      · exact hp2_n3 ⟨311, h2⟩
      · omega
      · omega
      · exact not_mem_D315_of_gt (by omega) hd
    have hstep := cover_insert_step hnot (by omega) (cov_seed_2178 hp1_split hp1_le)
    exact fun t ht1 ht2 => hstep t ht1 (by omega)
  · rcases hhi_pairs (by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cov_seed_2495_concrete 613 617 (by decide) (by decide)
    · exact cov_seed_2495_concrete 613 619 (by decide) (by decide)
    · exact cov_seed_2495_concrete 613 631 (by decide) (by decide)
    · exact cov_seed_2495_concrete 617 619 (by decide) (by decide)
    · exact cov_seed_2495_concrete 617 631 (by decide) (by decide)
    · exact cov_seed_2495_concrete 619 631 (by decide) (by decide)

private lemma cover_mul_of_xy_631 {m q U x y : ℕ} {B Sx Sy : Finset ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 631)
    (hD_sub : D315 ⊆ B)
    (hB_sub : ∀ z ∈ B, z ∣ m ∧ ¬ q ∣ z)
    (hSx_sub : Sx ⊆ B) (hSx_nD : ∀ z ∈ Sx, z ∉ D315) (hSx_sum : ∑ z ∈ Sx, z = x)
    (hSy_sub : Sy ⊆ B) (hSy_nD : ∀ z ∈ Sy, z ∉ D315) (hSy_sum : ∑ z ∈ Sy, z = y)
    (hgap_lo : x + 12 ≤ y) (hgap_hi : y ≤ x + 303)
    (hU_lo : (x + 3) + q * 936 ≤ U + 1)
    (hcov : ∀ t, 936 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 936 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hB_cov : ∀ r, x + 3 ≤ r → r ≤ x + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
    intro r hr1 hr2
    by_cases h1 : r ≤ x + 306
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - x) (by omega) (by omega)
      have hdisj : Disjoint Sx T := Finset.disjoint_left.mpr fun z hz1 hz2 => hSx_nD z hz1 (hT hz2)
      refine ⟨Sx ∪ T, Finset.union_subset hSx_sub (Finset.Subset.trans hT hD_sub), ?_⟩
      rw [Finset.sum_union hdisj, hSx_sum, hs]; omega
    · by_cases h2 : r ≤ x + 317
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - y) (by omega) (by omega)
        have hdisj : Disjoint Sy T := Finset.disjoint_left.mpr fun z hz1 hz2 => hSy_nD z hz1 (hT hz2)
        refine ⟨Sy ∪ T, Finset.union_subset hSy_sub (Finset.Subset.trans hT hD_sub), ?_⟩
        rw [Finset.sum_union hdisj, hSy_sum, hs]; omega
      · by_cases h3 : r ≤ x + 621
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - x) (by omega) (by omega)
          have hdisj : Disjoint Sx T := Finset.disjoint_left.mpr fun z hz1 hz2 => hSx_nD z hz1 (hT hz2)
          refine ⟨Sx ∪ T, Finset.union_subset hSx_sub (Finset.Subset.trans hT hD_sub), ?_⟩
          rw [Finset.sum_union hdisj, hSx_sum, hs]; omega
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - y) (by omega) (by omega)
          have hdisj : Disjoint Sy T := Finset.disjoint_left.mpr fun z hz1 hz2 => hSy_nD z hz1 (hT hz2)
          refine ⟨Sy ∪ T, Finset.union_subset hSy_sub (Finset.Subset.trans hT hD_sub), ?_⟩
          rw [Finset.sum_union hdisj, hSy_sum, hs]; omega
  exact cover_mul_prime_pow_gen (L0 := x + 3) hm hq_lo hB_sub hB_cov hU_lo hcov

private lemma cover_mul_pair_odd_631 {m a b q U : ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 631)
    (ha_lo : 311 ≤ a) (ha_hi : a ≤ 627) (ha_nD : a ∉ D315)
    (hb_lo : a + 2 ≤ b) (hb_hi : b ≤ 951) (hb_nD : b ∉ D315)
    (hb_odd : Odd b) (hb_n3 : ¬ 3 ∣ b) (hbig : 304 ≤ b - a → a ≤ 607)
    (h315 : 315 * a * b ∣ m)
    (hq_p : q.Prime) (hq_na : ¬ q ∣ a) (hq_nb : ¬ q ∣ b) (hq_ge : 311 ≤ q)
    (hU_lo : 28218 + 631 * 936 ≤ U + 1)
    (hcov : ∀ t, 936 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 936 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n_small : ∀ c : ℕ, 0 < c → c < 311 → ¬ q ∣ c := fun c hc1 hc2 hd => by
    have := Nat.le_of_dvd hc1 hd; omega
  have hq_mul : ∀ {c d : ℕ}, 0 < c → c < 311 → ¬ q ∣ d → ¬ q ∣ c * d := fun hc1 hc2 hnd hd => by
    rcases hq_p.dvd_mul.mp hd with h1 | h2
    · exact hq_n_small _ hc1 hc2 h1
    · exact hnd h2
  have hq_n315 : ¬ q ∣ 315 := not_dvd_315_of_prime_ge_311 hq_p hq_ge
  have hD_dvd_nq : ∀ x ∈ D315, x ∣ m ∧ ¬ q ∣ x := fun x hx => by
    have hdl := mem_D315_dvd_le hx
    exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h315, fun hqd => hq_n315 (dvd_trans hqd hdl.1)⟩
  have hq_936 : q * 936 ≤ 631 * 936 := Nat.mul_le_mul_right 936 hq_hi
  by_cases hba1 : b - a ≤ 43
  · let B : Finset ℕ := insert (7 * b) (insert (7 * a) D315)
    refine cover_mul_of_xy_631 (B := B) (Sx := {7 * a}) (Sy := {7 * b}) (x := 7 * a) (y := 7 * b) hm hq_lo hq_hi
      (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
      (fun x hx => by
        simp only [B, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hd
        · exact ⟨dvd_trans ⟨45 * a, by ring⟩ h315, hq_mul (by decide) (by decide) hq_nb⟩
        · exact ⟨dvd_trans ⟨45 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
        · exact hD_dvd_nq x hd)
      (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
      (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
      (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
      (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
      (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
  · by_cases hba2 : b - a ≤ 303
    · let B : Finset ℕ := insert b (insert a D315)
      refine cover_mul_of_xy_631 (B := B) (Sx := {a}) (Sy := {b}) (x := a) (y := b) hm hq_lo hq_hi
        (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
        (fun x hx => by
          simp only [B, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hd
          · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
          · exact ⟨dvd_trans ⟨315 * b, by ring⟩ h315, hq_na⟩
          · exact hD_dvd_nq x hd)
        (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
        (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact ha_nD) (by simp)
        (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
        (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hb_nD) (by simp)
        (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
    · have ha_le607 : a ≤ 607 := hbig (by omega)
      have hb_ne_2a : b ≠ 2 * a := by rcases hb_odd with ⟨k, hk⟩; omega
      have hb_ne_3a : b ≠ 3 * a := fun heq => hb_n3 ⟨a, heq⟩
      by_cases hlt2a : b < 2 * a
      · by_cases hclose : 2 * a - b ≤ 20
        · let B : Finset ℕ := insert (45 * a) (insert (15 * b) (insert (15 * a) D315))
          have h15ne : 15 * a ≠ 15 * b := by omega
          refine cover_mul_of_xy_631 (B := B) (Sx := {15 * a, 15 * b}) (Sy := {45 * a})
            (x := 15 * a + 15 * b) (y := 45 * a) hm hq_lo hq_hi
            (fun z hz => by simp only [B, Finset.mem_insert]; right; right; right; exact hz)
            (fun x hx => by
              simp only [B, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | hd
              · exact ⟨dvd_trans ⟨7 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
              · exact ⟨dvd_trans ⟨21 * a, by ring⟩ h315, hq_mul (by decide) (by decide) hq_nb⟩
              · exact ⟨dvd_trans ⟨21 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
              · exact hD_dvd_nq x hd)
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [B])
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> exact not_mem_D315_of_gt (by omega))
            (by rw [Finset.sum_pair h15ne])
            (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
            (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
            (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
        · let B : Finset ℕ := insert (3 * a) (insert b (insert a D315))
          have hab_ne : a ≠ b := by omega
          refine cover_mul_of_xy_631 (B := B) (Sx := {a, b}) (Sy := {3 * a}) (x := a + b) (y := 3 * a) hm hq_lo hq_hi
            (fun z hz => by simp only [B, Finset.mem_insert]; right; right; right; exact hz)
            (fun x hx => by
              simp only [B, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | hd
              · exact ⟨dvd_trans ⟨105 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
              · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
              · exact ⟨dvd_trans ⟨315 * b, by ring⟩ h315, hq_na⟩
              · exact hD_dvd_nq x hd)
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [B])
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact ha_nD; exact hb_nD)
            (by rw [Finset.sum_pair hab_ne])
            (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
            (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
            (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
      · by_cases hclose1 : b - 2 * a ≤ 20
        · let B : Finset ℕ := insert (45 * a) (insert (15 * b) (insert (15 * a) D315))
          have h15ne : 15 * a ≠ 15 * b := by omega
          refine cover_mul_of_xy_631 (B := B) (Sx := {45 * a}) (Sy := {15 * a, 15 * b})
            (x := 45 * a) (y := 15 * a + 15 * b) hm hq_lo hq_hi
            (fun z hz => by simp only [B, Finset.mem_insert]; right; right; right; exact hz)
            (fun x hx => by
              simp only [B, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | hd
              · exact ⟨dvd_trans ⟨7 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
              · exact ⟨dvd_trans ⟨21 * a, by ring⟩ h315, hq_mul (by decide) (by decide) hq_nb⟩
              · exact ⟨dvd_trans ⟨21 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
              · exact hD_dvd_nq x hd)
            (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
            (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [B])
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> exact not_mem_D315_of_gt (by omega))
            (by rw [Finset.sum_pair h15ne])
            (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
        · by_cases hmid : b - 2 * a ≤ 303
          · let B : Finset ℕ := insert (3 * a) (insert b (insert a D315))
            have hab_ne : a ≠ b := by omega
            refine cover_mul_of_xy_631 (B := B) (Sx := {3 * a}) (Sy := {a, b}) (x := 3 * a) (y := a + b) hm hq_lo hq_hi
              (fun z hz => by simp only [B, Finset.mem_insert]; right; right; right; exact hz)
              (fun x hx => by
                simp only [B, Finset.mem_insert] at hx
                rcases hx with rfl | rfl | rfl | hd
                · exact ⟨dvd_trans ⟨105 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
                · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
                · exact ⟨dvd_trans ⟨315 * b, by ring⟩ h315, hq_na⟩
                · exact hD_dvd_nq x hd)
              (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
              (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [B])
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact ha_nD; exact hb_nD)
              (by rw [Finset.sum_pair hab_ne])
              (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
          · by_cases hlt3a : b < 3 * a
            · by_cases hc3 : 3 * a - b ≤ 20
              · let B : Finset ℕ := insert (45 * a) (insert (15 * b) D315)
                refine cover_mul_of_xy_631 (B := B) (Sx := {15 * b}) (Sy := {45 * a})
                  (x := 15 * b) (y := 45 * a) hm hq_lo hq_hi
                  (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
                  (fun x hx => by
                    simp only [B, Finset.mem_insert] at hx
                    rcases hx with rfl | rfl | hd
                    · exact ⟨dvd_trans ⟨7 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
                    · exact ⟨dvd_trans ⟨21 * a, by ring⟩ h315, hq_mul (by decide) (by decide) hq_nb⟩
                    · exact hD_dvd_nq x hd)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
              · let B : Finset ℕ := insert (3 * a) (insert b D315)
                refine cover_mul_of_xy_631 (B := B) (Sx := {b}) (Sy := {3 * a}) (x := b) (y := 3 * a) hm hq_lo hq_hi
                  (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
                  (fun x hx => by
                    simp only [B, Finset.mem_insert] at hx
                    rcases hx with rfl | rfl | hd
                    · exact ⟨dvd_trans ⟨105 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
                    · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
                    · exact hD_dvd_nq x hd)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hb_nD) (by simp)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
            · by_cases hc3 : b - 3 * a ≤ 20
              · let B : Finset ℕ := insert (45 * a) (insert (15 * b) D315)
                refine cover_mul_of_xy_631 (B := B) (Sx := {45 * a}) (Sy := {15 * b})
                  (x := 45 * a) (y := 15 * b) hm hq_lo hq_hi
                  (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
                  (fun x hx => by
                    simp only [B, Finset.mem_insert] at hx
                    rcases hx with rfl | rfl | hd
                    · exact ⟨dvd_trans ⟨7 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
                    · exact ⟨dvd_trans ⟨21 * a, by ring⟩ h315, hq_mul (by decide) (by decide) hq_nb⟩
                    · exact hD_dvd_nq x hd)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov
              · let B : Finset ℕ := insert (3 * a) (insert b D315)
                refine cover_mul_of_xy_631 (B := B) (Sx := {3 * a}) (Sy := {b}) (x := 3 * a) (y := b) hm hq_lo hq_hi
                  (fun z hz => by simp only [B, Finset.mem_insert]; right; right; exact hz)
                  (fun x hx => by
                    simp only [B, Finset.mem_insert] at hx
                    rcases hx with rfl | rfl | hd
                    · exact ⟨dvd_trans ⟨105 * b, by ring⟩ h315, hq_mul (by decide) (by decide) hq_na⟩
                    · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
                    · exact hD_dvd_nq x hd)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; exact not_mem_D315_of_gt (by omega)) (by simp)
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; simp [B])
                  (by intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hb_nD) (by simp)
                  (by omega) (by omega) (le_trans (Nat.add_le_add (by omega) hq_936) hU_lo) hcov

private def dRest3 : List ℕ :=
  [7, 9, 15, 21, 35, 45, 63, 105, 315]

private def dProp : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def L1 (p2 : ℕ) : List ℕ :=
  [5 * 311, 3 * p2, 5 * p2] ++ dRest3.flatMap (fun d => [311 * d, p2 * d])

private def L2 (p2 : ℕ) : List ℕ :=
  dProp.map (fun d => 311 * p2 * d)

private lemma L1_sum (p2 : ℕ) : (L1 p2).sum = 620 * 311 + 623 * p2 := by
  simp only [L1, dRest3, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p2 : ℕ) : (L2 p2).sum = 309 * (311 * p2) := by
  simp only [L2, dProp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma L1_nodup {p2 : ℕ} (hp2_p : p2.Prime) (hp2_317 : 317 ≤ p2) : (L1 p2).Nodup := by
  have hdisj_pair : ∀ d1 d2 : ℕ, 0 < d1 → d1 ≤ 315 → 311 * d1 ≠ p2 * d2 := by
    intro d1 d2 hd1_pos hd1_le heq
    have hp2_dvd : p2 ∣ 311 * d1 := ⟨d2, heq⟩
    rcases hp2_p.dvd_mul.mp hp2_dvd with h311 | hd
    · have := Nat.le_of_dvd (by decide) h311; omega
    · have := Nat.le_of_dvd hd1_pos hd; omega
  have hdRest_nd : dRest3.Nodup := by decide
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, 7 ≤ d ∧ d ≤ 315) →
      (L.flatMap (fun d => [311 * d, p2 * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_b := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, 7 ≤ x ∧ x ≤ 315 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj_pair d d (by omega) hd_b.2 heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 311) heq
            subst this; exact hnd.1 hd'
          · exact hdisj_pair d d' (by omega) hd_b.2 heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact hdisj_pair d' d (by have := (hrest_sub d' hd').1; omega) (hrest_sub d' hd').2 heq.symm
        · have : d = d' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) heq
          subst this; exact hnd.1 hd'
  have hdRest_b : ∀ d ∈ dRest3, 7 ≤ d ∧ d ≤ 315 := by
    intro d hd
    have hall : dRest3.all (fun y => decide (7 ≤ y) && decide (y ≤ 315)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have htail_nd := haux dRest3 hdRest_nd hdRest_b
  simp only [L1, List.cons_append, List.nil_append, List.nodup_cons]
  refine ⟨?_, ?_, ?_, htail_nd⟩
  · intro h
    simp only [List.mem_cons] at h
    rcases h with heq | heq | hm
    · exact hdisj_pair 5 3 (by decide) (by decide) (by omega)
    · exact hdisj_pair 5 5 (by decide) (by decide) (by omega)
    · rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
      have hdb := hdRest_b d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with heq | heq
      · omega
      · exact hdisj_pair 5 d (by decide) (by decide) (by omega)
  · intro h
    simp only [List.mem_cons] at h
    rcases h with heq | hm
    · omega
    · rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
      have hdb := hdRest_b d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with heq | heq
      · exact hdisj_pair d 3 (by omega) hdb.2 (by omega)
      · have : 3 = d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) (by linarith); omega
  · intro hm
    rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
    have hdb := hdRest_b d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with heq | heq
    · exact hdisj_pair d 5 (by omega) hdb.2 (by omega)
    · have : 5 = d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) (by linarith); omega

private lemma L2_nodup {p2 : ℕ} (hp2_pos : 0 < p2) : (L2 p2).Nodup := by
  have hnd : dProp.Nodup := by decide
  exact hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp2_pos) h)

private lemma L1_not_dvd_311_p2 {p2 : ℕ} (hp2_lo : 317 ≤ p2) :
    ∀ x ∈ L1 p2, ¬ (311 * p2) ∣ x := by
  intro x hx hdvd
  simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hm
  · have := Nat.le_of_dvd (by decide) hdvd; omega
  · have h1 : 311 ∣ 3 := (mul_dvd_mul_iff_right (by omega : p2 ≠ 0)).mp hdvd
    have := Nat.le_of_dvd (by decide) h1; omega
  · have h1 : 311 ∣ 5 := (mul_dvd_mul_iff_right (by omega : p2 ≠ 0)).mp hdvd
    have := Nat.le_of_dvd (by decide) h1; omega
  · rcases List.mem_flatMap.mp hm with ⟨d, hd, hmem⟩
    have hdb : 1 ≤ d ∧ d ≤ 315 := by
      have hall : dRest3.all (fun y => decide (1 ≤ y) && decide (y ≤ 315)) = true := by decide
      have h1 := List.all_eq_true.mp hall d hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
    have hd_dvd : d ∣ 315 := by
      have hall : dRest3.all (fun y => decide (315 % y == 0)) = true := by decide
      have h1 := List.all_eq_true.mp hall d hd
      simp only [decide_eq_true_eq, beq_iff_eq] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have := Nat.le_of_dvd (by nlinarith) hdvd; nlinarith
    · rw [mul_comm 311 p2] at hdvd
      have h1 : 311 ∣ d := (mul_dvd_mul_iff_left (by omega : p2 ≠ 0)).mp hdvd
      exact absurd (dvd_trans h1 hd_dvd) (by decide)

private lemma L1_dvd {p2 : ℕ} : ∀ x ∈ L1 p2, x ∣ 315 * 311 * p2 := by
  intro x hx
  simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hm
  · exact ⟨63 * p2, by ring⟩
  · exact ⟨105 * 311, by ring⟩
  · exact ⟨63 * 311, by ring⟩
  · rcases List.mem_flatMap.mp hm with ⟨d, hd, hmem⟩
    have hd_dvd : d ∣ 315 := by
      have hall : dRest3.all (fun y => decide (315 % y == 0)) = true := by decide
      have h1 := List.all_eq_true.mp hall d hd
      simp only [decide_eq_true_eq, beq_iff_eq] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact dvd_trans (mul_dvd_mul_left 311 hd_dvd) ⟨p2, by ring⟩
    · exact dvd_trans (mul_dvd_mul_left p2 hd_dvd) ⟨311, by ring⟩

private lemma L2_bounds {p2 : ℕ} : ∀ x ∈ L2 p2, 311 * p2 ≤ x ∧ x ≤ 105 * (311 * p2) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdb : 1 ≤ d ∧ d ≤ 105 := by
    have hall : dProp.all (fun y => decide (1 ≤ y) && decide (y ≤ 105)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  constructor <;> nlinarith

private lemma L1_chain {p2 : ℕ} (hp2_lo : 317 ≤ p2) (hp2_hi : p2 < 952) :
    ChainOk 936 2495 (L1 p2) := by
  simp only [L1, dRest3, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma L2_chain {p2 : ℕ} (hp2_lo : 317 ≤ p2) (hp2_hi : p2 < 952) :
    ChainOk 936 (2495 + (L1 p2).sum) (L2 p2) := by
  rw [L1_sum]
  set P := 311 * p2
  have hP_bd : 2 * P + 936 ≤ 2495 + 620 * 311 + 623 * p2 := by dsimp only [P]; nlinarith
  simp only [L2, dProp, List.map_cons, List.map_nil, ChainOk]
  change 936 + P * 1 ≤ _ ∧ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, trivial⟩

private lemma L3_chain {p1 p2 : ℕ} (hp1_lo : 313 ≤ p1) (hp1_hi : p1 < 628)
    (hp2_lo : 317 ≤ p2) (hp2_hi : p2 < 952) :
    ChainOk 936 (2495 + (L1 p2).sum + (L2 p2).sum)
      [105 * 311 * p1, 315 * 311 * p2, 105 * p1 * p2, 311 * p1 * p2, 315 * p1 * p2,
       3 * 311 * p1 * p2, 5 * 311 * p1 * p2, 7 * 311 * p1 * p2, 9 * 311 * p1 * p2,
       15 * 311 * p1 * p2, 21 * 311 * p1 * p2, 45 * 311 * p1 * p2] := by
  rw [L1_sum, L2_sum]
  simp only [ChainOk]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, trivial⟩

private lemma m0_cover {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_split : p1 = 313 ∨ 317 ≤ p1) (hp1_lo : 313 ≤ p1) (hp1_hi : p1 < 628)
    (hp2_lo : 317 ≤ p2) (hp2_hi : p2 < 952) (hp12 : p1 + 2 ≤ p2)
    (hhi_pairs : 612 ≤ p1 →
      (p1 = 613 ∧ p2 = 617) ∨ (p1 = 613 ∧ p2 = 619) ∨ (p1 = 613 ∧ p2 = 631) ∨
      (p1 = 617 ∧ p2 = 619) ∨ (p1 = 617 ∧ p2 = 631) ∨ (p1 = 619 ∧ p2 = 631)) :
    ∀ t, 936 ≤ t → t ≤ 100 * 311 * p1 * p2 →
      ∃ T ⊆ (315 * 311 * p1 * p2).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert p2 (insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315))))
  set L3tail : List ℕ := [105 * p1 * p2, 311 * p1 * p2, 315 * p1 * p2,
    3 * 311 * p1 * p2, 5 * 311 * p1 * p2, 7 * 311 * p1 * p2, 9 * 311 * p1 * p2,
    15 * 311 * p1 * p2, 21 * 311 * p1 * p2, 45 * 311 * p1 * p2]
  set L3 : List ℕ := 105 * 311 * p1 :: 315 * 311 * p2 :: L3tail
  set m0 := 315 * 311 * p1 * p2
  have hp1_ndvd_base : ¬ p1 ∣ 315 * 311 * p2 := by
    intro h
    rcases hp1_p.dvd_mul.mp h with h1 | hp2d
    · rcases hp1_p.dvd_mul.mp h1 with h315 | h311
      · exact not_dvd_315_of_prime_ge_311 hp1_p (by omega) h315
      · have := Nat.le_of_dvd (by decide) h311; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp1_p hp2_p).mp hp2d; omega
  have hp2_ndvd_105 : ¬ p2 ∣ 105 * 311 * p1 := by
    intro h
    rcases hp2_p.dvd_mul.mp h with h1 | hp1d
    · rcases hp2_p.dvd_mul.mp h1 with h105 | h311
      · have := Nat.le_of_dvd (by decide) h105; omega
      · have := Nat.le_of_dvd (by decide) h311; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hp1d; omega
  have hS0_cov := cov_seed_2495 hp1_split hp1_hi hp2_p hp2_lo hp2_hi hp12 hhi_pairs
  have hL1_disj : ∀ x ∈ L1 p2, x ∉ S0 := by
    intro x hx hxS
    have hxdvd := L1_dvd x hx
    simp only [S0, Finset.mem_insert] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl | hd
    · simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with h1 | h2 | h3 | hm
      · omega
      · omega
      · omega
      · rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
        have hdb : 7 ≤ d := by
          have hall : dRest3.all (fun y => decide (7 ≤ y)) = true := by decide
          simpa using List.all_eq_true.mp hall d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with heq | heq <;> nlinarith
    · exact hp1_ndvd_base (dvd_trans ⟨3, by ring⟩ hxdvd)
    · simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with h1 | h2 | h3 | hm
      · omega
      · omega
      · omega
      · rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
        have hdb : 7 ≤ d := by
          have hall : dRest3.all (fun y => decide (7 ≤ y)) = true := by decide
          simpa using List.all_eq_true.mp hall d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with heq | heq <;> nlinarith
    · exact hp1_ndvd_base hxdvd
    · simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with h1 | h2 | h3 | hm
      · omega
      · omega
      · omega
      · rcases List.mem_flatMap.mp hm with ⟨d, hd, hm2⟩
        have hdb : 7 ≤ d := by
          have hall : dRest3.all (fun y => decide (7 ≤ y)) = true := by decide
          simpa using List.all_eq_true.mp hall d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with heq | heq <;> nlinarith
    · have hle := (mem_D315_dvd_le hd).2
      simp only [L1, List.cons_append, List.nil_append, List.mem_cons] at hx
      rcases hx with h1 | h2 | h3 | hm
      · omega
      · omega
      · omega
      · rcases List.mem_flatMap.mp hm with ⟨d, hd', hm2⟩
        have hdb : 7 ≤ d := by
          have hall : dRest3.all (fun y => decide (7 ≤ y)) = true := by decide
          simpa using List.all_eq_true.mp hall d hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with heq | heq <;> nlinarith
  have hcov1 := cover_extend_list (L1 p2) S0 2495 (L1_nodup hp2_p hp2_lo) hL1_disj (L1_chain hp2_lo hp2_hi) hS0_cov
  have hL2_disj : ∀ x ∈ L2 p2, x ∉ S0 ∪ (L1 p2).toFinset := by
    intro x hx hxU
    have hlo := (L2_bounds x hx).1
    rcases Finset.mem_union.mp hxU with hxS | hxL1
    · simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with h1 | h2 | h3 | h4 | h5 | hd
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := (mem_D315_dvd_le hd).2; omega
    · rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
      exact L1_not_dvd_311_p2 hp2_lo _ (List.mem_toFinset.mp hxL1) ⟨d, rfl⟩
  have hcov2 := cover_extend_list (L2 p2) (S0 ∪ (L1 p2).toFinset) (2495 + (L1 p2).sum)
    (L2_nodup (by omega)) hL2_disj (L2_chain hp2_lo hp2_hi) hcov1
  have hL3_nd : L3.Nodup := by
    have htail_eq : L3tail = [105, 311, 315, 3 * 311, 5 * 311, 7 * 311, 9 * 311, 15 * 311, 21 * 311, 45 * 311].map
        (fun c => c * (p1 * p2)) := by
      dsimp only [L3tail]; simp only [List.map_cons, List.map_nil]; repeat (congr 1; try ring)
    have htail_nd : L3tail.Nodup := by
      rw [htail_eq]
      have hnd : ([105, 311, 315, 3 * 311, 5 * 311, 7 * 311, 9 * 311, 15 * 311, 21 * 311, 45 * 311] : List ℕ).Nodup := by decide
      exact hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) h)
    have htail_dvd_p1 : ∀ x ∈ L3tail, p1 ∣ x := by
      intro x hx; rw [htail_eq] at hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      exact ⟨c * p2, by ring⟩
    have htail_dvd_p2 : ∀ x ∈ L3tail, p2 ∣ x := by
      intro x hx; rw [htail_eq] at hx
      rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
      exact ⟨c * p1, by ring⟩
    dsimp only [L3]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, htail_nd⟩⟩
    · intro hm
      rcases List.mem_cons.mp hm with heq | hm2
      · exact hp2_ndvd_105 ⟨315 * 311, by rw [heq]; ring⟩
      · exact hp2_ndvd_105 (htail_dvd_p2 _ hm2)
    · intro hm
      exact hp1_ndvd_base (htail_dvd_p1 _ hm)
  have hd_dvd_base : ∀ z ∈ (S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset,
      z ∣ 315 * 311 * p2 ∨ z = p1 ∨ z = 3 * p1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzL2
    · rcases Finset.mem_union.mp hz1 with hzS | hzL1
      · simp only [S0, Finset.mem_insert] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | hd
        · exact Or.inl ⟨315 * 311, by ring⟩
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨105 * p2, by ring⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨315 * p2, by ring⟩
        · exact Or.inl (dvd_trans (mem_D315_dvd_le hd).1 ⟨311 * p2, by ring⟩)
      · exact Or.inl (L1_dvd z (List.mem_toFinset.mp hzL1))
    · rcases List.mem_map.mp (List.mem_toFinset.mp hzL2) with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ 315 := by
        have hall : dProp.all (fun y => decide (315 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hd_dvd with ⟨k, hk⟩
      exact Or.inl ⟨k, by rw [hk]; ring⟩
  have hp1_not_base : ∀ x : ℕ, p1 ∣ x → 3 * p1 < x → x ∉ (S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset := by
    intro x hxp hxgt hxU
    rcases hd_dvd_base x hxU with hdvd | rfl | rfl
    · exact hp1_ndvd_base (dvd_trans hxp hdvd)
    · omega
    · omega
  have hL3_disj : ∀ x ∈ L3, x ∉ (S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset := by
    intro x hx hxU
    simp only [L3, L3tail, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hp1_not_base _ ⟨105 * 311, by ring⟩ (by nlinarith) hxU
    · rcases Finset.mem_union.mp hxU with hx1 | hxL2
      · rcases Finset.mem_union.mp hx1 with hxS | hxL1
        · simp only [S0, Finset.mem_insert] at hxS
          rcases hxS with h1 | h2 | h3 | h4 | h5 | hd
          · omega
          · omega
          · omega
          · omega
          · omega
          · have := (mem_D315_dvd_le hd).2; omega
        · exact L1_not_dvd_311_p2 hp2_lo _ (List.mem_toFinset.mp hxL1) ⟨315, by ring⟩
      · have hhi := (L2_bounds _ (List.mem_toFinset.mp hxL2)).2; omega
    · exact hp1_not_base _ ⟨105 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨315 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨3 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨5 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨7 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨9 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨15 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨21 * 311 * p2, by ring⟩ (by nlinarith) hxU
    · exact hp1_not_base _ ⟨45 * 311 * p2, by ring⟩ (by nlinarith) hxU
  have hcov3 := cover_extend_list L3 ((S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset)
    (2495 + (L1 p2).sum + (L2 p2).sum)
    hL3_nd hL3_disj (L3_chain hp1_lo hp1_hi hp2_lo hp2_hi) hcov2
  have hsub_m0 : (((S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset) ∪ L3.toFinset) ⊆ m0.properDivisors := by
    have hm0_gt : ∀ z : ℕ, z ∣ 315 * 311 * p2 → z ∈ m0.properDivisors := fun z hz => by
      have hz_le : z ≤ 315 * 311 * p2 := Nat.le_of_dvd (by positivity) hz
      have hz_lt : z < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hz ⟨p1, by dsimp only [m0]; ring⟩, hz_lt⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzBase | hzL3
    · rcases hd_dvd_base z hzBase with hdvd | rfl | rfl
      · exact hm0_gt z hdvd
      · exact Nat.mem_properDivisors.mpr ⟨⟨315 * 311 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨105 * 311 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
    · simp only [L3, L3tail, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzL3
      rcases hzL3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨3 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact hm0_gt (315 * 311 * p2) dvd_rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨3 * 311, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨315, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨311, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨105, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨63, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨45, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨35, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨21, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨15, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨7, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
  intro t ht1 ht2
  have htop : 100 * 311 * p1 * p2 ≤ 2495 + (L1 p2).sum + (L2 p2).sum + L3.sum := by
    simp only [L3, L3tail, List.sum_cons, List.sum_nil, add_zero]
    have h106 : 100 * 311 * p1 * p2 ≤ 311 * p1 * p2 + 3 * 311 * p1 * p2 + 5 * 311 * p1 * p2 +
        7 * 311 * p1 * p2 + 9 * 311 * p1 * p2 + 15 * 311 * p1 * p2 + 21 * 311 * p1 * p2 + 45 * 311 * p1 * p2 := by
      have : 311 * p1 * p2 + 3 * 311 * p1 * p2 + 5 * 311 * p1 * p2 +
          7 * 311 * p1 * p2 + 9 * 311 * p1 * p2 + 15 * 311 * p1 * p2 + 21 * 311 * p1 * p2 + 45 * 311 * p1 * p2 =
          106 * (311 * p1 * p2) := by ring
      rw [this]
      calc 100 * 311 * p1 * p2 = 100 * (311 * p1 * p2) := by ring
        _ ≤ 106 * (311 * p1 * p2) := Nat.mul_le_mul_right _ (by decide)
    omega
  obtain ⟨T, hT, hs⟩ := hcov3 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Main theorem -/

private lemma prime_313_or_ge_317 {p : ℕ} (hp : p.Prime) (h : 313 ≤ p) : p = 313 ∨ 317 ≤ p := by
  by_cases hlt : p < 317
  · left; interval_cases p <;> first | rfl | (norm_num at hp)
  · right; omega

private lemma prime_ge_317 {p : ℕ} (hp : p.Prime) (h : 315 ≤ p) : 317 ≤ p := by
  by_contra hlt; have : p < 317 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_331 {p : ℕ} (hp : p.Prime) (h : 319 ≤ p) : 331 ≤ p := by
  by_contra hlt; have : p < 331 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_337 {p : ℕ} (hp : p.Prime) (h : 333 ≤ p) : 337 ≤ p := by
  by_contra hlt; have : p < 337 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_in_612_627 {p : ℕ} (hp : p.Prime) (h1 : 612 ≤ p) (h2 : p ≤ 627) :
    p = 613 ∨ p = 617 ∨ p = 619 := by
  interval_cases p <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (norm_num at hp)

private lemma prime_in_614_634 {p : ℕ} (hp : p.Prime) (h1 : 614 ≤ p) (h2 : p ≤ 634) :
    p = 617 ∨ p = 619 ∨ p = 631 := by
  interval_cases p <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (norm_num at hp)

private lemma mk_hi_pairs {p1 p2 : ℕ}
    (h1 : p1 = 613 ∨ p1 = 617 ∨ p1 = 619) (h2 : p2 = 617 ∨ p2 = 619 ∨ p2 = 631) (h12 : p1 + 2 ≤ p2) :
    (p1 = 613 ∧ p2 = 617) ∨ (p1 = 613 ∧ p2 = 619) ∨ (p1 = 613 ∧ p2 = 631) ∨
    (p1 = 617 ∧ p2 = 619) ∨ (p1 = 617 ∧ p2 = 631) ∨ (p1 = 619 ∧ p2 = 631) := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega

private lemma case_large_delta {e p1 a1 p2 a2 p3 a3 p4 a4 n Δ : ℕ}
    (he_lo : 1 ≤ e) (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2)
    (hp1_split : p1 = 313 ∨ 317 ≤ p1) (hp1_313 : 313 ≤ p1) (hp1_hi : p1 < 628)
    (hp2_317 : 317 ≤ p2) (hp2_hi : p2 < 952)
    (hp3_331 : 331 ≤ p3) (hp3_hi : p3 < 320748)
    (hp4_337 : 337 ≤ p4) (hp4_hi : p4 < 310811776)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (h608 : 608 ≤ p1 → p2 < 637)
    (hhi_pairs : 612 ≤ p1 →
      (p1 = 613 ∧ p2 = 617) ∨ (p1 = 613 ∧ p2 = 619) ∨ (p1 = 613 ∧ p2 = 631) ∨
      (p1 = 617 ∧ p2 = 619) ∨ (p1 = 617 ∧ p2 = 631) ∨ (p1 = 619 ∧ p2 = 631))
    (hn_eq : n = 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hDel_lt : 82 * Δ < n) (h936 : 936 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  set m0 := 315 * 311 * p1 * p2
  set U0 := 100 * 311 * p1 * p2
  set k0 := e - 1
  set k1 := a1 - 1
  set k2 := a2 - 1
  set m1 := m0 * p2 ^ k2
  set m2 := m1 * 311 ^ k0
  set m3 := m2 * p1 ^ k1
  set m4 := m3 * p3 ^ a3
  have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos hp2_p.pos _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp1_p.pos _)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hp3_p.pos _)
  have hU0_ge : 3085773100 ≤ U0 := by
    dsimp only [U0]
    exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left (100 * 311) hp1_313) hp2_317)
  have hp311_p : Nat.Prime 311 := by norm_num
  have hndvd_pr : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := fun hp hq hne hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  have hcov0 := m0_cover hp1_p hp2_p hp1_split hp1_313 hp1_hi hp2_317 hp2_hi hp12 hhi_pairs
  have h311_nD : 311 ∉ D315 := not_mem_D315_of_gt105_ne315 (by decide) (by decide)
  have hp1_nD : p1 ∉ D315 := not_mem_D315_of_gt105_ne315 (by omega) (fun h => by rw [h] at hp1_p; norm_num at hp1_p)
  have hp2_nD : p2 ∉ D315 := not_mem_D315_of_gt (by omega)
  have hp1_n3 : ¬ 3 ∣ p1 := hndvd_pr (by decide) hp1_p (by omega)
  have hp2_n3 : ¬ 3 ∣ p2 := hndvd_pr (by decide) hp2_p (by omega)
  have hp1_lo2 : 2 ≤ p1 := by omega
  have hp1_le631 : p1 ≤ 631 := by omega
  have hp1_le627 : p1 ≤ 627 := by omega
  have hp1_ge311 : 311 ≤ p1 := by omega
  have hp2_lo2 : 2 ≤ p2 := by omega
  have hp2_le951 : p2 ≤ 951 := by omega
  have hp2_ge311 : 311 ≤ p2 := by omega
  have h311_p1_gap : 311 + 2 ≤ p1 := by omega
  have h311_p2_gap : 311 + 2 ≤ p2 := by omega
  have hp3_lo2 : 2 ≤ p3 := by omega
  have hp4_lo2 : 2 ≤ p4 := by omega
  have hp3_hi_le : 936 + p3 - 1 ≤ 321700 := by omega
  have hp4_hi_le : 936 + p4 - 1 ≤ 310812711 := by omega
  have hp3_mul_le : 936 + p3 * 936 ≤ 300220128 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 936 (Nat.le_of_lt_succ hp3_hi)) 936) (by norm_num)
  have hp4_mul_le : 936 + p4 * 936 ≤ 290919822336 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 936 (Nat.le_of_lt_succ hp4_hi)) 936) (by norm_num)
  have h311_np1 : ¬ 311 ∣ p1 := hndvd_pr hp311_p hp1_p (by omega)
  have h311_np2 : ¬ 311 ∣ p2 := hndvd_pr hp311_p hp2_p (by omega)
  have hp1_n311 : ¬ p1 ∣ 311 := hndvd_pr hp1_p hp311_p (by omega)
  have hp1_np2 : ¬ p1 ∣ p2 := hndvd_pr hp1_p hp2_p (by omega)
  have hp2_n311 : ¬ p2 ∣ 311 := hndvd_pr hp2_p hp311_p (by omega)
  have hp2_np1 : ¬ p2 ∣ p1 := hndvd_pr hp2_p hp1_p (by omega)
  have hp2_n315 : ¬ p2 ∣ 315 := not_dvd_315_of_prime_ge_311 hp2_p (by omega)
  have hp2_n3_r : ¬ p2 ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hp3_n315 : ¬ p3 ∣ 315 := not_dvd_315_of_prime_ge_311 hp3_p (by omega)
  have hp3_n311 : ¬ p3 ∣ 311 := hndvd_pr hp3_p hp311_p (by omega)
  have hp3_np1 : ¬ p3 ∣ p1 := hndvd_pr hp3_p hp1_p (by omega)
  have hp3_np2 : ¬ p3 ∣ p2 := hndvd_pr hp3_p hp2_p (by omega)
  have hp4_n315 : ¬ p4 ∣ 315 := not_dvd_315_of_prime_ge_311 hp4_p (by omega)
  have hp4_n311 : ¬ p4 ∣ 311 := hndvd_pr hp4_p hp311_p (by omega)
  have hp4_np1 : ¬ p4 ∣ p1 := hndvd_pr hp4_p hp1_p (by omega)
  have hp4_np2 : ¬ p4 ∣ p2 := hndvd_pr hp4_p hp2_p (by omega)
  have hp4_np3 : ¬ p4 ∣ p3 := hndvd_pr hp4_p hp3_p (by omega)
  have hU0_ok_pair : 28218 + 631 * 936 ≤ U0 + 1 := le_trans (by norm_num) (Nat.add_le_add_right hU0_ge 1)
  -- Lift 1: p2^k2
  have hcov1 : ∀ t, 936 ≤ t → t ≤ U0 * p2 ^ k2 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hp1_le : p1 ≤ 611
    · let B : Finset ℕ := insert (3 * p1) (insert (3 * 311) (insert p1 (insert 311 D315)))
      have hB_sub : ∀ b ∈ B, b ∣ m0 ∧ ¬ p2 ∣ b := by
        intro b hb; simp only [B, Finset.mem_insert] at hb
        rcases hb with rfl | rfl | rfl | rfl | hd
        · exact ⟨⟨105 * 311 * p2, by dsimp only [m0]; ring⟩, fun hd =>
            (hp2_p.dvd_mul.mp hd).elim hp2_n3_r hp2_np1⟩
        · exact ⟨⟨105 * p1 * p2, by dsimp only [m0]; ring⟩, fun hd =>
            (hp2_p.dvd_mul.mp hd).elim hp2_n3_r hp2_n311⟩
        · exact ⟨⟨315 * 311 * p2, by dsimp only [m0]; ring⟩, hp2_np1⟩
        · exact ⟨⟨315 * p1 * p2, by dsimp only [m0]; ring⟩, hp2_n311⟩
        · have hdl := mem_D315_dvd_le hd
          exact ⟨dvd_trans hdl.1 ⟨311 * p1 * p2, by dsimp only [m0]; ring⟩, fun hd2 => hp2_n315 (dvd_trans hd2 hdl.1)⟩
      have hB_cov : ∀ r, 936 ≤ r → r ≤ 936 + p2 - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r :=
        fun r hr1 hr2 => cov_seed_2178 hp1_split hp1_le r hr1 (by omega)
      have hU0_ok1 : 936 + p2 * 936 ≤ U0 + 1 :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 936 hp2_le951) 936)
          (le_trans (by norm_num) (Nat.add_le_add_right hU0_ge 1))
      exact cover_mul_prime_pow_gen (B := B) (L0 := 936) hm0_pos hp2_lo2 hB_sub hB_cov hU0_ok1 hcov0 k2
    · have hp2_le631 : p2 ≤ 631 := by
        rcases hhi_pairs (by omega) with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> omega
      exact cover_mul_pair_odd_631 hm0_pos hp2_lo2 hp2_le631 le_rfl (by decide) h311_nD
        h311_p1_gap (le_trans hp1_le627 (by decide)) hp1_nD hp1_odd hp1_n3 (fun _ => by decide)
        ⟨p2, rfl⟩ hp2_p hp2_n311 hp2_np1 hp2_ge311 hU0_ok_pair hcov0 k2
  have hU1_ge : U0 ≤ U0 * p2 ^ k2 := Nat.le_mul_of_pos_right U0 (pow_pos hp2_p.pos _)
  -- Lift 2: 311^k0 using cover_mul_pair_odd_631 on (p1, p2)
  have hU1_ok : 28218 + 631 * 936 ≤ U0 * p2 ^ k2 + 1 := le_trans hU0_ok_pair (Nat.add_le_add_right hU1_ge 1)
  have hbig12 : 304 ≤ p2 - p1 → p1 ≤ 607 := fun h => by
    by_contra hgt; have := h608 (by omega); omega
  have hcov2 : ∀ t, 936 ≤ t → t ≤ U0 * p2 ^ k2 * 311 ^ k0 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_pair_odd_631 hm1_pos (by decide) (by decide) hp1_ge311 hp1_le627 hp1_nD
      hp12 hp2_le951 hp2_nD hp2_odd hp2_n3 hbig12
      ⟨311 * p2 ^ k2, by dsimp only [m1, m0]; ring⟩ hp311_p h311_np1 h311_np2 le_rfl hU1_ok hcov1 k0
  have hU2_ge : U0 ≤ U0 * p2 ^ k2 * 311 ^ k0 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  -- Lift 3: p1^k1 using cover_mul_pair_odd_631 on (311, p2)
  have hU2_ok : 28218 + 631 * 936 ≤ U0 * p2 ^ k2 * 311 ^ k0 + 1 := le_trans hU0_ok_pair (Nat.add_le_add_right hU2_ge 1)
  have hcov3 : ∀ t, 936 ≤ t → t ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_pair_odd_631 hm2_pos hp1_lo2 hp1_le631 le_rfl (by decide) h311_nD
      h311_p2_gap hp2_le951 hp2_nD hp2_odd hp2_n3 (fun _ => by decide)
      ⟨p1 * p2 ^ k2 * 311 ^ k0, by dsimp only [m2, m1, m0]; ring⟩ hp1_p hp1_n311 hp1_np2 hp1_ge311 hU2_ok hcov2 k1
  have hU3_ge : U0 ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
  -- Lift 4: p3^a3 directly using B = m3.properDivisors (L0 = 936)
  have hp3_nm3 : ¬ p3 ∣ m3 := by
    intro h
    have h' : p3 ∣ 315 * 311 * p1 * p2 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 := h
    rcases hp3_p.dvd_mul.mp h' with h1 | hk1
    · rcases hp3_p.dvd_mul.mp h1 with h2 | hk0
      · rcases hp3_p.dvd_mul.mp h2 with h3 | hk2
        · rcases hp3_p.dvd_mul.mp h3 with h4 | hp2d
          · rcases hp3_p.dvd_mul.mp h4 with h5 | hp1d
            · rcases hp3_p.dvd_mul.mp h5 with h315 | h311d
              · exact hp3_n315 h315
              · exact hp3_n311 h311d
            · exact hp3_np1 hp1d
          · exact hp3_np2 hp2d
        · exact hp3_np2 (hp3_p.dvd_of_dvd_pow hk2)
      · exact hp3_n311 (hp3_p.dvd_of_dvd_pow hk0)
    · exact hp3_np1 (hp3_p.dvd_of_dvd_pow hk1)
  have hB3_sub : ∀ b ∈ m3.properDivisors, b ∣ m3 ∧ ¬ p3 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpb => hp3_nm3 (dvd_trans hpb (Nat.mem_properDivisors.mp hb).1)⟩
  have hB3_cov : ∀ r, 936 ≤ r → r ≤ 936 + p3 - 1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov3 r hr1 (le_trans (le_trans hr2 hp3_hi_le) (le_trans (le_trans (by norm_num) hU0_ge) hU3_ge))
  have hU3_ok : 936 + p3 * 936 ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 + 1 :=
    le_trans hp3_mul_le (le_trans (by norm_num) (Nat.add_le_add_right (le_trans hU0_ge hU3_ge) 1))
  have hcov4 : ∀ t, 936 ≤ t → t ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 →
      ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 936)
      hm3_pos hp3_lo2 hB3_sub hB3_cov hU3_ok hcov3 a3
  have hU4_ge : 1021390896100 ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 := by
    have hp3a : 331 ≤ p3 ^ a3 := le_trans hp3_331 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    exact le_trans (by norm_num) (Nat.mul_le_mul (le_trans hU0_ge hU3_ge) hp3a)
  -- Lift 5: p4^a4 directly using B = m4.properDivisors (L0 = 936)
  have hp4_nm4 : ¬ p4 ∣ m4 := by
    intro h
    rcases hp4_p.dvd_mul.mp h with hm3d | ha3
    · have h' : p4 ∣ 315 * 311 * p1 * p2 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 := hm3d
      rcases hp4_p.dvd_mul.mp h' with h1 | hk1
      · rcases hp4_p.dvd_mul.mp h1 with h2 | hk0
        · rcases hp4_p.dvd_mul.mp h2 with h3 | hk2
          · rcases hp4_p.dvd_mul.mp h3 with h4 | hp2d
            · rcases hp4_p.dvd_mul.mp h4 with h5 | hp1d
              · rcases hp4_p.dvd_mul.mp h5 with h315 | h311d
                · exact hp4_n315 h315
                · exact hp4_n311 h311d
              · exact hp4_np1 hp1d
            · exact hp4_np2 hp2d
          · exact hp4_np2 (hp4_p.dvd_of_dvd_pow hk2)
        · exact hp4_n311 (hp4_p.dvd_of_dvd_pow hk0)
      · exact hp4_np1 (hp4_p.dvd_of_dvd_pow hk1)
    · exact hp4_np3 (hp4_p.dvd_of_dvd_pow ha3)
  have hB4_sub : ∀ b ∈ m4.properDivisors, b ∣ m4 ∧ ¬ p4 ∣ b := fun b hb =>
    ⟨(Nat.mem_properDivisors.mp hb).1, fun hpb => hp4_nm4 (dvd_trans hpb (Nat.mem_properDivisors.mp hb).1)⟩
  have hB4_cov : ∀ r, 936 ≤ r → r ≤ 936 + p4 - 1 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hcov4 r hr1 (le_trans (le_trans hr2 hp4_hi_le) (le_trans (by norm_num) hU4_ge))
  have hU4_ok : 936 + p4 * 936 ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 + 1 :=
    le_trans hp4_mul_le (le_trans (by norm_num) (Nat.add_le_add_right hU4_ge 1))
  have hcov5 : ∀ t, 936 ≤ t → t ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 * p4 ^ a4 →
      ∃ T ⊆ (m4 * p4 ^ a4).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (B := m4.properDivisors) (L0 := 936)
      hm4_pos hp4_lo2 hB4_sub hB4_cov hU4_ok hcov4 a4
  have hm4_eq : m4 * p4 ^ a4 = n := by
    have he_eq : 311 * 311 ^ k0 = 311 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
    have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
    have ha2_eq : p2 * p2 ^ k2 = p2 ^ a2 := by rw [← pow_succ', Nat.sub_add_cancel ha2_pos]
    rw [hn_eq]; dsimp only [m4, m3, m2, m1, m0]
    calc 315 * 311 * p1 * p2 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 * p4 ^ a4
        = 315 * (311 * 311 ^ k0) * (p1 * p1 ^ k1) * (p2 * p2 ^ k2) * p3 ^ a3 * p4 ^ a4 := by ring
      _ = 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [he_eq, ha1_eq, ha2_eq]
  have hΔ_le_U : Δ ≤ U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 * p4 ^ a4 := by
    have h100n_eq : 100 * n = 315 * (U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 * p4 ^ a4) := by
      rw [← hm4_eq]; dsimp only [m4, m3, m2, m1, m0, U0]; ring
    have h8200_lt : 8200 * Δ < 100 * n := by
      calc 8200 * Δ = 100 * (82 * Δ) := by ring
        _ < 100 * n := Nat.mul_lt_mul_of_pos_left hDel_lt (by decide)
    have h100n_le : 100 * n ≤ 8200 * (U0 * p2 ^ k2 * 311 ^ k0 * p1 ^ k1 * p3 ^ a3 * p4 ^ a4) := by
      rw [h100n_eq]; exact Nat.mul_le_mul_right _ (by decide : 315 ≤ 8200)
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h8200_lt h100n_le))
  obtain ⟨T, hT, hs⟩ := hcov5 Δ h936 hΔ_le_U
  rw [hm4_eq] at hT
  exact ⟨T, hT, hs⟩

private theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e7⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 2 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_eq : e5 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he7_eq : e7 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 311 := hx4.2.1.symm
  have he_lo : 1 ≤ e := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_313, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp1_split : p1 = 313 ∨ 317 ≤ p1 := prime_313_or_ge_317 hp1_p hp1_313
  have hp2_317 : 317 ≤ p2 := prime_ge_317 hp2_p (by omega)
  have hp3_331 : 331 ≤ p3 := prime_ge_331 hp3_p (by omega)
  have hp4_337 : 337 ≤ p4 := prime_ge_337 hp4_p (by omega)
  have hn_eq : n = 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 2 = 13 := by decide
    have h5s : sigmaPE 5 1 = 6 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    rw [h3s, h5s, h7s]; ring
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
    tail_bounds_of_abundant hp1_313 hp2_317 hp3_331 hp4_337 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  -- Size caps on p3 and p4 from n < 10^21
  have hp3_hi : p3 < 320748 := by
    by_contra hge
    have hp3_ge : 320748 ≤ p3 := Nat.le_of_not_lt hge
    have hp4_ge : 320750 ≤ p4 := by omega
    have h311e : 311 ≤ 311 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 311) he_lo
    have hp1a : 313 ≤ p1 ^ a1 := le_trans hp1_313 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
    have hp2a : 317 ≤ p2 ^ a2 := le_trans hp2_317 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3a : 320748 ≤ p3 ^ a3 := le_trans hp3_ge (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4a : 320750 ≤ p4 ^ a4 := le_trans hp4_ge (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h311e) hp1a) hp2a) hp3a) hp4a)
    exact not_lt_of_ge hge_n hn_lt
  have hp4_hi : p4 < 310811776 := by
    by_contra hge
    have hp4_ge : 310811776 ≤ p4 := Nat.le_of_not_lt hge
    have h311e : 311 ≤ 311 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 311) he_lo
    have hp1a : 313 ≤ p1 ^ a1 := le_trans hp1_313 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
    have hp2a : 317 ≤ p2 ^ a2 := le_trans hp2_317 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3a : 331 ≤ p3 ^ a3 := le_trans hp3_331 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hp4a : 310811776 ≤ p4 ^ a4 := le_trans hp4_ge (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
    have hge_n : 10 ^ 21 ≤ n := by
      rw [hn_eq]
      exact le_trans (by norm_num)
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h311e) hp1a) hp2a) hp3a) hp4a)
    exact not_lt_of_ge hge_n hn_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨156 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨208 * sigmaPE 311 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨105 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 311))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  have hn_gt_1000 : 1000 < n := by
    have h1 : 315 * 311 ≤ n := by
      rw [hn_eq]
      have h311e : 311 ≤ 311 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 311) he_lo
      have h1234 : 1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hp1_p.pos _) (pow_pos hp2_p.pos _))
          (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
      calc 315 * 311 = (315 * 311) * 1 := by ring
        _ ≤ (315 * 311 ^ e) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 315 h311e) h1234
        _ = 315 * 311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    omega
  have hD315_sub_n : D315 ⊆ n.properDivisors := fun x hx => by
    have hdl := mem_D315_dvd_le hx
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_trans hdl.1 ⟨311 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
  -- Case 1: Δ ≤ 306
  by_cases hsmall1 : Δ ≤ 306
  · obtain ⟨T, hT, hs⟩ := D315_cov_lo Δ (by omega) hsmall1
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hD315_sub_n) hs)
  -- Case 2: 318 ≤ Δ ≤ 621
  · by_cases hsmall2 : Δ ≤ 621
    · obtain ⟨T, hT, hs⟩ := D315_cov_hi Δ (by omega) hsmall2
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hD315_sub_n) hs)
    -- Case 3: 630 ≤ Δ ≤ 930 (Δ ≡ 6 mod 12 rules out [622, 629] and [931, 935]!)
    · by_cases hsmall3 : Δ ≤ 930
      · obtain ⟨T, hT, hs⟩ := D315_cov_hi (Δ - 311) (by omega) (by omega)
        have h311_nT : 311 ∉ T := fun h => not_mem_D315_of_gt105_ne315 (by decide) (by decide) (hT h)
        have h311_mem : 311 ∈ n.properDivisors := by
          rcases dvd_pow_self 311 (by omega : e ≠ 0) with ⟨c, hc⟩
          exact Nat.mem_properDivisors.mpr
            ⟨⟨315 * c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hc]; ring⟩, by omega⟩
        have hsub : insert 311 T ⊆ n.properDivisors := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · exact h311_mem
          · exact hD315_sub_n (hT hzT)
        exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hsub (by rw [Finset.sum_insert h311_nT, hs]; omega))
      -- Case 4: 936 ≤ Δ
      · have h936 : 936 ≤ Δ := by omega
        have h608 : 608 ≤ p1 → p2 < 637 := fun hp1 =>
          p2_lt_637_of_608 hp1 hp23 hp34 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
        have hhi_pairs : 612 ≤ p1 →
            (p1 = 613 ∧ p2 = 617) ∨ (p1 = 613 ∧ p2 = 619) ∨ (p1 = 613 ∧ p2 = 631) ∨
            (p1 = 617 ∧ p2 = 619) ∨ (p1 = 617 ∧ p2 = 631) ∨ (p1 = 619 ∧ p2 = 631) := fun hp1 => by
          have hp2_635 : p2 < 635 := p2_lt_635_of_612 hp1 hp23 hp34 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
          exact mk_hi_pairs (prime_in_612_627 hp1_p hp1 (by omega))
            (prime_in_614_634 hp2_p (by omega) (by omega)) hp12
        obtain ⟨T, hT, hs⟩ := case_large_delta he_lo ha1_pos ha2_pos ha3_pos
          hp1_p hp2_p hp3_p hp4_p hp1_odd hp2_odd hp1_split hp1_313 hp1_hi hp2_317 hp2_hi
          hp3_331 hp3_hi hp4_337 hp4_hi hp12 hp23 hp34 h608 hhi_pairs hn_eq hDel_lt h936
        exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box313P311H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  Erdos470Box313P311H1.h1_proof
