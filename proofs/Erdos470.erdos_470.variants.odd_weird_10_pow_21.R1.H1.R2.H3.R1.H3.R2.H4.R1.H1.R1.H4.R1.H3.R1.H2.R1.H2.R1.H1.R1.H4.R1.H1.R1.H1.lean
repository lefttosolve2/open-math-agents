import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier;
-- pure symbolic interval-coverage proof (zero enumeration, zero DFS):
-- D315 ∪ {461, p₁, p₃} closes the 774 gap unconditionally inside the continuous seed [318, 1709],
-- a 35-divisor chain reaches [318, 461 * p₁ * p₃] inside (315 * 461 * p₁ * p₃).properDivisors,
-- and five multiplicative lifts (p₂^a₂, 461^(e-1), p₁^(a₁-1), p₃^(a₃-1), p₄^a₄) reach n / 315 > Δ(n).

/-!
# Box Closure (`3^2, 5^1, 7^1, 461^(≥1)` and Four Primes `≥ 463`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1`:
no odd weird `n < 10^21` with prime-power factorization
`[(3, 2), (5, 1), (7, 1), (461, e), (p₁, a₁), (p₂, a₂), (p₃, a₃), (p₄, a₄)]`
and odd primes `463 ≤ p₁ < p₂ < p₃ < p₄` exists.

## Proof structure (pure symbolic coverage, zero DFS)
1. **Abundance bounds on tail primes & excess:**
   From `463 ≤ p₁ < p₂ < p₃ < p₄` prime, we obtain `463 ≤ p₁`, `467 ≤ p₂`, `479 ≤ p₃`, `487 ≤ p₄`.
   Multiplicative abundance `2 * n < σ(n)` forces strict ordered tail caps
   `p₁ < 539`, `p₂ < 572`, `p₃ < 647`, `p₄ < 999`, and `474 * Δ(n) < n`.
2. **Congruence & low-excess closure (`Δ < 318`):**
   Since `4 ∣ 624 ∣ σ(n)`, `3 ∣ 624 ∣ σ(n)`, `3 ∣ 315 ∣ n`, and `Odd n`, we have `Δ(n) ≡ 6 (mod 12)`.
   Thus `Δ(n) < 318` forces `3 ≤ Δ(n) ≤ 306`, covered directly by `D315`.
3. **Unconditional seed `[318, 1709]` (closing gap `774` via `p₃`) & 35-divisor chain:**
   `D315 ∪ {461, p₃}` covers `[318, 1082]` (with `p₃ + D315` bridging `[768, 778]`, including `774`,
   for all `479 ≤ p₃ ≤ 646`), and `S₀ = D315 ∪ {461, p₁, p₃}` covers `[318, 1709]`.
   A 35-divisor chain `L1 ++ L2 ++ L3` covers `[318, 461 * p₁ * p₃]` inside `(315 * 461 * p₁ * p₃).properDivisors`.
4. **Five multiplicative lifts (`p₂^a₂`, `461^(e-1)`, `p₁^(a₁-1)`, `p₃^(a₃-1)`, `p₄^a₄`):**
   `cover_mul_pair_619` (width `619`) lifts `p₂^a₂`, `461^(e-1)`, `p₁^(a₁-1)`, and
   `cover_mul_wide_1080` (width `1080`, inserting `461`) lifts `p₃^(a₃-1)` and `p₄^a₄`,
   reaching `[318, n / 315]` inside `n.properDivisors`. Since `474 * Δ(n) < n = 315 * (n / 315)`,
   we get `Δ(n) ≤ n / 315` and `n.Pseudoperfect`, contradicting `n.Weird`.
-/

namespace Erdos470Box463P461H1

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
    (624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (315 * 460 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 461 * b1 * b2 * b3 * b4) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 461) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (315 * 460 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = (624 * 315) * (((((sigmaPE 461 e * 460) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((461 ^ e * 461) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
    _ = (315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 461 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_463 : 463 ≤ p1) (hp2_467 : 467 ≤ p2) (hp3_479 : 479 ≤ p3) (hp4_487 : 487 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 539 ∧ p2 < 572 ∧ p3 < 647 ∧ p4 < 999 ∧
    474 * (624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 539) (b2 := 541) (b3 := 543) (b4 := 545) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    have hconst : 624 * 461 * 539 * 541 * 543 * 545 ≤ 2 * (315 * 460 * 538 * 540 * 542 * 544) := by norm_num
    have hlt : sn * (315 * 460 * 538 * 540 * 542 * 544) < (2 * n) * (315 * 460 * 538 * 540 * 542 * 544) := by
      calc sn * (315 * 460 * 538 * 540 * 542 * 544)
          < n * (624 * 461 * 539 * 541 * 543 * 545) := hprod
        _ ≤ n * (2 * (315 * 460 * 538 * 540 * 542 * 544)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 460 * 538 * 540 * 542 * 544) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 463) (b2 := 572) (b3 := 574) (b4 := 576) (by decide) (by decide) (by decide) (by decide)
      hp1_463 (by omega) (by omega) (by omega)
    have hconst : 624 * 461 * 463 * 572 * 574 * 576 ≤ 2 * (315 * 460 * 462 * 571 * 573 * 575) := by norm_num
    have hlt : sn * (315 * 460 * 462 * 571 * 573 * 575) < (2 * n) * (315 * 460 * 462 * 571 * 573 * 575) := by
      calc sn * (315 * 460 * 462 * 571 * 573 * 575)
          < n * (624 * 461 * 463 * 572 * 574 * 576) := hprod
        _ ≤ n * (2 * (315 * 460 * 462 * 571 * 573 * 575)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 460 * 462 * 571 * 573 * 575) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 463) (b2 := 467) (b3 := 647) (b4 := 649) (by decide) (by decide) (by decide) (by decide)
      hp1_463 hp2_467 (by omega) (by omega)
    have hconst : 624 * 461 * 463 * 467 * 647 * 649 ≤ 2 * (315 * 460 * 462 * 466 * 646 * 648) := by norm_num
    have hlt : sn * (315 * 460 * 462 * 466 * 646 * 648) < (2 * n) * (315 * 460 * 462 * 466 * 646 * 648) := by
      calc sn * (315 * 460 * 462 * 466 * 646 * 648)
          < n * (624 * 461 * 463 * 467 * 647 * 649) := hprod
        _ ≤ n * (2 * (315 * 460 * 462 * 466 * 646 * 648)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 460 * 462 * 466 * 646 * 648) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 463) (b2 := 467) (b3 := 479) (b4 := 999) (by decide) (by decide) (by decide) (by decide)
      hp1_463 hp2_467 hp3_479 (by omega)
    have hconst : 624 * 461 * 463 * 467 * 479 * 999 ≤ 2 * (315 * 460 * 462 * 466 * 478 * 998) := by norm_num
    have hlt : sn * (315 * 460 * 462 * 466 * 478 * 998) < (2 * n) * (315 * 460 * 462 * 466 * 478 * 998) := by
      calc sn * (315 * 460 * 462 * 466 * 478 * 998)
          < n * (624 * 461 * 463 * 467 * 479 * 999) := hprod
        _ ≤ n * (2 * (315 * 460 * 462 * 466 * 478 * 998)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 460 * 462 * 466 * 478 * 998) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 463) (b2 := 467) (b3 := 479) (b4 := 487) (by decide) (by decide) (by decide) (by decide)
      hp1_463 hp2_467 hp3_479 hp4_487
    have hconst : 474 * (624 * 461 * 463 * 467 * 479 * 487) ≤
        949 * (315 * 460 * 462 * 466 * 478 * 486) := by norm_num
    have hlt : (474 * sn) * (315 * 460 * 462 * 466 * 478 * 486) <
        (949 * n) * (315 * 460 * 462 * 466 * 478 * 486) := by
      calc (474 * sn) * (315 * 460 * 462 * 466 * 478 * 486)
          = 474 * (sn * (315 * 460 * 462 * 466 * 478 * 486)) := by ring
        _ < 474 * (n * (624 * 461 * 463 * 467 * 479 * 487)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (474 * (624 * 461 * 463 * 467 * 479 * 487)) := by ring
        _ ≤ n * (949 * (315 * 460 * 462 * 466 * 478 * 486)) := Nat.mul_le_mul_left n hconst
        _ = (949 * n) * (315 * 460 * 462 * 466 * 478 * 486) := by ring
    have h474 : 474 * sn < 949 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 474 * (sn - 2 * n) + 474 * (2 * n) = 474 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h949 : 949 * n = n + 474 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h949]; exact h474)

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

/- ### Part 3: Base `315.divisors`, unconditional `[318, 1709]` seed, 35-divisor chain, and lifts -/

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

private lemma not_mem_D315_of_gt {x : ℕ} (hx : 315 < x) : x ∉ D315 :=
  fun h => by have := (mem_D315_dvd_le h).2; omega

private lemma cov_seed_1082 {p3 : ℕ} (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) :
    ∀ t, 318 ≤ t → t ≤ 1082 →
      ∃ T ⊆ insert p3 (insert 461 D315), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  let S : Finset ℕ := insert p3 (insert 461 D315)
  have hD_sub : D315 ⊆ S := by
    intro z hz; simp only [S, Finset.mem_insert]; right; right; exact hz
  by_cases h1 : t ≤ 621
  · obtain ⟨T, hT, hs⟩ := D315_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT hD_sub, hs⟩
  · by_cases h2 : t ≤ 767
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - 461) (by omega) (by omega)
      have hnot : 461 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
      refine ⟨insert 461 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
      · simp
      · exact hD_sub (hT hzT)
    · by_cases h3 : t ≤ 778
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - p3) (by omega) (by omega)
        have hnot : p3 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert p3 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)
      · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - 461) (by omega) (by omega)
        have hnot : 461 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
        refine ⟨insert 461 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)

private lemma cov_seed_1709 {p1 p3 : ℕ}
    (hp1_lo : 463 ≤ p1) (hp1_hi : p1 < 539)
    (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) (hp13 : p1 + 4 ≤ p3) :
    ∀ t, 318 ≤ t → t ≤ 1709 →
      ∃ T ⊆ insert p1 (insert p3 (insert 461 D315)), ∑ d ∈ T, d = t := by
  let S1 : Finset ℕ := insert p3 (insert 461 D315)
  let S : Finset ℕ := insert p1 S1
  have hD_sub : D315 ⊆ S := by
    intro z hz; simp only [S, S1, Finset.mem_insert]; right; right; right; exact hz
  have hp1_nS1 : p1 ∉ S1 := by
    intro h; simp only [S1, Finset.mem_insert] at h
    rcases h with h1 | h2 | hd
    · omega
    · omega
    · exact not_mem_D315_of_gt (by omega) hd
  have h1082_p1 := cover_insert_step hp1_nS1 (by omega) (cov_seed_1082 hp3_lo hp3_hi)
  intro t ht1 ht2
  by_cases h1 : t ≤ 1082 + p1
  · exact h1082_p1 t ht1 h1
  · by_cases h2 : t ≤ p1 + p3 + 621
    · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - (p1 + p3)) (by omega) (by omega)
      have hp3_n : p3 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
      have hp1_n : p1 ∉ insert p3 T := fun h => by
        rcases Finset.mem_insert.mp h with hEq | hT2
        · omega
        · exact not_mem_D315_of_gt (by omega) (hT hT2)
      refine ⟨insert p1 (insert p3 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert hp3_n, hs]; omega⟩
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · simp
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · simp
        · exact hD_sub (hT hz2)
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - (461 + p1 + p3)) (by omega) (by omega)
      have h0_n : 461 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
      have hp3_n : p3 ∉ insert 461 T := fun h => by
        rcases Finset.mem_insert.mp h with hEq | hT2
        · omega
        · exact not_mem_D315_of_gt (by omega) (hT hT2)
      have hp1_n : p1 ∉ insert p3 (insert 461 T) := fun h => by
        rcases Finset.mem_insert.mp h with hEq | h1'
        · omega
        · rcases Finset.mem_insert.mp h1' with hEq2 | hT2
          · omega
          · exact not_mem_D315_of_gt (by omega) (hT hT2)
      refine ⟨insert p1 (insert p3 (insert 461 T)), ?_,
        by rw [Finset.sum_insert hp1_n, Finset.sum_insert hp3_n, Finset.sum_insert h0_n, hs]; omega⟩
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
      · simp
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · simp
        · rcases Finset.mem_insert.mp hz2 with rfl | hz3
          · simp
          · exact hD_sub (hT hz3)

private lemma cover_mul_pair_619 {m a b q U : ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 619)
    (ha_lo : 461 ≤ a) (ha_hi : a ≤ 538) (hb_lo : a + 2 ≤ b) (hb_hi : b ≤ 571)
    (h315 : 315 * a * b ∣ m)
    (hq_p : q.Prime) (hq_na : ¬ q ∣ a) (hq_nb : ¬ q ∣ b) (hq_ge : 461 ≤ q)
    (hU_lo : 3769 + 619 * 318 ≤ U + 1)
    (hcov : ∀ t, 318 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 318 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n7 : ¬ q ∣ 7 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hba : b - a ≤ 43
  · let B : Finset ℕ := insert (7 * b) (insert (7 * a) D315)
    have hD_sub : D315 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hd
      · refine ⟨dvd_trans ⟨45 * a, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | hb
        · exact hq_n7 h7
        · exact hq_nb hb
      · refine ⟨dvd_trans ⟨45 * b, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | ha
        · exact hq_n7 h7
        · exact hq_na ha
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, 7 * a + 3 ≤ r → r ≤ 7 * a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 7 * a + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * a) (by omega) (by omega)
        have h7a_n : 7 * a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ 7 * a + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * b) (by omega) (by omega)
          have h7b_n : 7 * b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert (7 * b) T, ?_, by rw [Finset.sum_insert h7b_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - 7 * a) (by omega) (by omega)
          have h7a_n : 7 * a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
    exact cover_mul_prime_pow_gen (L0 := 7 * a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 318 hq_hi)) hU_lo) hcov
  · let B : Finset ℕ := insert b (insert a D315)
    have hD_sub : D315 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hd
      · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
      · exact ⟨dvd_trans ⟨315 * b, by ring⟩ h315, hq_na⟩
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, a + 3 ≤ r → r ≤ a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ a + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - a) (by omega) (by omega)
        have ha_n : a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ a + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - b) (by omega) (by omega)
          have hb_n : b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert b T, ?_, by rw [Finset.sum_insert hb_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - a) (by omega) (by omega)
          have ha_n : a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
    exact cover_mul_prime_pow_gen (L0 := a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 318 hq_hi)) hU_lo) hcov

private lemma cover_mul_wide_1080 {m p1 q U : ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 998)
    (hp1_lo : 463 ≤ p1) (hp1_hi : p1 < 539)
    (h315 : 315 * 461 * p1 ∣ m)
    (hq_p : q.Prime) (hq_n461 : ¬ q ∣ 461) (hq_np1 : ¬ q ∣ p1) (hq_ge : 461 ≤ q)
    (hU_lo : 3230 + 998 * 318 ≤ U + 1)
    (hcov : ∀ t, 318 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 318 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n3 : ¬ q ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hq_n7 : ¬ q ∣ 7 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hgap : p1 - 461 ≤ 43
  · let B0 : Finset ℕ := insert (7 * p1) (insert (7 * 461) D315)
    have hD_sub : D315 ⊆ B0 := by
      intro z hz; simp only [B0, Finset.mem_insert]; right; right; exact hz
    have hB0_cov : ∀ r, 7 * 461 + 3 ≤ r → r ≤ 7 * 461 + 621 → ∃ T ⊆ B0, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 7 * 461 + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * 461) (by omega) (Nat.sub_le_iff_le_add'.mpr h1)
        have hnot : 7 * 461 ∉ T := fun h => not_mem_D315_of_gt (by norm_num) (hT h)
        refine ⟨insert (7 * 461) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B0]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ 7 * 461 + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * p1) (by omega) (by omega)
          have hnot : 7 * p1 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert (7 * p1) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B0]
          · exact hD_sub (hT hzT)
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - 7 * 461) (by omega) (Nat.sub_le_iff_le_add'.mpr hr2)
          have hnot : 7 * 461 ∉ T := fun h => not_mem_D315_of_gt (by norm_num) (hT h)
          refine ⟨insert (7 * 461) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B0]
          · exact hD_sub (hT hzT)
    let B : Finset ℕ := insert 461 B0
    have h461_nB0 : 461 ∉ B0 := by
      intro h; simp only [B0, Finset.mem_insert] at h
      rcases h with h1 | h2 | hd
      · omega
      · omega
      · exact not_mem_D315_of_gt (by decide) hd
    have hB_wide := cover_insert_step h461_nB0 (by norm_num) hB0_cov
    have hB_cov : ∀ r, 7 * 461 + 3 ≤ r → r ≤ 7 * 461 + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r :=
      fun r hr1 hr2 => hB_wide r hr1 (by omega)
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, B0, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hd
      · exact ⟨dvd_trans ⟨315 * p1, by ring⟩ h315, hq_n461⟩
      · refine ⟨dvd_trans ⟨45 * 461, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | hp1
        · exact hq_n7 h7
        · exact hq_np1 hp1
      · refine ⟨dvd_trans ⟨45 * p1, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | h461
        · exact hq_n7 h7
        · exact hq_n461 h461
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨461 * p1, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    exact cover_mul_prime_pow_gen (L0 := 7 * 461 + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by norm_num) (Nat.mul_le_mul_right 318 hq_hi)) hU_lo) hcov
  · let B0 : Finset ℕ := insert (3 * p1) (insert (3 * 461) D315)
    have hD_sub : D315 ⊆ B0 := by
      intro z hz; simp only [B0, Finset.mem_insert]; right; right; exact hz
    have hB0_cov : ∀ r, 3 * 461 + 3 ≤ r → r ≤ 3 * 461 + 621 → ∃ T ⊆ B0, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 3 * 461 + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 3 * 461) (by omega) (by omega)
        have hnot : 3 * 461 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
        refine ⟨insert (3 * 461) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B0]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ 3 * 461 + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 3 * p1) (by omega) (by omega)
          have hnot : 3 * p1 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert (3 * p1) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B0]
          · exact hD_sub (hT hzT)
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - 3 * 461) (by omega) (by omega)
          have hnot : 3 * 461 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
          refine ⟨insert (3 * 461) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B0]
          · exact hD_sub (hT hzT)
    let B : Finset ℕ := insert 461 B0
    have h461_nB0 : 461 ∉ B0 := by
      intro h; simp only [B0, Finset.mem_insert] at h
      rcases h with h1 | h2 | hd
      · omega
      · omega
      · exact not_mem_D315_of_gt (by decide) hd
    have hB_wide := cover_insert_step h461_nB0 (by norm_num) hB0_cov
    have hB_cov : ∀ r, 3 * 461 + 3 ≤ r → r ≤ 3 * 461 + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r :=
      fun r hr1 hr2 => hB_wide r hr1 (by omega)
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, B0, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hd
      · exact ⟨dvd_trans ⟨315 * p1, by ring⟩ h315, hq_n461⟩
      · refine ⟨dvd_trans ⟨105 * 461, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h3 | hp1
        · exact hq_n3 h3
        · exact hq_np1 hp1
      · refine ⟨dvd_trans ⟨105 * p1, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h3 | h461
        · exact hq_n3 h3
        · exact hq_n461 h461
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨461 * p1, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    exact cover_mul_prime_pow_gen (L0 := 3 * 461 + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by norm_num) (Nat.mul_le_mul_right 318 hq_hi)) hU_lo) hcov

private def dRest : List ℕ :=
  [3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def dProp : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def L1 (p3 : ℕ) : List ℕ :=
  dRest.flatMap (fun d => [461 * d, p3 * d])

private def L2 (p3 : ℕ) : List ℕ :=
  dProp.map (fun d => 461 * p3 * d)

private lemma L1_sum (p3 : ℕ) : (L1 p3).sum = 623 * 461 + 623 * p3 := by
  simp only [L1, dRest, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p3 : ℕ) : (L2 p3).sum = 309 * (461 * p3) := by
  simp only [L2, dProp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma L1_nodup {p3 : ℕ} (hp3_p : p3.Prime) (hp3_479 : 479 ≤ p3) : (L1 p3).Nodup := by
  have hdisj_pair : ∀ d1 ∈ dRest, ∀ d2 ∈ dRest, 461 * d1 ≠ p3 * d2 := by
    intro d1 hd1 d2 _ heq
    have hd1_le : d1 ≤ 315 := by
      have hall : dRest.all (fun x => decide (x ≤ 315)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hd1_pos : 0 < d1 := by
      have hall : dRest.all (fun x => decide (0 < x)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hp3_dvd : p3 ∣ 461 * d1 := ⟨d2, heq⟩
    rcases hp3_p.dvd_mul.mp hp3_dvd with h461 | hd
    · have := Nat.le_of_dvd (by decide) h461; omega
    · have := Nat.le_of_dvd hd1_pos hd; omega
  have hdRest_nd : dRest.Nodup := by decide
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ dRest) →
      (L.flatMap (fun d => [461 * d, p3 * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ dRest := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ dRest := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj_pair d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 461) heq
            subst this; exact hnd.1 hd'
          · exact hdisj_pair d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact (hdisj_pair d' (hrest_sub d' hd') d hd_mem heq.symm)
        · have : d = d' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p3) heq
          subst this; exact hnd.1 hd'
  exact haux dRest hdRest_nd (fun _ h => h)

private lemma L2_nodup {p3 : ℕ} (hp3_pos : 0 < p3) : (L2 p3).Nodup := by
  have hnd : dProp.Nodup := by decide
  exact hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp3_pos) h)

private lemma L1_bounds {p3 : ℕ} (hp3_lo : 479 ≤ p3) :
    ∀ x ∈ L1 p3, 1383 ≤ x ∧ x ≤ 315 * p3 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hdb : 3 ≤ d ∧ d ≤ 315 := by
    have hall : dRest.all (fun y => decide (3 ≤ y) && decide (y ≤ 315)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma L1_dvd {p3 : ℕ} : ∀ x ∈ L1 p3, x ∣ 315 * 461 * p3 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd_dvd : d ∣ 315 := by
    have hall : dRest.all (fun y => decide (315 % y == 0)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact dvd_trans (mul_dvd_mul_left 461 hd_dvd) ⟨p3, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left p3 hd_dvd) ⟨461, by ring⟩

private lemma L2_bounds {p3 : ℕ} : ∀ x ∈ L2 p3, 461 * p3 ≤ x ∧ x ≤ 105 * (461 * p3) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdb : 1 ≤ d ∧ d ≤ 105 := by
    have hall : dProp.all (fun y => decide (1 ≤ y) && decide (y ≤ 105)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  constructor <;> nlinarith

private lemma L1_chain {p3 : ℕ} (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) :
    ChainOk 318 1709 (L1 p3) := by
  simp only [L1, dRest, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, trivial⟩

private lemma L2_chain {p3 : ℕ} (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) :
    ChainOk 318 (1709 + (L1 p3).sum) (L2 p3) := by
  rw [L1_sum]
  set P := 461 * p3
  have hP_bd : 2 * P + 318 ≤ 1709 + 623 * 461 + 623 * p3 := by dsimp only [P]; nlinarith
  simp only [L2, dProp, List.map_cons, List.map_nil, ChainOk]
  change 318 + P * 1 ≤ _ ∧ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, trivial⟩

private lemma L3_chain {p1 p3 : ℕ} (hp1_lo : 463 ≤ p1) (hp1_hi : p1 < 539)
    (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) :
    ChainOk 318 (1709 + (L1 p3).sum + (L2 p3).sum) [105 * 461 * p1, 315 * 461 * p3] := by
  rw [L1_sum, L2_sum]
  simp only [ChainOk]
  refine ⟨by nlinarith, by nlinarith, trivial⟩

private lemma m0_cover {p1 p3 : ℕ} (hp1_p : p1.Prime) (hp3_p : p3.Prime)
    (hp1_lo : 463 ≤ p1) (hp1_hi : p1 < 539)
    (hp3_lo : 479 ≤ p3) (hp3_hi : p3 < 647) (hp13 : p1 + 4 ≤ p3) :
    ∀ t, 318 ≤ t → t ≤ 461 * p1 * p3 →
      ∃ T ⊆ (315 * 461 * p1 * p3).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert p1 (insert p3 (insert 461 D315))
  set L3 : List ℕ := [105 * 461 * p1, 315 * 461 * p3]
  set m0 := 315 * 461 * p1 * p3
  have hp1_ndvd_base : ¬ p1 ∣ 315 * 461 * p3 := by
    intro h
    rcases hp1_p.dvd_mul.mp h with h1 | hp3d
    · rcases hp1_p.dvd_mul.mp h1 with h315 | h461
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := Nat.le_of_dvd (by decide) h461; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp1_p hp3_p).mp hp3d; omega
  have hS0_cov := cov_seed_1709 hp1_lo hp1_hi hp3_lo hp3_hi hp13
  have hL1_disj : ∀ x ∈ L1 p3, x ∉ S0 := by
    intro x hx hxS
    have hlo := (L1_bounds hp3_lo x hx).1
    simp only [S0, Finset.mem_insert] at hxS
    rcases hxS with h1 | h2 | h3 | hd
    · omega
    · omega
    · omega
    · have := (mem_D315_dvd_le hd).2; omega
  have hcov1 := cover_extend_list (L1 p3) S0 1709 (L1_nodup hp3_p hp3_lo) hL1_disj (L1_chain hp3_lo hp3_hi) hS0_cov
  have hL2_disj : ∀ x ∈ L2 p3, x ∉ S0 ∪ (L1 p3).toFinset := by
    intro x hx hxU
    have hlo := (L2_bounds x hx).1
    rcases Finset.mem_union.mp hxU with hxS | hxL1
    · simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with h1 | h2 | h3 | hd
      · omega
      · omega
      · omega
      · have := (mem_D315_dvd_le hd).2; omega
    · have hhi := (L1_bounds hp3_lo x (List.mem_toFinset.mp hxL1)).2
      omega
  have hcov2 := cover_extend_list (L2 p3) (S0 ∪ (L1 p3).toFinset) (1709 + (L1 p3).sum)
    (L2_nodup (by omega)) hL2_disj (L2_chain hp3_lo hp3_hi) hcov1
  have hL3_nd : L3.Nodup := by
    dsimp only [L3]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; nlinarith
  have hd_dvd_base : ∀ z ∈ (S0 ∪ (L1 p3).toFinset) ∪ (L2 p3).toFinset,
      z ∣ 315 * 461 * p3 ∨ z = p1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzL2
    · rcases Finset.mem_union.mp hz1 with hzS | hzL1
      · simp only [S0, Finset.mem_insert] at hzS
        rcases hzS with rfl | rfl | rfl | hd
        · exact Or.inr rfl
        · exact Or.inl ⟨315 * 461, by ring⟩
        · exact Or.inl ⟨315 * p3, by ring⟩
        · exact Or.inl (dvd_trans (mem_D315_dvd_le hd).1 ⟨461 * p3, by ring⟩)
      · exact Or.inl (L1_dvd z (List.mem_toFinset.mp hzL1))
    · rcases List.mem_map.mp (List.mem_toFinset.mp hzL2) with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ 315 := by
        have hall : dProp.all (fun y => decide (315 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hd_dvd with ⟨k, hk⟩
      exact Or.inl ⟨k, by rw [hk]; ring⟩
  have hL3_disj : ∀ x ∈ L3, x ∉ (S0 ∪ (L1 p3).toFinset) ∪ (L2 p3).toFinset := by
    intro x hx hxU
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rcases hd_dvd_base _ hxU with hdvd | hEq
      · exact hp1_ndvd_base (dvd_trans ⟨105 * 461, by ring⟩ hdvd)
      · nlinarith
    · rcases Finset.mem_union.mp hxU with hx1 | hxL2
      · rcases Finset.mem_union.mp hx1 with hxS | hxL1
        · simp only [S0, Finset.mem_insert] at hxS
          rcases hxS with h1 | h2 | h3 | hd
          · omega
          · omega
          · omega
          · have := (mem_D315_dvd_le hd).2; omega
        · have hhi := (L1_bounds hp3_lo _ (List.mem_toFinset.mp hxL1)).2; omega
      · have hhi := (L2_bounds _ (List.mem_toFinset.mp hxL2)).2; omega
  have hcov3 := cover_extend_list L3 ((S0 ∪ (L1 p3).toFinset) ∪ (L2 p3).toFinset)
    (1709 + (L1 p3).sum + (L2 p3).sum)
    hL3_nd hL3_disj (L3_chain hp1_lo hp1_hi hp3_lo hp3_hi) hcov2
  have hsub_m0 : (((S0 ∪ (L1 p3).toFinset) ∪ (L2 p3).toFinset) ∪ L3.toFinset) ⊆ m0.properDivisors := by
    have hm0_gt : ∀ z : ℕ, z ∣ 315 * 461 * p3 → z ∈ m0.properDivisors := fun z hz => by
      have hz_le : z ≤ 315 * 461 * p3 := Nat.le_of_dvd (by positivity) hz
      have hz_lt : z < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hz ⟨p1, by dsimp only [m0]; ring⟩, hz_lt⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzBase | hzL3
    · rcases hd_dvd_base z hzBase with hdvd | rfl
      · exact hm0_gt z hdvd
      · exact Nat.mem_properDivisors.mpr ⟨⟨315 * 461 * p3, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
    · simp only [L3, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzL3
      rcases hzL3 with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨3 * p3, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact hm0_gt (315 * 461 * p3) dvd_rfl
  intro t ht1 ht2
  have htop : 461 * p1 * p3 ≤ 1709 + (L1 p3).sum + (L2 p3).sum + L3.sum := by
    rw [L2_sum]
    simp only [L3, List.sum_cons, List.sum_nil, add_zero]
    have h624 : 461 * p1 * p3 ≤ 624 * 461 * p3 := by
      have h1 : p1 ≤ 624 := by omega
      calc 461 * p1 * p3 = p1 * (461 * p3) := by ring
        _ ≤ 624 * (461 * p3) := Nat.mul_le_mul_right _ h1
        _ = 624 * 461 * p3 := by ring
    omega
  obtain ⟨T, hT, hs⟩ := hcov3 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Main theorem -/

private lemma prime_ge_467 {p : ℕ} (hp : p.Prime) (h : 465 ≤ p) : 467 ≤ p := by
  by_contra hlt
  have : p < 467 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_479 {p : ℕ} (hp : p.Prime) (h : 469 ≤ p) : 479 ≤ p := by
  by_contra hlt
  have : p < 479 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_487 {p : ℕ} (hp : p.Prime) (h : 481 ≤ p) : 487 ≤ p := by
  by_contra hlt
  have : p < 487 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n _hn_lt hweird _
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
  have hx4_eq : x4 = 461 := hx4.2.1.symm
  have he_lo : 1 ≤ e := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_463, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp2_467 : 467 ≤ p2 := prime_ge_467 hp2_p (by omega)
  have hp3_479 : 479 ≤ p3 := prime_ge_479 hp3_p (by omega)
  have hp4_487 : 487 ≤ p4 := prime_ge_487 hp4_p (by omega)
  have hn_eq : n = 315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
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
  obtain ⟨hp1_hi, hp2_hi, hp3_hi, hp4_hi, hDel_lt⟩ :=
    tail_bounds_of_abundant hp1_463 hp2_467 hp3_479 hp4_487 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨156 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨208 * sigmaPE 461 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨105 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 461))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  -- Case split on Δ ≤ 306 vs 318 ≤ Δ (since Δ ≡ 6 mod 12 rules out [307, 317]!)
  by_cases hsmall : Δ ≤ 306
  · have h3_le : 3 ≤ Δ := by omega
    obtain ⟨T, hT, hs⟩ := D315_cov_lo Δ h3_le hsmall
    have hT_sub : T ⊆ n.properDivisors := by
      intro x hx
      have hdl := mem_D315_dvd_le (hT hx)
      have hn_gt : 315 < n := by
        have h1 : 315 * 461 ≤ n := by
          rw [hn_eq]
          have h461e : 461 ≤ 461 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 461) he_lo
          have hp1_p1 : 1 ≤ p1 ^ a1 := pow_pos hp1_p.pos a1
          have hp2_p1 : 1 ≤ p2 ^ a2 := pow_pos hp2_p.pos a2
          have hp3_p1 : 1 ≤ p3 ^ a3 := pow_pos hp3_p.pos a3
          have hp4_p1 : 1 ≤ p4 ^ a4 := pow_pos hp4_p.pos a4
          have h1234 : 1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_p1 hp2_p1) hp3_p1) hp4_p1
          calc 315 * 461 = (315 * 461) * 1 := by ring
            _ ≤ (315 * 461 ^ e) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 315 h461e) h1234
            _ = 315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
        omega
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hdl.1 ⟨461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
  · have h318 : 318 ≤ Δ := by omega
    set m0 := 315 * 461 * p1 * p3
    set U0 := 461 * p1 * p3
    set k0 := e - 1
    set k1 := a1 - 1
    set k3 := a3 - 1
    set m1 := m0 * p2 ^ a2
    set m2 := m1 * 461 ^ k0
    set m3 := m2 * p1 ^ k1
    set m4 := m3 * p3 ^ k3
    have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
    have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos hp2_p.pos _)
    have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
    have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp1_p.pos _)
    have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hp3_p.pos _)
    have hU0_ge : 102239197 ≤ U0 := by
      dsimp only [U0]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 461 hp1_463) hp3_479)
    have hp461_p : Nat.Prime 461 := by norm_num
    have hndvd_pr : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := fun hp hq hne hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have hcov0 := m0_cover hp1_p hp3_p hp1_463 hp1_hi hp3_479 hp3_hi (by omega)
    -- Lift 1: p2^a2 using pair (461, p1)
    have hU0_ok1 : 3769 + 619 * 318 ≤ U0 + 1 := le_trans (by norm_num) (Nat.add_le_add_right hU0_ge 1)
    have hcov1 : ∀ t, 318 ≤ t → t ≤ U0 * p2 ^ a2 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_pair_619 hm0_pos (by omega) (by omega) le_rfl (by decide) (by omega) (by omega)
        ⟨p3, rfl⟩ hp2_p
        (hndvd_pr hp2_p hp461_p (by omega)) (hndvd_pr hp2_p hp1_p (by omega)) (by omega) hU0_ok1 hcov0 a2
    have hU1_ge : U0 ≤ U0 * p2 ^ a2 := Nat.le_mul_of_pos_right U0 (pow_pos hp2_p.pos _)
    -- Lift 2: 461^k0 using pair (p1, p2)
    have hU1_ok : 3769 + 619 * 318 ≤ U0 * p2 ^ a2 + 1 := le_trans hU0_ok1 (Nat.add_le_add_right hU1_ge 1)
    have hp2_dvd_m1 : 315 * p1 * p2 ∣ m1 := by
      have hp2_d : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (by omega)
      rcases hp2_d with ⟨c, hc⟩
      exact ⟨461 * p3 * c, by dsimp only [m1, m0]; rw [hc]; ring⟩
    have hcov2 : ∀ t, 318 ≤ t → t ≤ U0 * p2 ^ a2 * 461 ^ k0 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_pair_619 hm1_pos (by decide) (by decide) (by omega) (by omega) hp12 (by omega)
        hp2_dvd_m1 hp461_p
        (hndvd_pr hp461_p hp1_p (by omega)) (hndvd_pr hp461_p hp2_p (by omega)) le_rfl hU1_ok hcov1 k0
    have hU2_ge : U0 ≤ U0 * p2 ^ a2 * 461 ^ k0 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
    -- Lift 3: p1^k1 using pair (461, p2)
    have hU2_ok : 3769 + 619 * 318 ≤ U0 * p2 ^ a2 * 461 ^ k0 + 1 := le_trans hU0_ok1 (Nat.add_le_add_right hU2_ge 1)
    have h461_p2_dvd_m2 : 315 * 461 * p2 ∣ m2 := by
      have hp2_d : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (by omega)
      rcases hp2_d with ⟨c, hc⟩
      exact ⟨p1 * p3 * c * 461 ^ k0, by dsimp only [m2, m1, m0]; rw [hc]; ring⟩
    have hcov3 : ∀ t, 318 ≤ t → t ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_pair_619 hm2_pos (by omega) (by omega) le_rfl (by decide) (by omega) (by omega)
        h461_p2_dvd_m2 hp1_p
        (hndvd_pr hp1_p hp461_p (by omega)) (hndvd_pr hp1_p hp2_p (by omega)) (by omega) hU2_ok hcov2 k1
    have hU3_ge : U0 ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 := le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
    -- Lift 4: p3^k3 using wide block (461, p1) of width 1080
    have hU0_ok4 : 3230 + 998 * 318 ≤ U0 + 1 := le_trans (by norm_num) (Nat.add_le_add_right hU0_ge 1)
    have hU3_ok : 3230 + 998 * 318 ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 + 1 := le_trans hU0_ok4 (Nat.add_le_add_right hU3_ge 1)
    have h461_p1_dvd_m3 : 315 * 461 * p1 ∣ m3 :=
      ⟨p3 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1, by dsimp only [m3, m2, m1, m0]; ring⟩
    have hcov4 : ∀ t, 318 ≤ t → t ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 →
        ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_wide_1080 hm3_pos (by omega) (by omega) hp1_463 hp1_hi h461_p1_dvd_m3 hp3_p
        (hndvd_pr hp3_p hp461_p (by omega)) (hndvd_pr hp3_p hp1_p (by omega)) (by omega) hU3_ok hcov3 k3
    have hU4_ge : U0 ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 :=
      le_trans hU3_ge (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos _))
    -- Lift 5: p4^a4 using wide block (461, p1) of width 1080
    have hU4_ok : 3230 + 998 * 318 ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 + 1 :=
      le_trans hU0_ok4 (Nat.add_le_add_right hU4_ge 1)
    have h461_p1_dvd_m4 : 315 * 461 * p1 ∣ m4 := dvd_trans h461_p1_dvd_m3 ⟨p3 ^ k3, rfl⟩
    have hcov5 : ∀ t, 318 ≤ t → t ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 * p4 ^ a4 →
        ∃ T ⊆ (m4 * p4 ^ a4).properDivisors, ∑ d ∈ T, d = t :=
      cover_mul_wide_1080 hm4_pos (by omega) (by omega) hp1_463 hp1_hi h461_p1_dvd_m4 hp4_p
        (hndvd_pr hp4_p hp461_p (by omega)) (hndvd_pr hp4_p hp1_p (by omega)) (by omega) hU4_ok hcov4 a4
    have hm4_eq : m4 * p4 ^ a4 = n := by
      have he_eq : 461 * 461 ^ k0 = 461 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
      have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
      have ha3_eq : p3 * p3 ^ k3 = p3 ^ a3 := by rw [← pow_succ', Nat.sub_add_cancel ha3_pos]
      rw [hn_eq]; dsimp only [m4, m3, m2, m1, m0]
      calc 315 * 461 * p1 * p3 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 * p4 ^ a4
          = 315 * (461 * 461 ^ k0) * (p1 * p1 ^ k1) * p2 ^ a2 * (p3 * p3 ^ k3) * p4 ^ a4 := by ring
        _ = 315 * 461 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [he_eq, ha1_eq, ha3_eq]
    have hΔ_le_U : Δ ≤ U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 * p4 ^ a4 := by
      have hn_eq_315 : n = 315 * (U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 * p4 ^ a4) := by
        rw [← hm4_eq]; dsimp only [m4, m3, m2, m1, m0, U0]; ring
      have hn_le : n ≤ 474 * (U0 * p2 ^ a2 * 461 ^ k0 * p1 ^ k1 * p3 ^ k3 * p4 ^ a4) := by
        rw [hn_eq_315]; exact Nat.mul_le_mul_right _ (by decide : 315 ≤ 474)
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hDel_lt hn_le))
    obtain ⟨T, hT, hs⟩ := hcov5 Δ h318 hΔ_le_U
    rw [hm4_eq] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box463P461H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 :=
  Erdos470Box463P461H1.h1_proof
