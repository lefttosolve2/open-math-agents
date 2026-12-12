import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #237403 by @AndrewRegnier on canonical main 22b1775664026d9b8c9d15f6f9f2939ad3216bf0,
-- blob 62dd21b38c5e14bee3d7e3a916ca627903df4de9;
-- reuses the audited zero-DFS pure-ℕ sigmaPE, merged interval-list coverage, certified divisor-list boost,
-- and symmetric multiplicative prime-power lifting framework from @bdolan02's checked cutoff-285/315/381 siblings.

/-!
# Box Closure for `[(3, 2, true), (5, 1, true), (7, 1, true), (373, 1, false)]` + 4 Primes ≥ 375 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2`:
`closes [(3, 2, true), (5, 1, true), (7, 1, true), (373, 1, false)] 375 4 (10 ^ 21)`.

## Proof structure (zero DFS / uniform `p₂`/`p₃` shift / 9-adic boundary / certified boost-list ladder)
1. **Exact 4-tail prime caps, ratio, and global exponent bound:**
   First admissible tail primes satisfy `379 ≤ p₁`, `383 ≤ p₂`, `389 ≤ p₃`, `397 ≤ p₄`, with
   prefix `3² · 5 · 7 = 315` (`σ(315) = 624`) and prefix ratio `(624/315) · (373/372) = 19396/9765`.
   Strict ordered abundance caps force `p₁ < 571` (`p₁ ∈ primes30`, the `30` primes in `[379, 569]`),
   `p₂ < 692`, `p₃ < 1228`, and `143 · Δ < n` (`Rmax = 2.00694719 < 287/143`). From `n < 10^21`,
   `p₄ < 150,727,686` and `(315 · 373 · 379 · 383 · 389 · 397) · 373³ ≥ 10^21`, so
   `(e₃₇₃ - 1) + (a₁ - 1) ≤ 2`, yielding `(e₃₇₃, a₁) ∈ {(1,1), (2,1), (1,2), (3,1), (2,2), (1,3)}`.
   Moreover `12 ∣ 624 ∣ σ(n)`, `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`.
2. **Certified 47-divisor subset `sub47 p₁` for all `30` primes `p₁ ∈ primes30`:**
   For each `p₁ ∈ primes30`, `sub47 p₁ = divs(315) · {1, 373, p₁} ∪ properDivs(315) · {373 · p₁}`
   is certified via exact merged interval lists to cover `[1140, S₀ - 1140]`, `[3, 306]`, and `[318, 685]`
   with `44,152,275 ≤ S₀` and `100 · d₁ ≤ 102 · S₀`. Every `t < 1140` with `t % 12 = 6` is either:
   - covered directly, or
   - `1062 ≤ t ≤ p₁ + 685` (specifically `(379, 1062)`, `(389, 1074)`, `(401, 1086)`), where
     `p₁ + 2 ≤ p₂ ≤ 691` gives `t - p₂ ∈ [371, 683] ⊆ [318, 685]`, closed uniformly via `insert p₂ T`, or
   - `t = 690` with `p₁ ∈ {379, 383}`: closed via `insert p₂ T` when `384 ≤ p₂ ≤ 687`, via `insert p₃ T`
     when `(p₁, p₂) = (379, 383)` and `p₃ ≤ 687`, and in the two boundary configurations
     (`p₁ = 379, p₂ = 383, p₃ ≥ 691` or `p₁ ∈ {379, 383}, p₂ = 691`) eliminated directly using `9 ∣ n`
     and `690 % 9 = 6 ⇒ 9 ∤ σ(n) ⇒ 3 ∤ σ(q^a)` for each tail prime power.
3. **Certified divisor-list boost (`boost_of_checkBoost`) & triple symmetric lift:**
   For each raised `(e₃₇₃, a₁) ∈ {(2,1), (1,2), (3,1), (2,2), (1,3)}`, `checkBoost` certifies an
   explicit duplicate-free list of proper divisors of `base = 315 · 373^eQ · p₁^a₁` disjoint from
   `sub47 p₁` whose sequential `insert_cover_sym` insertions preserve `[1140, S(A₀') - 1140]` and
   achieve `base ≤ 140 · S(A₀')` uniformly across all `30` primes. Lifting `A₀'` symmetrically over
   `p₂^a₂`, `p₃^a₃` (`S(A₂) ≥ 44,152,275 · 384 · 390 = 6.612 × 10¹² >> 150,727,686 · 1140`), and
   `p₄^a₄` gives `A₃ ⊆ n.properDivisors` covering `[1140, S(A₃) - 1140]` with `143 · Δ < n ≤ 140 · S(A₃)`,
   hence `Δ ≤ S(A₃) - 1140` unconditionally. Combining `1140 ≤ Δ` and `Δ < 1140` closes the box by
   complement pseudoperfectness.
-/

namespace Erdos470Cutoff375H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    have h1 : 1 ≤ sigmaPE p k := sigmaPE_pos p k
    have h2 : p ≤ p ^ (k + 1) := by
      cases p with
      | zero => simp
      | succ m => simpa using Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.succ_le_succ (Nat.zero_le k))
    simp only [sigmaPE]; omega

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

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

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 2: Exact 4-tail prime caps, `143 * Δ < n`, and sieve completeness -/

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallDivs.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv {p : ℕ} (hp : p.Prime) (hge : 24 ≤ p)
    (hdiv : hasSmallDiv p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 23 := by
    have : smallDivs.all (fun x => decide (2 ≤ x) && decide (x ≤ 23)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_379 {p : ℕ} (hp : p.Prime) (h : 375 ≤ p) : 379 ≤ p := by
  by_contra hlt
  have hle : p ≤ 378 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_383 {p : ℕ} (hp : p.Prime) (h : 381 ≤ p) : 383 ≤ p := by
  by_contra hlt
  have hle : p ≤ 382 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_389 {p : ℕ} (hp : p.Prime) (h : 385 ≤ p) : 389 ≤ p := by
  by_contra hlt
  have hle : p ≤ 388 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_397 {p : ℕ} (hp : p.Prime) (h : 391 ≤ p) : 397 ≤ p := by
  by_contra hlt
  have hle : p ≤ 396 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_577 {p : ℕ} (hp : p.Prime) (h : 573 ≤ p) : 577 ≤ p := by
  by_contra hlt
  have hle : p ≤ 576 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_587 {p : ℕ} (hp : p.Prime) (h : 579 ≤ p) : 587 ≤ p := by
  by_contra hlt
  have hle : p ≤ 586 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_593 {p : ℕ} (hp : p.Prime) (h : 589 ≤ p) : 593 ≤ p := by
  by_contra hlt
  have hle : p ≤ 592 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_691 {p : ℕ} (hp : p.Prime) (h : 688 ≤ p) : 691 ≤ p := by
  by_contra hlt
  have hle : p ≤ 690 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_701 {p : ℕ} (hp : p.Prime) (h : 692 ≤ p) : 701 ≤ p := by
  by_contra hlt
  have hle : p ≤ 700 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_709 {p : ℕ} (hp : p.Prime) (h : 703 ≤ p) : 709 ≤ p := by
  by_contra hlt
  have hle : p ≤ 708 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_719 {p : ℕ} (hp : p.Prime) (h : 711 ≤ p) : 719 ≤ p := by
  by_contra hlt
  have hle : p ≤ 718 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_727 {p : ℕ} (hp : p.Prime) (h : 721 ≤ p) : 727 ≤ p := by
  by_contra hlt
  have hle : p ≤ 726 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_733 {p : ℕ} (hp : p.Prime) (h : 729 ≤ p) : 733 ≤ p := by
  by_contra hlt
  have hle : p ≤ 732 := by omega
  interval_cases p <;> norm_num at hp

private def primes30 : List ℕ :=
  [379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569]

private lemma primes30_complete_aux :
    (List.range 196).all (fun i =>
      let p := 375 + i
      primes30.contains p || hasSmallDiv p) = true := by decide +kernel

private lemma mem_primes30_of_prime {p : ℕ} (hp : p.Prime) (hlo : 375 ≤ p) (hhi : p < 571) :
    p ∈ primes30 := by
  have hi : p - 375 ∈ List.range 196 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes30_complete_aux (p - 375) hi
  have heq : 375 + (p - 375) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact absurd hdiv (by intro hd; exact not_prime_of_hasSmallDiv hp (by omega) hd)

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 <
    (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 373 * b1 * b2 * b3 * b4) := by
  have hQ : sigmaPE 373 eQ * 372 < 373 ^ eQ * 373 :=
    sigmaPE_mul_sub_lt_of_le (b := 373) (by decide) le_rfl eQ
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have h4 : sigmaPE p4 a4 * (b4 - 1) < p4 ^ a4 * b4 :=
    sigmaPE_mul_sub_lt_of_le hb4 hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3) h4
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315
      = (624 * 315) * (((((sigmaPE 373 eQ * 372) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((373 ^ eQ * 373) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 373 * b1 * b2 * b3 * b4) := by ring

private lemma not_abundant_of_tail_ge {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 624 * 373 * b1 * b2 * b3 * b4 ≤
      2 * (372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315)
    (hAb : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    False := by
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4) hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4
  set n := 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) <
      (2 * n) * ((372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := by
    calc s * ((372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315)
        = s * (372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 := by ring
      _ < n * (624 * 373 * b1 * b2 * b3 * b4) := hlt
      _ ≤ n * (2 * (372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((372 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p1_lt_571 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 571 := by
  by_contra hge
  have hp2_577 : 577 ≤ p2 := prime_ge_577 hp2_p (by omega)
  have hp3_587 : 587 ≤ p3 := prime_ge_587 hp3_p (by omega)
  have hp4_593 : 593 ≤ p4 := prime_ge_593 hp4_p (by omega)
  exact not_abundant_of_tail_ge (b1 := 571) (b2 := 577) (b3 := 587) (b4 := 593)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) hp2_577 hp3_587 hp4_593 (by norm_num) hAb

private lemma p2_lt_692 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 379 ≤ p1) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 692 := by
  by_contra hge
  have hp2_701 : 701 ≤ p2 := prime_ge_701 hp2_p (by omega)
  have hp3_709 : 709 ≤ p3 := prime_ge_709 hp3_p (by omega)
  have hp4_719 : 719 ≤ p4 := prime_ge_719 hp4_p (by omega)
  exact not_abundant_of_tail_ge (b1 := 379) (b2 := 701) (b3 := 709) (b4 := 719)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2_701 hp3_709 hp4_719 (by norm_num) hAb

private lemma p3_lt_1228 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 379 ≤ p1) (hp2 : 383 ≤ p2) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p3 < 1228 := by
  by_contra hge
  exact not_abundant_of_tail_ge (b1 := 379) (b2 := 383) (b3 := 1228) (b4 := 1230)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 (by omega) (by omega) (by norm_num) hAb

private lemma sigma_mul_143_lt_287n {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 379 ≤ p1) (hp2 : 383 ≤ p2) (hp3 : 389 ≤ p3) (hp4 : 397 ≤ p4) :
    143 * (624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      287 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 379) (b2 := 383) (b3 := 389) (b4 := 397)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 hp3 hp4
  have hconst : 143 * (624 * 373 * 379 * 383 * 389 * 397) ≤
      287 * (372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315 := by norm_num
  set n := 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : (143 * s) * ((372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315) <
      (287 * n) * ((372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315) := by
    calc (143 * s) * ((372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315)
        = 143 * (s * (372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315) := by ring
      _ < 143 * (n * (624 * 373 * 379 * 383 * 389 * 397)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (143 * (624 * 373 * 379 * 383 * 389 * 397)) := by ring
      _ ≤ n * (287 * (372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (287 * n) * ((372 * (379 - 1) * (383 - 1) * (389 - 1) * (397 - 1)) * 315) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma exp2_cases {eQ a1 : ℕ} (heQ : 1 ≤ eQ) (ha1 : 1 ≤ a1)
    (hsum : (eQ - 1) + (a1 - 1) ≤ 2) :
    (eQ = 1 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 1) ∨ (eQ = 1 ∧ a1 = 2) ∨
    (eQ = 3 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 2) ∨ (eQ = 1 ∧ a1 = 3) := by
  by_cases h1 : eQ = 1
  · by_cases ha : a1 = 1
    · exact Or.inl ⟨h1, ha⟩
    · by_cases hb : a1 = 2
      · exact Or.inr (Or.inr (Or.inl ⟨h1, hb⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))))
  · by_cases h2 : eQ = 2
    · by_cases ha : a1 = 1
      · exact Or.inr (Or.inl ⟨h2, ha⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

/- ### Part 2b: 9-adic elimination of the `Δ = 690` boundary configurations -/

private lemma ge_two_of_mod3_eq_two {p a : ℕ} (ha : 1 ≤ a) (hp : p % 3 = 2)
    (hnd : ¬ 3 ∣ sigmaPE p a) : 2 ≤ a := by
  by_contra hlt
  have ha1 : a = 1 := by omega
  subst ha1
  apply hnd
  have hs : sigmaPE p 1 = 1 + p := by simp [sigmaPE]
  rw [hs]
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma pow_prod_ge_373 {p1 p2 p3 p4 k0 k1 k2 k3 k4 : ℕ}
    (hp1 : 373 ≤ p1) (hp2 : 373 ≤ p2) (hp3 : 373 ≤ p3) (hp4 : 373 ≤ p4) :
    373 ^ (k0 + k1 + k2 + k3 + k4) ≤
      373 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ k3 * p4 ^ k4 := by
  rw [pow_add, pow_add, pow_add, pow_add]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hp1 k1))
        (Nat.pow_le_pow_left hp2 k2))
      (Nat.pow_le_pow_left hp3 k3))
    (Nat.pow_le_pow_left hp4 k4)

private lemma caseA_no_div :
    (List.range 537).all (fun i =>
      let p3 := 691 + i
      decide ((13042857210240 * (p3 + 1) - 690) %
        (21442623450 * p3 - 13042857210240) ≠ 0)) = true := by decide +kernel

private lemma delta_690_boundary_false {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (heQ : 1 ≤ eQ) (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp3_lt : p3 < 1228)
    (hn_lt : 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hSig690 : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 690)
    (hcase : (p1 = 379 ∧ p2 = 383 ∧ 691 ≤ p3) ∨ ((p1 = 379 ∨ p1 = 383) ∧ p2 = 691)) :
    False := by
  have hAb : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    omega
  have hnot9 : ¬ 9 ∣ 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    intro h9
    rw [hSig690] at h9
    have h9n : 9 ∣ 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 315) _) _) _) _) _) 2
    have h9_690 : 9 ∣ 690 := (Nat.dvd_add_right h9n).mp h9
    exact absurd h9_690 (by decide)
  have h3_624 : 3 ∣ 624 := by decide
  have hnd1 : ¬ 3 ∣ sigmaPE p1 a1 := fun h => hnot9 (by
    have h9 : 3 * 3 ∣ 624 * sigmaPE p1 a1 := Nat.mul_dvd_mul h3_624 h
    have hfac : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        (624 * sigmaPE p1 a1) * (sigmaPE 373 eQ * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
    rw [hfac]; exact dvd_mul_of_dvd_left h9 _)
  have hnd2 : ¬ 3 ∣ sigmaPE p2 a2 := fun h => hnot9 (by
    have h9 : 3 * 3 ∣ 624 * sigmaPE p2 a2 := Nat.mul_dvd_mul h3_624 h
    have hfac : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        (624 * sigmaPE p2 a2) * (sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
    rw [hfac]; exact dvd_mul_of_dvd_left h9 _)
  have hnd3 : ¬ 3 ∣ sigmaPE p3 a3 := fun h => hnot9 (by
    have h9 : 3 * 3 ∣ 624 * sigmaPE p3 a3 := Nat.mul_dvd_mul h3_624 h
    have hfac : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        (624 * sigmaPE p3 a3) * (sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4) := by ring
    rw [hfac]; exact dvd_mul_of_dvd_left h9 _)
  have hnd4 : ¬ 3 ∣ sigmaPE p4 a4 := fun h => hnot9 (by
    have h9 : 3 * 3 ∣ 624 * sigmaPE p4 a4 := Nat.mul_dvd_mul h3_624 h
    have hfac : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
        (624 * sigmaPE p4 a4) * (sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
    rw [hfac]; exact dvd_mul_of_dvd_left h9 _)
  rcases hcase with ⟨rfl, rfl, hp3_691⟩ | ⟨hp1_or, rfl⟩
  · -- Case A: p1 = 379, p2 = 383, p3 ≥ 691
    have ha2_ge2 : 2 ≤ a2 := ge_two_of_mod3_eq_two ha2 (by decide) hnd2
    have hp4_701 : 701 ≤ p4 := prime_ge_701 hp4_p (by omega)
    have hexp_zero : (eQ - 1) + (a1 - 1) + (a2 - 2) + (a3 - 1) + (a4 - 1) = 0 := by
      by_contra hne
      have hge1 : 1 ≤ (eQ - 1) + (a1 - 1) + (a2 - 2) + (a3 - 1) + (a4 - 1) := by omega
      have h373_le : 373 ≤ 373 ^ (eQ - 1) * 379 ^ (a1 - 1) * 383 ^ (a2 - 2) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) :=
        le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 373) hge1)
          (pow_prod_ge_373 (by decide) (by decide) (by omega) (by omega))
      have hn_fac : 315 * 373 ^ eQ * 379 ^ a1 * 383 ^ a2 * p3 ^ a3 * p4 ^ a4 =
          (315 * 373 * 379 * 383 ^ 2 * p3 * p4) *
          (373 ^ (eQ - 1) * 379 ^ (a1 - 1) * 383 ^ (a2 - 2) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1)) := by
        have hq : 373 ^ eQ = 373 * 373 ^ (eQ - 1) := by conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
        have h1 : 379 ^ a1 = 379 * 379 ^ (a1 - 1) := by conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
        have h2 : 383 ^ a2 = 383 ^ 2 * 383 ^ (a2 - 2) := by
          conv_lhs => rw [show a2 = 2 + (a2 - 2) by omega, pow_add]
        have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ']
        have h4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ']
        rw [hq, h1, h2, h3, h4]; ring
      have hbase_le : 315 * 373 * 379 * 383 ^ 2 * 691 * 701 ≤ 315 * 373 * 379 * 383 ^ 2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hp3_691) hp4_701
      have hbig : (315 * 373 * 379 * 383 ^ 2 * 691 * 701) * 373 ≤
          315 * 373 ^ eQ * 379 ^ a1 * 383 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        rw [hn_fac]; exact Nat.mul_le_mul hbase_le h373_le
      have hlim : LIMIT ≤ (315 * 373 * 379 * 383 ^ 2 * 691 * 701) * 373 := by norm_num [LIMIT]
      omega
    have heQ1 : eQ = 1 := by omega
    have ha11 : a1 = 1 := by omega
    have ha22 : a2 = 2 := by omega
    have ha31 : a3 = 1 := by omega
    have ha41 : a4 = 1 := by omega
    subst heQ1; subst ha11; subst ha22; subst ha31; subst ha41
    have hS2 : 624 * sigmaPE 373 1 * sigmaPE 379 1 * sigmaPE 383 2 = 13042857210240 := by norm_num [sigmaPE]
    have hM2 : 2 * (315 * 373 ^ 1 * 379 ^ 1 * 383 ^ 2) = 13042857210240 + 21442623450 := by norm_num
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    have heq1 : 13042857210240 * (p3 + 1) * (p4 + 1) =
        (13042857210240 + 21442623450) * p3 * p4 + 690 := by
      have h1 : 624 * sigmaPE 373 1 * sigmaPE 379 1 * sigmaPE 383 2 * sigmaPE p3 1 * sigmaPE p4 1 =
          (624 * sigmaPE 373 1 * sigmaPE 379 1 * sigmaPE 383 2) * sigmaPE p3 1 * sigmaPE p4 1 := by ring
      have h2 : 2 * (315 * 373 ^ 1 * 379 ^ 1 * 383 ^ 2 * p3 ^ 1 * p4 ^ 1) =
          (2 * (315 * 373 ^ 1 * 379 ^ 1 * 383 ^ 2)) * p3 * p4 := by ring
      rw [h1, hS2, hs3, hs4, h2, hM2] at hSig690
      exact hSig690
    have hpos_d : 13042857210240 ≤ 21442623450 * p3 := by clear * - hp3_691; omega
    have heq2 : (21442623450 * p3 - 13042857210240) * p4 = 13042857210240 * (p3 + 1) - 690 := by
      have hsub : (21442623450 * p3 - 13042857210240) * p4 + 13042857210240 * p4 =
          21442623450 * p3 * p4 := by
        rw [← add_mul, Nat.sub_add_cancel hpos_d]
      have h690_le : 690 ≤ 13042857210240 * (p3 + 1) := by clear * - hp3_691; omega
      have hlin : (21442623450 * p3 - 13042857210240) * p4 + 690 = 13042857210240 * (p3 + 1) := by
        have hstep : 13042857210240 * (p3 + 1) + 13042857210240 * p3 * p4 + 13042857210240 * p4 =
            13042857210240 * p3 * p4 + (21442623450 * p3 - 13042857210240) * p4 + 13042857210240 * p4 + 690 := by
          calc 13042857210240 * (p3 + 1) + 13042857210240 * p3 * p4 + 13042857210240 * p4
              = 13042857210240 * (p3 + 1) * (p4 + 1) := by ring
            _ = (13042857210240 + 21442623450) * p3 * p4 + 690 := heq1
            _ = 13042857210240 * p3 * p4 + 21442623450 * p3 * p4 + 690 := by ring
            _ = 13042857210240 * p3 * p4 +
                  ((21442623450 * p3 - 13042857210240) * p4 + 13042857210240 * p4) + 690 := by rw [← hsub]
            _ = 13042857210240 * p3 * p4 + (21442623450 * p3 - 13042857210240) * p4 +
                  13042857210240 * p4 + 690 := by ring
        clear * - hstep; omega
      clear * - hlin h690_le; omega
    have hmod0 : (13042857210240 * (p3 + 1) - 690) % (21442623450 * p3 - 13042857210240) = 0 := by
      rw [← heq2, Nat.mul_mod_right]
    have hi : p3 - 691 ∈ List.range 537 := List.mem_range.mpr (by clear * - hp3_691 hp3_lt; omega)
    have hck := of_decide_eq_true (List.all_eq_true.mp caseA_no_div (p3 - 691) hi)
    have heqp : 691 + (p3 - 691) = p3 := by clear * - hp3_691; omega
    rw [heqp] at hck
    exact hck hmod0
  · -- Case B: (p1 = 379 ∨ p1 = 383) ∧ p2 = 691
    have hp1_379 : 379 ≤ p1 := by rcases hp1_or with rfl | rfl <;> decide
    have hp3_701 : 701 ≤ p3 := prime_ge_701 hp3_p (by omega)
    have hp4_709 : 709 ≤ p4 := prime_ge_709 hp4_p (by omega)
    have hexp_le1 : (eQ - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ (eQ - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) := by omega
      have h373_sq : 373 ^ 2 ≤ 373 ^ (eQ - 1) * p1 ^ (a1 - 1) * 691 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1) :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 373) hge2)
          (pow_prod_ge_373 (by omega) (by decide) (by omega) (by omega))
      have hn_fac : 315 * 373 ^ eQ * p1 ^ a1 * 691 ^ a2 * p3 ^ a3 * p4 ^ a4 =
          (315 * 373 * p1 * 691 * p3 * p4) *
          (373 ^ (eQ - 1) * p1 ^ (a1 - 1) * 691 ^ (a2 - 1) * p3 ^ (a3 - 1) * p4 ^ (a4 - 1)) := by
        have hq : 373 ^ eQ = 373 * 373 ^ (eQ - 1) := by conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
        have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
        have h2 : 691 ^ a2 = 691 * 691 ^ (a2 - 1) := by conv_lhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ']
        have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ']
        have h4 : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by conv_lhs => rw [show a4 = (a4 - 1) + 1 by omega, pow_succ']
        rw [hq, h1, h2, h3, h4]; ring
      have hbase_le : 315 * 373 * 379 * 691 * 701 * 709 ≤ 315 * 373 * p1 * 691 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 691 (Nat.mul_le_mul_left (315 * 373) hp1_379))
          hp3_701) hp4_709
      have hbig : (315 * 373 * 379 * 691 * 701 * 709) * 373 ^ 2 ≤
          315 * 373 ^ eQ * p1 ^ a1 * 691 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        rw [hn_fac]; exact Nat.mul_le_mul hbase_le h373_sq
      have hlim : LIMIT ≤ (315 * 373 * 379 * 691 * 701 * 709) * 373 ^ 2 := by norm_num [LIMIT]
      omega
    rcases hp1_or with rfl | rfl
    · -- Subcase B2: p1 = 379, p2 = 691
      have hp3_le710 : p3 ≤ 710 := by
        by_contra hgt
        have hp3_719 : 719 ≤ p3 := prime_ge_719 hp3_p (by omega)
        exact not_abundant_of_tail_ge (b1 := 379) (b2 := 691) (b3 := 719) (b4 := 721)
          (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl hp3_719 (by omega) (by norm_num) hAb
      have hp3_cases : p3 = 701 ∨ p3 = 709 := by
        interval_cases p3 <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hp3_p
      rcases hp3_cases with rfl | rfl
      · have ha3_ge2 : 2 ≤ a3 := ge_two_of_mod3_eq_two ha3 (by decide) hnd3
        have heQ1 : eQ = 1 := by omega
        have ha11 : a1 = 1 := by omega
        have ha21 : a2 = 1 := by omega
        have ha32 : a3 = 2 := by omega
        have ha41 : a4 = 1 := by omega
        subst heQ1; subst ha11; subst ha21; subst ha32; subst ha41
        have hp4_le728 : p4 ≤ 728 := by
          by_contra hgt
          have hp4_733 : 733 ≤ p4 := prime_ge_733 hp4_p (by omega)
          exact not_abundant_of_tail_ge (b1 := 379) (b2 := 691) (b3 := 701) (b4 := 733)
            (by decide) (by decide) (by decide) (by decide)
            le_rfl le_rfl le_rfl hp4_733 (by norm_num) hAb
        have hp4_cases : p4 = 709 ∨ p4 = 719 ∨ p4 = 727 := by
          interval_cases p4 <;>
            first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | norm_num at hp4_p
        rcases hp4_cases with rfl | rfl | rfl
        · norm_num [sigmaPE] at hSig690
        · have : 2 ≤ 1 := ge_two_of_mod3_eq_two le_rfl (by decide) hnd4
          omega
        · norm_num [sigmaPE] at hSig690
      · have hp4_719 : 719 ≤ p4 := prime_ge_719 hp4_p (by omega)
        have hp4_le720 : p4 ≤ 720 := by
          by_contra hgt
          have hp4_727 : 727 ≤ p4 := prime_ge_727 hp4_p (by omega)
          exact not_abundant_of_tail_ge (b1 := 379) (b2 := 691) (b3 := 709) (b4 := 727)
            (by decide) (by decide) (by decide) (by decide)
            le_rfl le_rfl le_rfl hp4_727 (by norm_num) hAb
        have hp4_eq : p4 = 719 := by
          interval_cases p4 <;> first | rfl | norm_num at hp4_p
        subst hp4_eq
        have ha4_ge2 : 2 ≤ a4 := ge_two_of_mod3_eq_two ha4 (by decide) hnd4
        have heQ1 : eQ = 1 := by omega
        have ha11 : a1 = 1 := by omega
        have ha21 : a2 = 1 := by omega
        have ha31 : a3 = 1 := by omega
        have ha42 : a4 = 2 := by omega
        subst heQ1; subst ha11; subst ha21; subst ha31; subst ha42
        norm_num [sigmaPE] at hSig690
    · -- Subcase B1: p1 = 383, p2 = 691
      have hp3_le702 : p3 ≤ 702 := by
        by_contra hgt
        have hp3_709 : 709 ≤ p3 := prime_ge_709 hp3_p (by omega)
        exact not_abundant_of_tail_ge (b1 := 383) (b2 := 691) (b3 := 709) (b4 := 711)
          (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl hp3_709 (by omega) (by norm_num) hAb
      have hp3_eq : p3 = 701 := by
        interval_cases p3 <;> first | rfl | norm_num at hp3_p
      subst hp3_eq
      have ha1_ge2 : 2 ≤ a1 := ge_two_of_mod3_eq_two ha1 (by decide) hnd1
      have ha3_ge2 : 2 ≤ a3 := ge_two_of_mod3_eq_two ha3 (by decide) hnd3
      omega

/- ### Part 3: Verified merged interval-list subset-sum & boost-list certifier for `sub47 p1` -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkStepList (L S : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x + 2 * L ≤ S + 1) && checkStepList L (S + x) xs

private def checkBoost (L base : ℕ) (L0 ex : List ℕ) : Bool :=
  let S0 := L0.sum
  nodupBool ex &&
  ex.all (fun x => !(L0.contains x) && decide (base % x = 0) && decide (x < base)) &&
  checkStepList L S0 ex &&
  decide (base ≤ 140 * (S0 + ex.sum))

private def divs315 : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def divs315Prop : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def sub47 (p1 : ℕ) : List ℕ :=
  (divs315 ++ (divs315.flatMap fun d => [d * 373, d * p1]) ++
    divs315Prop.map (· * (373 * p1))).reverse

private def extra21 (p1 : ℕ) : List ℕ :=
  [315 * 373 * 373, 1 * 373 * 373 * p1]

private def extra12 (p1 : ℕ) : List ℕ :=
  [105 * p1 * p1, 315 * 373 * p1, 1 * 373 * p1 * p1]

private def extra31 (p1 : ℕ) : List ℕ :=
  [315 * 373 * 373, 1 * 373 * 373 * p1, 315 * 373 * p1,
   3 * 373 * 373 * p1, 5 * 373 * 373 * p1, 9 * 373 * 373 * p1,
   15 * 373 * 373 * p1, 35 * 373 * 373 * p1, 63 * 373 * 373 * p1,
   105 * 373 * 373 * p1, 105 * 373 * 373 * 373, 315 * 373 * 373 * 373,
   1 * 373 * 373 * 373 * p1]

private def extra22 (p1 : ℕ) : List ℕ :=
  [315 * 373 * 373, 315 * p1 * p1, 1 * 373 * p1 * p1,
   3 * 373 * 373 * p1, 5 * 373 * 373 * p1, 7 * 373 * p1 * p1,
   15 * 373 * 373 * p1, 21 * 373 * p1 * p1, 45 * 373 * p1 * p1,
   63 * 373 * p1 * p1, 105 * 373 * p1 * p1, 105 * 373 * 373 * p1,
   315 * 373 * p1 * p1, 1 * 373 * 373 * p1 * p1]

private def extra13 (p1 : ℕ) : List ℕ :=
  [105 * p1 * p1, 315 * 373 * p1, 1 * 373 * p1 * p1,
   1 * p1 * p1 * p1, 3 * 373 * p1 * p1, 5 * 373 * p1 * p1,
   7 * p1 * p1 * p1, 15 * 373 * p1 * p1, 21 * p1 * p1 * p1,
   45 * p1 * p1 * p1, 63 * p1 * p1 * p1, 105 * p1 * p1 * p1,
   105 * 373 * p1 * p1, 315 * p1 * p1 * p1, 1 * 373 * p1 * p1 * p1]

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub47 p1
  let S := L.sum
  let d1 := 315 * 373 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (100 * d1 ≤ 102 * S) &&
  decide (44152275 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1140) && decide (S - 1140 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (306 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 318) && decide (685 ≤ iv.2)) &&
  (List.range 95).all (fun k =>
    let t := 6 + 12 * k
    (decide (t = 690) && (decide (p1 = 379) || decide (p1 = 383))) ||
    (decide (1062 ≤ t) && decide (t ≤ p1 + 685)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2))) &&
  (checkBoost 1140 (315 * 373 ^ 2 * p1) L (extra21 p1) &&
   checkBoost 1140 (315 * 373 * p1 ^ 2) L (extra12 p1) &&
   checkBoost 1140 (315 * 373 ^ 3 * p1) L (extra31 p1) &&
   checkBoost 1140 (315 * 373 ^ 2 * p1 ^ 2) L (extra22 p1) &&
   checkBoost 1140 (315 * 373 * p1 ^ 3) L (extra13 p1))

private lemma all30_ok : primes30.all checkP1 = true := by decide +kernel

/- ### Part 4: Certified boost-list insertion, symmetric prime-power lifting & complement pseudoperfectness -/

private lemma insert_cover_sym {A : Finset ℕ} {L x : ℕ}
    (hx : x ∉ A)
    (hstep : x + 2 * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ (∑ d ∈ insert x A, d) - L → ∃ T ⊆ insert x A, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  rw [Finset.sum_insert hx] at ht2
  by_cases hlow : t ≤ (∑ d ∈ A, d) - L
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x A), hs⟩
  · have ht_ge : x + L ≤ t := by omega
    have hrem_lo : L ≤ t - x := by omega
    have hrem_hi : t - x ≤ (∑ d ∈ A, d) - L := by omega
    obtain ⟨T, hT, hs⟩ := hcov (t - x) hrem_lo hrem_hi
    have hnx : x ∉ T := fun h => hx (hT h)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private lemma insertList_cover_sym {L base : ℕ} :
    ∀ (ex : List ℕ) (A : Finset ℕ),
      ex.Nodup →
      (∀ x ∈ ex, x ∉ A ∧ x ∣ base ∧ x < base) →
      checkStepList L (∑ d ∈ A, d) ex = true →
      (∀ d ∈ A, d ∣ base ∧ d < base) →
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) →
      ∃ A' : Finset ℕ,
        (∀ d ∈ A', d ∣ base ∧ d < base) ∧
        ∑ d ∈ A', d = (∑ d ∈ A, d) + ex.sum ∧
        (∀ t, L ≤ t → t ≤ (∑ d ∈ A', d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t)
  | [], A, _, _, _, hA_div, hA_cov =>
    ⟨A, hA_div, by simp, hA_cov⟩
  | x :: xs, A, hnd, hex, hstep, hA_div, hA_cov => by
    obtain ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
    obtain ⟨hx_notA, hx_dvd, hx_lt⟩ := hex x (List.mem_cons_self ..)
    simp only [checkStepList, Bool.and_eq_true] at hstep
    have hstep_x : x + 2 * L ≤ (∑ d ∈ A, d) + 1 := of_decide_eq_true hstep.1
    have hcov1 := insert_cover_sym hx_notA hstep_x hA_cov
    have hsum1 : ∑ d ∈ insert x A, d = (∑ d ∈ A, d) + x := by
      rw [Finset.sum_insert hx_notA]; ring
    have hstep_xs : checkStepList L (∑ d ∈ insert x A, d) xs = true := by
      rw [hsum1]; exact hstep.2
    have hA1_div : ∀ d ∈ insert x A, d ∣ base ∧ d < base := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | h0
      · exact ⟨hx_dvd, hx_lt⟩
      · exact hA_div d h0
    have hxs_prop : ∀ y ∈ xs, y ∉ insert x A ∧ y ∣ base ∧ y < base := by
      intro y hy
      obtain ⟨hy_notA, hy_dvd, hy_lt⟩ := hex y (List.mem_cons_of_mem _ hy)
      refine ⟨?_, hy_dvd, hy_lt⟩
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | h0
      · exact hx_not_xs hy
      · exact hy_notA h0
    obtain ⟨A', hA'_div, hA'_sum, hA'_cov⟩ :=
      insertList_cover_sym xs (insert x A) hnd_xs hxs_prop hstep_xs hA1_div hcov1
    refine ⟨A', hA'_div, ?_, hA'_cov⟩
    rw [hA'_sum, hsum1, List.sum_cons]; ring

private lemma boost_of_checkBoost {L base : ℕ} {L0 ex : List ℕ}
    (hnd0 : L0.Nodup)
    (hA0_div : ∀ d ∈ L0.toFinset, d ∣ base ∧ d < base)
    (hA0_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ L0.toFinset, d) - L → ∃ T ⊆ L0.toFinset, ∑ d ∈ T, d = t)
    (hck : checkBoost L base L0 ex = true) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ base ∧ d < base) ∧
      L0.sum ≤ ∑ d ∈ A', d ∧
      base ≤ 140 * (∑ d ∈ A', d) ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A', d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t) := by
  dsimp only [checkBoost] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd_ex_b, hall_ex⟩, hstep_ex⟩, hratio_b⟩
  have hsum0 : ∑ d ∈ L0.toFinset, d = L0.sum := by rw [List.sum_toFinset _ hnd0]; simp
  have hex_prop : ∀ x ∈ ex, x ∉ L0.toFinset ∧ x ∣ base ∧ x < base := by
    intro x hx
    have hp := List.all_eq_true.mp hall_ex x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    refine ⟨?_, Nat.dvd_of_mod_eq_zero (of_decide_eq_true hp.1.2), of_decide_eq_true hp.2⟩
    intro hmem
    have : L0.contains x = true := List.contains_iff_mem.mpr (List.mem_toFinset.mp hmem)
    rw [this] at hp; cases hp.1.1
  have hstep' : checkStepList L (∑ d ∈ L0.toFinset, d) ex = true := by rw [hsum0]; exact hstep_ex
  obtain ⟨A', hA'_div, hA'_sum, hA'_cov⟩ :=
    insertList_cover_sym ex L0.toFinset (nodup_of_nodupBool hnd_ex_b) hex_prop hstep' hA0_div hA0_cov
  rw [hsum0] at hA'_sum
  refine ⟨A', hA'_div, by rw [hA'_sum]; omega, ?_, hA'_cov⟩
  rw [hA'_sum]; exact of_decide_eq_true hratio_b

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 5: Main Theorem `h2_proof` -/

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 2), (5, 1), (7, 1), (373, eQ)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨pQ', eQ⟩, xs4, hQ, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases hQ with ⟨_, rfl, heQ_lo, _⟩
  change 1 ≤ eQ at heQ_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he5; subst he7
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_375, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq : n = 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 *
          (sigmaPE 373 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 373) eQ
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    have h5 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp1_379 : 379 ≤ p1 := prime_ge_379 hp1_p hp1_375
  have hp2_383 : 383 ≤ p2 := prime_ge_383 hp2_p (by omega)
  have hp3_389 : 389 ≤ p3 := prime_ge_389 hp3_p (by omega)
  have hp4_397 : 397 ≤ p4 := prime_ge_397 hp4_p (by omega)
  have hAb_raw : 2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 571 := p1_lt_571 hp2_p hp3_p hp4_p hp12 hp23 hp34 hAb_raw
  have hp2_lt : p2 < 692 := p2_lt_692 hp1_379 hp2_p hp3_p hp4_p hp23 hp34 hAb_raw
  have hp3_lt : p3 < 1228 := p3_lt_1228 hp1_379 hp2_383 hp34 hAb_raw
  have hp1_mem : p1 ∈ primes30 := mem_primes30_of_prime hp1_p hp1_375 hp1_lt
  -- Bound p4 < 150727686 and (eQ - 1) + (a1 - 1) ≤ 2 from n < 10^21
  have hQ_le_pow : 373 ≤ 373 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 373) heQ_lo
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hp4_lt : p4 < 150727686 := by
    by_contra hge
    have h1 : 315 * 373 * 379 * 383 * 389 * 150727686 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hQ_le_pow)
        (le_trans hp1_379 hp1_le_pow)) (le_trans hp2_383 hp2_le_pow)) (le_trans hp3_389 hp3_le_pow))
        (le_trans (by omega : 150727686 ≤ p4) hp4_le_pow)
    have hlim : LIMIT ≤ 315 * 373 * 379 * 383 * 389 * 150727686 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hexp_sum : (eQ - 1) + (a1 - 1) ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (eQ - 1) + (a1 - 1) := by omega
    have hpow_ge : 373 ^ ((eQ - 1) + (a1 - 1)) ≤ 373 ^ (eQ - 1) * p1 ^ (a1 - 1) := by
      rw [pow_add]
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega : 373 ≤ p1) _)
    have h373_cu : 373 ^ 3 ≤ 373 ^ (eQ - 1) * p1 ^ (a1 - 1) :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 373) hge3) hpow_ge
    have hbase_le : 315 * 373 * 379 * 383 * 389 * 397 ≤
        315 * 373 * p1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (315 * 373)) hp1_379)
        (le_trans hp2_383 hp2_le_pow)) (le_trans hp3_389 hp3_le_pow)) (le_trans hp4_397 hp4_le_pow)
    have hn_fac : n = (315 * 373 * p1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (373 ^ (eQ - 1) * p1 ^ (a1 - 1)) := by
      have hq : 373 ^ eQ = 373 * 373 ^ (eQ - 1) := by
        conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
      have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
        conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
      rw [hn_eq, hq, h1]; ring
    have hn_ge : (315 * 373 * 379 * 383 * 389 * 397) * 373 ^ 3 ≤ n := by
      rw [hn_fac]; exact Nat.mul_le_mul hbase_le h373_cu
    have hlim : LIMIT ≤ (315 * 373 * 379 * 383 * 389 * 397) * 373 ^ 3 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Modular congruence Δ % 12 = 6 and uniform upper bound 143 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 373))).mul
        (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have h143_Del : 143 * Δ < n := by
    have h := sigma_mul_143_lt_287n (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4) hp1_379 hp2_383 hp3_389 hp4_397
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub47 p1 from all30_ok
  have hck := List.all_eq_true.mp all30_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub47 p1
  set S0 := L0.sum
  set d1 := 315 * 373 * p1
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hratio_b⟩, hS0_b⟩, hmain_iv⟩, hlow_iv⟩, hshift_iv⟩, hsmall_all⟩,
    ⟨⟨⟨⟨hck21, hck12⟩, hck31⟩, hck22⟩, hck13⟩⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair.1), of_decide_eq_true hpair.2⟩
  have hratio : 100 * d1 ≤ 102 * S0 := of_decide_eq_true hratio_b
  have hS0_ge : 44152275 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 1140 ≤ t → t ≤ (∑ d ∈ A0, d) - 1140 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1140 := of_decide_eq_true hcond.1
    have hhi : S0 - 1140 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ 315 * 373 ^ eQ * p1 ^ a1 := by
    have hQ_eq : 373 ^ eQ = 373 * 373 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by clear * - heQ_lo; omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by clear * - ha1_pos; omega, pow_succ']
    refine ⟨373 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ 315 * 373 ^ eQ * p1 ^ a1 :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 373) eQ
      have h2 := pow_pos hp1_p.pos a1
      positivity) hd1_dvd_base
  have hA0_div_base : ∀ d ∈ A0, d ∣ 315 * 373 ^ eQ * p1 ^ a1 ∧ d < 315 * 373 ^ eQ * p1 ^ a1 := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := hA0_div d hd
    exact ⟨dvd_trans hdv hd1_dvd_base, lt_of_lt_of_le hlt hd1_le_base⟩
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div_base d hd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_dvd _) _) _
    · rw [hn_eq]
      have h2 : 315 * 373 ^ eQ * p1 ^ a1 ≤ 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        le_trans (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3)))
          (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4))
      exact lt_of_lt_of_le hd_lt h2
  have hndvd_base : ∀ {q : ℕ}, q.Prime → 379 < q → q ≠ p1 → ¬ q ∣ 315 * 373 ^ eQ * p1 ^ a1 := by
    intro q hq hq_gt hq_ne hd
    rcases hq.dvd_mul.mp hd with h1 | hp1d
    · rcases hq.dvd_mul.mp h1 with h315 | h373
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h373); omega
    · exact hq_ne ((Nat.prime_dvd_prime_iff_eq hq hp1_p).mp (hq.dvd_of_dvd_pow hp1d))
  -- Main case split: Δ ≥ 1140 (certified boost-list + triple symmetric lift) vs Δ < 1140 (sub47 + p2/p3 shift + boundary)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1140 ≤ Δ
    · set base := 315 * 373 ^ eQ * p1 ^ a1
      have hboost : ∃ A0' : Finset ℕ,
          (∀ d ∈ A0', d ∣ base ∧ d < base) ∧
          44152275 ≤ ∑ d ∈ A0', d ∧
          base ≤ 140 * (∑ d ∈ A0', d) ∧
          (∀ t, 1140 ≤ t → t ≤ (∑ d ∈ A0', d) - 1140 → ∃ T ⊆ A0', ∑ d ∈ T, d = t) := by
        rcases exp2_cases heQ_lo ha1_pos hexp_sum with
          ⟨heQ1, ha11⟩ | ⟨heQ2, ha11⟩ | ⟨heQ1, ha12⟩ | ⟨heQ3, ha11⟩ | ⟨heQ2, ha12⟩ | ⟨heQ1, ha13⟩
        · refine ⟨A0, hA0_div_base, by rw [hA0_sum]; exact hS0_ge, ?_, hA0_cov_main⟩
          have hbeq : base = d1 := by dsimp only [base, d1]; rw [heQ1, ha11]; ring
          rw [hbeq, hA0_sum]; clear * - hratio; omega
        · have hbeq : base = 315 * 373 ^ 2 * p1 := by dsimp only [base]; rw [heQ2, ha11]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck21
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 373 * p1 ^ 2 := by dsimp only [base]; rw [heQ1, ha12]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck12
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 373 ^ 3 * p1 := by dsimp only [base]; rw [heQ3, ha11]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck31
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 373 ^ 2 * p1 ^ 2 := by dsimp only [base]; rw [heQ2, ha12]
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck22
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 373 * p1 ^ 3 := by dsimp only [base]; rw [heQ1, ha13]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck13
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
      obtain ⟨A0', hA0'_div, hS0'_ge, hbase_le, hA0'_cov⟩ := hboost
      have hA0'_ndvd2 : ∀ d ∈ A0', ¬ p2 ∣ d := fun d hd h =>
        hndvd_base hp2_p (by clear * - hp2_383; omega) (by clear * - hp12; omega) (dvd_trans h (hA0'_div d hd).1)
      have hA0'_ndvd3 : ∀ d ∈ A0', ¬ p3 ∣ d := fun d hd h =>
        hndvd_base hp3_p (by clear * - hp3_389; omega) (by clear * - hp12 hp23; omega) (dvd_trans h (hA0'_div d hd).1)
      have hA0'_ndvd4 : ∀ d ∈ A0', ¬ p4 ∣ d := fun d hd h =>
        hndvd_base hp4_p (by clear * - hp4_397; omega) (by clear * - hp12 hp23 hp34; omega) (dvd_trans h (hA0'_div d hd).1)
      -- Lift A0' over p2^a2, p3^a3, p4^a4
      have hstep2 : 2 * 1140 + p2 * 1140 ≤ (∑ d ∈ A0', d) + 1 := by
        clear * - hp2_lt hS0'_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_383; omega) hA0'_ndvd2 hstep2 hA0'_cov a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hA0'_ndvd3 x hx hxd
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hndvd_A1_p4 : ∀ d ∈ A1, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hA0'_ndvd4 x hx hxd
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 44152275 * 384 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum]
        have hsig2 : 384 ≤ sigmaPE p2 a2 := le_trans (by clear * - hp2_383; omega) (sigmaPE_ge_add_one ha2_pos)
        exact Nat.mul_le_mul hS0'_ge hsig2
      have hstep3 : 2 * 1140 + p3 * 1140 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_389; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hyd | hp3d
        · exact hndvd_A1_p4 y hy hyd
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS2_ge : 44152275 * 384 * 390 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]
        have hsig3 : 390 ≤ sigmaPE p3 a3 := le_trans (by clear * - hp3_389; omega) (sigmaPE_ge_add_one ha3_pos)
        exact Nat.mul_le_mul hS1_ge hsig3
      have hstep4 : 2 * 1140 + p4 * 1140 ≤ (∑ d ∈ A2, d) + 1 := by
        clear * - hp4_lt hS2_ge; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_397; omega) hndvd_A2_p4 hstep4
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a4
      have hA3_sub_n : A3 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨z, hz, m, hm, rfl⟩ := hA3_el d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el z hz
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0'_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk))
            (Nat.pow_dvd_pow p4 hm)
        · rw [hn_eq]
          have h1 : x * p2 ^ j < base * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
              (Nat.mul_le_mul_left base (Nat.pow_le_pow_right hp2_p.pos hj))
          have h2 : x * p2 ^ j * p3 ^ k < base * p2 ^ a2 * p3 ^ a3 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp4_p.pos m))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hm))
      have hS3_eq : ∑ d ∈ A3, d = (∑ d ∈ A0', d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [hA3_sum, hA2_sum, hA1_sum]
      have hS3_ge : 44152275 ≤ ∑ d ∈ A3, d := by
        rw [hA3_sum]
        have h1 : 44152275 ≤ ∑ d ∈ A2, d := by clear * - hS2_ge; omega
        exact le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 a4))
      have hn_le : n ≤ 140 * (∑ d ∈ A3, d) := by
        rw [hn_eq, hS3_eq]
        calc base * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
            ≤ (140 * (∑ d ∈ A0', d)) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbase_le))
          _ = 140 * ((∑ d ∈ A0', d) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ 140 * ((∑ d ∈ A0', d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
              Nat.mul_le_mul_left 140
                (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3))
                  (sigmaPE_ge_pow p4 a4))
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE p4 a4 - 1140 := by
        rw [← hA3_sum]; clear * - h143_Del hn_le hS3_ge; omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · -- Small Δ < 1140 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 95 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      have hq_shift : ∀ (q lo hi : ℕ), q.Prime → 379 < q → q ≠ p1 → q ∈ n.properDivisors →
          q ≤ Δ → lo ≤ Δ - q → Δ - q ≤ hi →
          (ivs0.any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2)) = true) →
          ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
        intro q lo hi hq_p hq_gt hq_ne hq_prop hq_le hrem_lo hrem_hi hiv_any
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hiv_any
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ lo := of_decide_eq_true hcond.1
        have hhi : hi ≤ iv.2 := of_decide_eq_true hcond.2
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - q) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hq_notMem : q ∉ T := fun hmem =>
          hndvd_base hq_p hq_gt hq_ne (dvd_trans (dvd_refl q) (hA0_div_base q (hT hmem)).1)
        refine ⟨insert q T, Finset.insert_subset hq_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hq_notMem, hs]
        clear * - hq_le; omega
      have hp2_prop : p2 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _) _
        · rw [hn_eq]
          have hpre : 1 < 315 * 373 ^ eQ * p1 ^ a1 := by
            have hq := pow_pos (by decide : 0 < 373) eQ
            have hp := pow_pos hp1_p.pos a1
            have h3 : 315 * 1 * 1 ≤ 315 * 373 ^ eQ * p1 ^ a1 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 315 hq) hp
            clear * - h3; omega
          have ha : 1 * p2 < (315 * 373 ^ eQ * p1 ^ a1) * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp2_p.pos)
              (Nat.mul_le_mul_left _ hp2_le_pow)
          have htail : 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 ≤
              315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
              (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4))
          exact lt_of_lt_of_le (by simpa using ha) htail
      have hp3_prop : p3 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _) _
        · rw [hn_eq]
          have hpre : 1 < 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 := by
            have hq := pow_pos (by decide : 0 < 373) eQ
            have hp1_pos := pow_pos hp1_p.pos a1
            have hp2_pos := pow_pos hp2_p.pos a2
            have h3 : 315 * 1 * 1 * 1 ≤ 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hq) hp1_pos) hp2_pos
            clear * - h3; omega
          have ha : 1 * p3 < (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp3_p.pos)
              (Nat.mul_le_mul_left _ hp3_le_pow)
          have htail : 315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤
              315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4)
          exact lt_of_lt_of_le (by simpa using ha) htail
      rcases Bool.or_eq_true_iff.mp hck_k with hshift_case | hcov_direct
      · rcases Bool.or_eq_true_iff.mp hshift_case with hlow_gap | hhi_gap
        · rw [Bool.and_eq_true, Bool.or_eq_true] at hlow_gap
          have hDel_eq : Δ = 690 := of_decide_eq_true hlow_gap.1
          have hp1_or : p1 = 379 ∨ p1 = 383 :=
            hlow_gap.2.imp of_decide_eq_true of_decide_eq_true
          by_cases hp2_mid : 384 ≤ p2 ∧ p2 ≤ 687
          · exact hq_shift p2 3 306 hp2_p (by clear * - hp2_383; omega) (by clear * - hp12; omega) hp2_prop
              (by clear * - hDel_eq hp2_mid; omega)
              (by clear * - hDel_eq hp2_mid; omega)
              (by clear * - hDel_eq hp2_mid; omega)
              hlow_iv
          · by_cases hp2_691 : p2 = 691
            · exfalso
              have hSig690 : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
                  2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 690 := by
                rw [← hn_eq, ← hsig_eq]; dsimp only [Δ] at hDel_eq; clear * - hAb_div hDel_eq; omega
              exact delta_690_boundary_false heQ_lo ha1_pos ha2_pos ha3_pos ha4_pos
                hp3_p hp4_p hp23 hp34 hp3_lt (by rw [← hn_eq]; exact hn_lt) hSig690
                (Or.inr ⟨hp1_or, hp2_691⟩)
            · have hp2_383_eq : p2 = 383 := by
                by_contra hne
                have hge384 : 384 ≤ p2 := by clear * - hp2_383 hne; omega
                have hgt687 : 688 ≤ p2 := by clear * - hp2_mid hge384; omega
                have hge691 : 691 ≤ p2 := prime_ge_691 hp2_p hgt687
                clear * - hp2_lt hge691 hp2_691; omega
              have hp1_379_eq : p1 = 379 := by
                rcases hp1_or with h | h
                · exact h
                · clear * - hp12 hp2_383_eq h; omega
              by_cases hp3_le687 : p3 ≤ 687
              · exact hq_shift p3 3 306 hp3_p (by clear * - hp3_389; omega) (by clear * - hp12 hp23; omega) hp3_prop
                  (by clear * - hDel_eq hp3_le687; omega)
                  (by clear * - hDel_eq hp3_le687; omega)
                  (by clear * - hDel_eq hp3_389; omega)
                  hlow_iv
              · exfalso
                have hp3_691 : 691 ≤ p3 := prime_ge_691 hp3_p (by clear * - hp3_le687; omega)
                have hSig690 : 624 * sigmaPE 373 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
                    2 * (315 * 373 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 690 := by
                  rw [← hn_eq, ← hsig_eq]; dsimp only [Δ] at hDel_eq; clear * - hAb_div hDel_eq; omega
                exact delta_690_boundary_false heQ_lo ha1_pos ha2_pos ha3_pos ha4_pos
                  hp3_p hp4_p hp23 hp34 hp3_lt (by rw [← hn_eq]; exact hn_lt) hSig690
                  (Or.inl ⟨hp1_379_eq, hp2_383_eq, hp3_691⟩)
        · rw [Bool.and_eq_true] at hhi_gap
          have hDel_lo : 1062 ≤ Δ := of_decide_eq_true hhi_gap.1
          have hDel_hi : Δ ≤ p1 + 685 := of_decide_eq_true hhi_gap.2
          exact hq_shift p2 318 685 hp2_p (by clear * - hp2_383; omega) (by clear * - hp12; omega) hp2_prop
            (by clear * - hDel_lo hp2_lt; omega)
            (by clear * - hDel_lo hp2_lt; omega)
            (by clear * - hDel_hi hp12; omega)
            hshift_iv
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff375H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  Erdos470Cutoff375H2.h2_proof
