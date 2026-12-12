import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main da5ae3526968841b473df86eb083fc3fa60c1684,
-- blob c8bfccfd9d1e6bacb82810a3b1d49840f8c78357;
-- reuses the audited zero-DFS pure-ℕ sigmaPE, merged interval-list coverage, certified divisor-list boost,
-- and symmetric multiplicative prime-power lifting framework from @bdolan02's checked cutoff-349/351/361/381 siblings.

/-!
# Box Closure for `[(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)]` + 4 Primes ≥ 319 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3`:
`closes [(3, 2, true), (5, 1, true), (7, 1, true), (317, 1, false)] 319 4 (10 ^ 21)`.

## Proof structure (zero DFS / zero small-gap shifts / certified boost-list ladder)
1. **Exact 4-tail prime caps, ratio, and global exponent bound:**
   First admissible tail primes satisfy `331 ≤ p₁`, `337 ≤ p₂`, `347 ≤ p₃`, `349 ≤ p₄`, with
   prefix `3² · 5 · 7 = 315` (`σ(315) = 624`) and prefix ratio `(624/315) · (317/316) = 16484/8295`.
   Strict ordered abundance caps (via `not_abundant_of_tail_ge`) force `p₁ < 625` (`p₁ ∈ primes48`,
   the `48` primes in `[331, 619]`), `p₂ < 887`, `p₃ < 4851`, and `93 · Δ < n`
   (`Rmax = 2.01071469 < 187/93`). From `n < 10^21`, `p₄ < 258,727,633` and
   `(315 · 317 · 331 · 337 · 347 · 349) · 317³ ≥ 10^21`, so `(e₃₁₇ - 1) + (a₁ - 1) ≤ 2`, yielding
   `(e₃₁₇, a₁) ∈ {(1,1), (2,1), (1,2), (3,1), (2,2), (1,3)}`. Moreover `Δ % 12 = 6`.
2. **Gap-free certified 47-divisor subset `sub47 p₁` for all `48` primes `p₁ ∈ primes48`:**
   Because `Q = 317` bridges `[3, 306]` and `{315, 316}`, `sub47 p₁` (`L = 316`, `32,827,419 ≤ S₀`,
   `100 · d₁ ≤ 102 · S₀`) covers BOTH `[316, S₀ - 316]` AND `[3, 306]` uniformly across all `48` primes
   (`all48_ok`). Every `Δ < 316` with `Δ % 12 = 6` automatically satisfies `3 ≤ Δ ≤ 306`, closing directly
   inside `sub47 p₁` with zero prime shifts and zero modular casework.
3. **Certified divisor-list boost (`boost_of_checkBoost`) & triple symmetric lift (`316 ≤ Δ`):**
   For all `5` raised pairs `(e₃₁₇, a₁)`, `checkBoost` certifies duplicate-free proper divisor boosts
   (`4/5/15/16/17` divisors disjoint from `sub47 p₁`) achieving `base ≤ 90 · S(A₀')` uniformly across
   all `48` primes; three symmetric lifts (`p₂^a₂`, `p₃^a₃`, `p₄^a₄`, with
   `S(A₂) ≥ 32,827,419 · 338 · 348 = 3.861 × 10¹² >> 258,727,633 · 316`) yield `A₃ ⊆ n.properDivisors`
   covering `[316, S(A₃) - 316]` with `93 · Δ < n ≤ 90 · S(A₃)` and `Δ ≤ S(A₃) - 316`, contradicting
   `n.Weird` by complement.
-/

namespace Erdos470Cutoff319H3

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

/- ### Part 2: Exact 4-tail prime caps, `93 * Δ < n`, and sieve completeness -/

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

private lemma prime_ge_331 {p : ℕ} (hp : p.Prime) (h : 319 ≤ p) : 331 ≤ p := by
  by_contra hlt; have hle : p ≤ 330 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_337 {p : ℕ} (hp : p.Prime) (h : 333 ≤ p) : 337 ≤ p := by
  by_contra hlt; have hle : p ≤ 336 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_347 {p : ℕ} (hp : p.Prime) (h : 339 ≤ p) : 347 ≤ p := by
  by_contra hlt; have hle : p ≤ 346 := by omega
  interval_cases p <;> norm_num at hp

private def primes48 : List ℕ :=
  [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
   571, 577, 587, 593, 599, 601, 607, 613, 617, 619]

private lemma primes48_complete_aux :
    (List.range 306).all (fun i =>
      let p := 319 + i
      primes48.contains p || hasSmallDiv p) = true := by decide +kernel

private lemma mem_primes48_of_prime {p : ℕ} (hp : p.Prime) (hlo : 319 ≤ p) (hhi : p < 625) :
    p ∈ primes48 := by
  have hi : p - 319 ∈ List.range 306 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes48_complete_aux (p - 319) hi
  have heq : 319 + (p - 319) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact absurd hdiv (by intro hd; exact not_prime_of_hasSmallDiv hp (by omega) hd)

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 <
    (315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 317 * b1 * b2 * b3 * b4) := by
  have hQ : sigmaPE 317 eQ * 316 < 317 ^ eQ * 317 :=
    sigmaPE_mul_sub_lt_of_le (b := 317) (by decide) le_rfl eQ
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
  calc (624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315
      = (624 * 315) * (((((sigmaPE 317 eQ * 316) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((317 ^ eQ * 317) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 317 * b1 * b2 * b3 * b4) := by ring

private lemma not_abundant_of_tail_ge {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 624 * 317 * b1 * b2 * b3 * b4 ≤
      2 * (316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315)
    (hAb : 2 * (315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    False := by
  have hlt := tail_ratio_bound hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
  set n := 315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) <
      (2 * n) * ((316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := by
    calc s * ((316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315)
        = s * (316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 := by ring
      _ < n * (624 * 317 * b1 * b2 * b3 * b4) := hlt
      _ ≤ n * (2 * (316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((316 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_93_lt_187n {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 331 ≤ p1) (hp2 : 337 ≤ p2) (hp3 : 347 ≤ p3) (hp4 : 349 ≤ p4) :
    93 * (624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      187 * (315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 331) (b2 := 337) (b3 := 347) (b4 := 349)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 hp3 hp4
  have hconst : 93 * (624 * 317 * 331 * 337 * 347 * 349) ≤
      187 * (316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315 := by norm_num
  set n := 315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : (93 * s) * ((316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315) <
      (187 * n) * ((316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315) := by
    calc (93 * s) * ((316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315)
        = 93 * (s * (316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315) := by ring
      _ < 93 * (n * (624 * 317 * 331 * 337 * 347 * 349)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (93 * (624 * 317 * 331 * 337 * 347 * 349)) := by ring
      _ ≤ n * (187 * (316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (187 * n) * ((316 * (331 - 1) * (337 - 1) * (347 - 1) * (349 - 1)) * 315) := by ring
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
  decide (base ≤ 90 * (S0 + ex.sum))

private def divs315 : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def divs315Prop : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def sub47 (p1 : ℕ) : List ℕ :=
  (divs315 ++ (divs315.flatMap fun d => [d * 317, d * p1]) ++
    divs315Prop.map (· * (317 * p1))).reverse

private def extra21 (p1 : ℕ) : List ℕ :=
  [315 * 317 * 317, 1 * 317 * 317 * p1, 315 * 317 * p1, 3 * 317 * 317 * p1]

private def extra12 (p1 : ℕ) : List ℕ :=
  [105 * p1 * p1, 315 * 317 * p1, 1 * 317 * p1 * p1, 315 * p1 * p1, 3 * 317 * p1 * p1]

private def extra31 (p1 : ℕ) : List ℕ :=
  [1 * 317 * 317 * 317, 1 * 317 * 317 * p1, 3 * 317 * 317 * 317,
   3 * 317 * 317 * p1, 7 * 317 * 317 * p1, 9 * 317 * 317 * p1,
   21 * 317 * 317 * p1, 35 * 317 * 317 * p1, 63 * 317 * 317 * p1,
   105 * 317 * 317 * p1, 105 * 317 * 317 * 317, 315 * 317 * 317 * 317,
   1 * 317 * 317 * 317 * p1, 315 * 317 * 317 * p1, 3 * 317 * 317 * 317 * p1]

private def extra22 (p1 : ℕ) : List ℕ :=
  [105 * p1 * p1, 1 * 317 * 317 * p1, 1 * 317 * p1 * p1,
   3 * 317 * 317 * p1, 3 * 317 * p1 * p1, 5 * 317 * p1 * p1,
   9 * 317 * p1 * p1, 15 * 317 * p1 * p1, 35 * 317 * p1 * p1,
   63 * 317 * p1 * p1, 105 * 317 * p1 * p1, 105 * 317 * 317 * p1,
   315 * 317 * 317 * p1, 1 * 317 * 317 * p1 * p1, 315 * 317 * p1 * p1,
   3 * 317 * 317 * p1 * p1]

private def extra13 (p1 : ℕ) : List ℕ :=
  [105 * p1 * p1, 315 * 317 * p1, 1 * 317 * p1 * p1,
   1 * p1 * p1 * p1, 3 * 317 * p1 * p1, 7 * 317 * p1 * p1,
   7 * p1 * p1 * p1, 21 * 317 * p1 * p1, 21 * p1 * p1 * p1,
   45 * p1 * p1 * p1, 63 * p1 * p1 * p1, 105 * p1 * p1 * p1,
   105 * 317 * p1 * p1, 315 * 317 * p1 * p1, 1 * 317 * p1 * p1 * p1,
   315 * p1 * p1 * p1, 3 * 317 * p1 * p1 * p1]

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub47 p1
  let S := L.sum
  let d1 := 315 * 317 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (100 * d1 ≤ 102 * S) &&
  decide (32827419 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 316) && decide (S - 316 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (306 ≤ iv.2)) &&
  (checkBoost 316 (315 * 317 ^ 2 * p1) L (extra21 p1) &&
   checkBoost 316 (315 * 317 * p1 ^ 2) L (extra12 p1) &&
   checkBoost 316 (315 * 317 ^ 3 * p1) L (extra31 p1) &&
   checkBoost 316 (315 * 317 ^ 2 * p1 ^ 2) L (extra22 p1) &&
   checkBoost 316 (315 * 317 * p1 ^ 3) L (extra13 p1))

private lemma all48_ok : primes48.all checkP1 = true := by decide +kernel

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
      base ≤ 90 * (∑ d ∈ A', d) ∧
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

/- ### Part 5: Main Theorem `h3_proof` -/

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 2), (5, 1), (7, 1), (317, eQ)]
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
  rcases hys with ⟨hp1_319, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq : n = 315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 *
          (sigmaPE 317 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 317) eQ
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
  have hp1_331 : 331 ≤ p1 := prime_ge_331 hp1_p hp1_319
  have hp2_337 : 337 ≤ p2 := prime_ge_337 hp2_p (by omega)
  have hp3_347 : 347 ≤ p3 := prime_ge_347 hp3_p (by omega)
  have hp4_349 : 349 ≤ p4 := by omega
  have hAb_raw : 2 * (315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 317 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 625 := by
    by_contra hge
    exact not_abundant_of_tail_ge (b1 := 625) (b2 := 627) (b3 := 629) (b4 := 631)
      (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by norm_num) hAb_raw
  have hp2_lt : p2 < 887 := by
    by_contra hge
    exact not_abundant_of_tail_ge (b1 := 331) (b2 := 887) (b3 := 889) (b4 := 891)
      (by decide) (by decide) (by decide) (by decide)
      hp1_331 (by omega) (by omega) (by omega) (by norm_num) hAb_raw
  have hp3_lt : p3 < 4851 := by
    by_contra hge
    exact not_abundant_of_tail_ge (b1 := 331) (b2 := 337) (b3 := 4851) (b4 := 4853)
      (by decide) (by decide) (by decide) (by decide)
      hp1_331 hp2_337 (by omega) (by omega) (by norm_num) hAb_raw
  have hp1_mem : p1 ∈ primes48 := mem_primes48_of_prime hp1_p hp1_319 hp1_lt
  -- Bound p4 < 258727633 and (eQ - 1) + (a1 - 1) ≤ 2 from n < 10^21
  have hQ_le_pow : 317 ≤ 317 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 317) heQ_lo
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hp4_lt : p4 < 258727633 := by
    by_contra hge
    have h1 : 315 * 317 * 331 * 337 * 347 * 258727633 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hQ_le_pow)
        (le_trans hp1_331 hp1_le_pow)) (le_trans hp2_337 hp2_le_pow)) (le_trans hp3_347 hp3_le_pow))
        (le_trans (by omega : 258727633 ≤ p4) hp4_le_pow)
    have hlim : LIMIT ≤ 315 * 317 * 331 * 337 * 347 * 258727633 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hexp_sum : (eQ - 1) + (a1 - 1) ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (eQ - 1) + (a1 - 1) := by omega
    have hpow_ge : 317 ^ ((eQ - 1) + (a1 - 1)) ≤ 317 ^ (eQ - 1) * p1 ^ (a1 - 1) := by
      rw [pow_add]
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega : 317 ≤ p1) _)
    have h317_cu : 317 ^ 3 ≤ 317 ^ (eQ - 1) * p1 ^ (a1 - 1) :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 317) hge3) hpow_ge
    have hbase_le : 315 * 317 * 331 * 337 * 347 * 349 ≤
        315 * 317 * p1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (315 * 317)) hp1_331)
        (le_trans hp2_337 hp2_le_pow)) (le_trans hp3_347 hp3_le_pow)) (le_trans hp4_349 hp4_le_pow)
    have hn_fac : n = (315 * 317 * p1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (317 ^ (eQ - 1) * p1 ^ (a1 - 1)) := by
      have hq : 317 ^ eQ = 317 * 317 ^ (eQ - 1) := by
        conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
      have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
        conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
      rw [hn_eq, hq, h1]; ring
    have hn_ge : (315 * 317 * 331 * 337 * 347 * 349) * 317 ^ 3 ≤ n := by
      rw [hn_fac]; exact Nat.mul_le_mul hbase_le h317_cu
    have hlim : LIMIT ≤ (315 * 317 * 331 * 337 * 347 * 349) * 317 ^ 3 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Modular congruence Δ % 12 = 6 and uniform upper bound 93 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 317))).mul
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
  have h93_Del : 93 * Δ < n := by
    have h := sigma_mul_93_lt_187n (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4) hp1_331 hp2_337 hp3_347 hp4_349
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub47 p1 from all48_ok
  have hck := List.all_eq_true.mp all48_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub47 p1
  set S0 := L0.sum
  set d1 := 315 * 317 * p1
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hratio_b⟩, hS0_b⟩, hmain_iv⟩, hlow_iv⟩,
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
  have hS0_ge : 32827419 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 316 ≤ t → t ≤ (∑ d ∈ A0, d) - 316 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 316 := of_decide_eq_true hcond.1
    have hhi : S0 - 316 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ 315 * 317 ^ eQ * p1 ^ a1 := by
    have hQ_eq : 317 ^ eQ = 317 * 317 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by clear * - heQ_lo; omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by clear * - ha1_pos; omega, pow_succ']
    refine ⟨317 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ 315 * 317 ^ eQ * p1 ^ a1 :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 317) eQ
      have h2 := pow_pos hp1_p.pos a1
      positivity) hd1_dvd_base
  have hA0_div_base : ∀ d ∈ A0, d ∣ 315 * 317 ^ eQ * p1 ^ a1 ∧ d < 315 * 317 ^ eQ * p1 ^ a1 := by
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
      have h2 : 315 * 317 ^ eQ * p1 ^ a1 ≤ 315 * 317 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        le_trans (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3)))
          (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4))
      exact lt_of_lt_of_le hd_lt h2
  have hndvd_base : ∀ {q : ℕ}, q.Prime → 331 < q → q ≠ p1 → ¬ q ∣ 315 * 317 ^ eQ * p1 ^ a1 := by
    intro q hq hq_gt hq_ne hd
    rcases hq.dvd_mul.mp hd with h1 | hp1d
    · rcases hq.dvd_mul.mp h1 with h315 | h317
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h317); omega
    · exact hq_ne ((Nat.prime_dvd_prime_iff_eq hq hp1_p).mp (hq.dvd_of_dvd_pow hp1d))
  -- Main case split: Δ ≥ 316 (certified boost-list + triple symmetric lift) vs Δ < 316 (direct in [3, 306])
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 316 ≤ Δ
    · set base := 315 * 317 ^ eQ * p1 ^ a1
      have hboost : ∃ A0' : Finset ℕ,
          (∀ d ∈ A0', d ∣ base ∧ d < base) ∧
          32827419 ≤ ∑ d ∈ A0', d ∧
          base ≤ 90 * (∑ d ∈ A0', d) ∧
          (∀ t, 316 ≤ t → t ≤ (∑ d ∈ A0', d) - 316 → ∃ T ⊆ A0', ∑ d ∈ T, d = t) := by
        rcases exp2_cases heQ_lo ha1_pos hexp_sum with
          ⟨heQ1, ha11⟩ | ⟨heQ2, ha11⟩ | ⟨heQ1, ha12⟩ | ⟨heQ3, ha11⟩ | ⟨heQ2, ha12⟩ | ⟨heQ1, ha13⟩
        · refine ⟨A0, hA0_div_base, by rw [hA0_sum]; exact hS0_ge, ?_, hA0_cov_main⟩
          have hbeq : base = d1 := by dsimp only [base, d1]; rw [heQ1, ha11]; ring
          rw [hbeq, hA0_sum]; clear * - hratio; omega
        · have hbeq : base = 315 * 317 ^ 2 * p1 := by dsimp only [base]; rw [heQ2, ha11]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck21
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 317 * p1 ^ 2 := by dsimp only [base]; rw [heQ1, ha12]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck12
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 317 ^ 3 * p1 := by dsimp only [base]; rw [heQ3, ha11]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck31
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 317 ^ 2 * p1 ^ 2 := by dsimp only [base]; rw [heQ2, ha12]
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck22
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
        · have hbeq : base = 315 * 317 * p1 ^ 3 := by dsimp only [base]; rw [heQ1, ha13]; ring
          obtain ⟨A', h1, h2, h3, h4⟩ := boost_of_checkBoost hnd (by rw [← hbeq]; exact hA0_div_base) hA0_cov_main hck13
          exact ⟨A', by rw [hbeq]; exact h1, le_trans hS0_ge h2, by rw [hbeq]; exact h3, h4⟩
      obtain ⟨A0', hA0'_div, hS0'_ge, hbase_le, hA0'_cov⟩ := hboost
      have hA0'_ndvd2 : ∀ d ∈ A0', ¬ p2 ∣ d := fun d hd h =>
        hndvd_base hp2_p (by clear * - hp2_337; omega) (by clear * - hp12; omega) (dvd_trans h (hA0'_div d hd).1)
      have hA0'_ndvd3 : ∀ d ∈ A0', ¬ p3 ∣ d := fun d hd h =>
        hndvd_base hp3_p (by clear * - hp3_347; omega) (by clear * - hp12 hp23; omega) (dvd_trans h (hA0'_div d hd).1)
      have hA0'_ndvd4 : ∀ d ∈ A0', ¬ p4 ∣ d := fun d hd h =>
        hndvd_base hp4_p (by clear * - hp4_349; omega) (by clear * - hp12 hp23 hp34; omega) (dvd_trans h (hA0'_div d hd).1)
      -- Lift A0' over p2^a2, p3^a3, p4^a4
      have hstep2 : 2 * 316 + p2 * 316 ≤ (∑ d ∈ A0', d) + 1 := by
        clear * - hp2_lt hS0'_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_337; omega) hA0'_ndvd2 hstep2 hA0'_cov a2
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
      have hS1_ge : 32827419 * 338 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum]
        have hsig2 : 338 ≤ sigmaPE p2 a2 := le_trans (by clear * - hp2_337; omega) (sigmaPE_ge_add_one ha2_pos)
        exact Nat.mul_le_mul hS0'_ge hsig2
      have hstep3 : 2 * 316 + p3 * 316 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_347; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hyd | hp3d
        · exact hndvd_A1_p4 y hy hyd
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS2_ge : 32827419 * 338 * 348 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]
        have hsig3 : 348 ≤ sigmaPE p3 a3 := le_trans (by clear * - hp3_347; omega) (sigmaPE_ge_add_one ha3_pos)
        exact Nat.mul_le_mul hS1_ge hsig3
      have hstep4 : 2 * 316 + p4 * 316 ≤ (∑ d ∈ A2, d) + 1 := by
        clear * - hp4_lt hS2_ge; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_349; omega) hndvd_A2_p4 hstep4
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
      have hS3_ge : 32827419 ≤ ∑ d ∈ A3, d := by
        rw [hA3_sum]
        have h1 : 32827419 ≤ ∑ d ∈ A2, d := by clear * - hS2_ge; omega
        exact le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 a4))
      have hn_le : n ≤ 90 * (∑ d ∈ A3, d) := by
        rw [hn_eq, hS3_eq]
        calc base * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
            ≤ (90 * (∑ d ∈ A0', d)) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbase_le))
          _ = 90 * ((∑ d ∈ A0', d) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ 90 * ((∑ d ∈ A0', d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :=
              Nat.mul_le_mul_left 90
                (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3))
                  (sigmaPE_ge_pow p4 a4))
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE p4 a4 - 316 := by
        rw [← hA3_sum]; clear * - h93_Del hn_le hS3_ge; omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · -- Small Δ < 316 with Δ % 12 = 6 ⇒ 3 ≤ Δ ≤ 306, covered directly in sub47 p1
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hlow_iv
      rw [Bool.and_eq_true] at hcond
      have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
      have hhi : 306 ≤ iv.2 := of_decide_eq_true hcond.2
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (by clear * - hlo hDel_mod12; omega)
        (by clear * - hhi hDel_big hDel_mod12; omega)
      exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff319H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 :=
  Erdos470Cutoff319H3.h3_proof
