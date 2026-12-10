import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction on canonical main d4a24721240c1c06e3e8a545d31daa1126caa411
-- (blob 81540a220c89bb4d320e10244a7271982789c83a);
-- adapts Math Neon 3's certified interval-coverage, p2-shift, and symmetric prime-power lifting framework.

/-!
# Box Closure for `[(3, 2, true), (5, 1, true), (7, 1, true), (463, 1, false)]` + 4 Primes ≥ 465 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2`:
`closes [(3, 2, true), (5, 1, true), (7, 1, true), (463, 1, false)] 465 4 (10 ^ 21)`.

## Proof structure (zero DFS / zero linear sweep / zero extra divisor boost)
1. **Exact prime-tail and exponent bounds:**
   With `3^2 · 5 · 7 = 315` (`σ(315) = 13 · 6 · 8 = 624`), cutoff `465` forces first admissible tail
   primes `467 ≤ p₁`, `479 ≤ p₂`, `487 ≤ p₃`, `491 ≤ p₄`. Prefix ratio `(624/315)·(463/462) = 48152/24255`
   forces strict ordered caps `p₁ < 538` (`p₁ ∈ primes9`, the `9` primes in `[467, 523]`, certified via
   `smallDivs23`), `p₂ < 569`, `p₃ < 630`, `p₄ < 895`, and `540 · Δ < n` (`Δ = σ(n) - 2n`). From
   `n < 10^21`, `(e463, a₁) ∈ {(1, 1), (2, 1), (1, 2)}`, so `dBase ≤ 523 · d₁`. Moreover `12 ∣ 624 ∣ σ(n)`,
   `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`.
2. **Certified 47-divisor subset `sub47 p₁` for all `9` primes `p₁ ∈ primes9`:**
   For each `p₁ ∈ primes9`, `sub47 p₁ = divs(315) · {1, 463, p₁} ∪ properDivs(315) · {463 · p₁}`
   is certified by exact merged interval lists (`≤ 21` intervals per step) to satisfy:
   - `Nodup`, every `d ∈ sub47 p₁` is a proper divisor of `d₁ = 315 · 463 · p₁`,
   - `67,393,233 ≤ S₀` and `1000 · d₁ ≤ 1012 · S₀` (hence `dBase ≤ 530 · S₀` uniformly without inserts!),
   - `[1304, S₀ - 1304]` is covered,
   - every `t < 1304` with `t % 12 = 6` is covered except `(467, 774)` (where `[3, 306]` is covered so
     `774 - p₂ ∈ [206, 295]` lifts via `insert p₂ T`) and four upper boundary pairs
     `(467, 1242), (479, 1254), (491, 1266), (503, 1278)` (each satisfying `1242 ≤ t ≤ p₁ + 775` and
     covering `[318, 773]` so `t - p₂ ∈ [674, 773]` lifts via `insert p₂ T`).
3. **Three symmetric prime-power lifts (`p₂^a₂`, `p₃^a₃`, `p₄^a₄`):**
   Lifting `A₀` directly over `p₂^a₂`, `p₃^a₃`, and `p₄^a₄` yields `A₃ ⊆ n.properDivisors` covering
   `[1304, S(A₃) - 1304]` with `n ≤ 530 · S(A₃)`. Combined with `540 · Δ < n` and `67,393,233 ≤ S(A₃)`,
   this forces `Δ ≤ S(A₃) - 1304` unconditionally, contradicting `n.Weird` by complement.
-/

namespace Erdos470Cutoff465P463H2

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




/- ### Part 2: Exact tail prime caps, `540 * Δ < n`, and prime sieve -/

private def smallDivs23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def hasSmallDiv23 (n : ℕ) : Bool :=
  smallDivs23.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv23 {p : ℕ} (hp : p.Prime) (hgt : 23 < p)
    (hdiv : hasSmallDiv23 p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 23 := by
    have : smallDivs23.all (fun x => decide (2 ≤ x) && decide (x ≤ 23)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_467 {p : ℕ} (hp : p.Prime) (h : 465 ≤ p) : 467 ≤ p := by
  by_contra hlt
  have hall : (List.range 2).all (fun i => hasSmallDiv23 (465 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 465) (List.mem_range.mpr (by omega))
  rw [show 465 + (p - 465) = p by omega] at hi
  exact not_prime_of_hasSmallDiv23 hp (by omega) hi

private lemma prime_ge_479 {p : ℕ} (hp : p.Prime) (h : 469 ≤ p) : 479 ≤ p := by
  by_contra hlt
  have hall : (List.range 10).all (fun i => hasSmallDiv23 (469 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 469) (List.mem_range.mpr (by omega))
  rw [show 469 + (p - 469) = p by omega] at hi
  exact not_prime_of_hasSmallDiv23 hp (by omega) hi

private lemma prime_ge_487 {p : ℕ} (hp : p.Prime) (h : 481 ≤ p) : 487 ≤ p := by
  by_contra hlt
  have hall : (List.range 6).all (fun i => hasSmallDiv23 (481 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 481) (List.mem_range.mpr (by omega))
  rw [show 481 + (p - 481) = p by omega] at hi
  exact not_prime_of_hasSmallDiv23 hp (by omega) hi

private lemma prime_ge_491 {p : ℕ} (hp : p.Prime) (h : 489 ≤ p) : 491 ≤ p := by
  by_contra hlt
  have hall : (List.range 2).all (fun i => hasSmallDiv23 (489 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 489) (List.mem_range.mpr (by omega))
  rw [show 489 + (p - 489) = p by omega] at hi
  exact not_prime_of_hasSmallDiv23 hp (by omega) hi

private def primes9 : List ℕ :=
  [467, 479, 487, 491, 499, 503, 509, 521, 523]

private lemma primes9_complete_aux :
    (List.range 71).all (fun i =>
      let p := 467 + i
      primes9.contains p || hasSmallDiv23 p) = true := by decide +kernel

private lemma mem_primes9_of_prime {p : ℕ} (hp : p.Prime) (hlo : 467 ≤ p) (hhi : p < 538) :
    p ∈ primes9 := by
  have hi : p - 467 ∈ List.range 71 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes9_complete_aux (p - 467) hi
  have heq : 467 + (p - 467) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv23 hp (by omega) hdiv)

private lemma prime_463 : Nat.Prime 463 := by decide +kernel

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (462 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315 <
    (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 463 * b1 * b2 * b3 * b4) := by
  have hQ : sigmaPE 463 eQ * 462 < 463 ^ eQ * 463 :=
    sigmaPE_mul_sub_lt_of_le (b := 463) (by decide) le_rfl eQ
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
  calc (624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (462 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 315
      = (624 * 315) * (((((sigmaPE 463 eQ * 462) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((463 ^ eQ * 463) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 463 * b1 * b2 * b3 * b4) := by ring

private lemma p1_lt_538 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 538 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 538) (b2 := 540) (b3 := 542) (b4 := 544)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have hconst : 624 * 463 * 538 * 540 * 542 * 544 ≤
      2 * (462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315 := by norm_num
  set n := 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315) <
      (2 * n) * ((462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315) := by
    calc s * ((462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315)
        = s * (462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315 := by ring
      _ < n * (624 * 463 * 538 * 540 * 542 * 544) := hlt
      _ ≤ n * (2 * (462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((462 * (538 - 1) * (540 - 1) * (542 - 1) * (544 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_569 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 467 ≤ p1) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 569 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 467) (b2 := 569) (b3 := 571) (b4 := 573)
    (by decide) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega) (by omega)
  have hconst : 624 * 463 * 467 * 569 * 571 * 573 ≤
      2 * (462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315 := by norm_num
  set n := 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315) <
      (2 * n) * ((462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315) := by
    calc s * ((462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315)
        = s * (462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315 := by ring
      _ < n * (624 * 463 * 467 * 569 * 571 * 573) := hlt
      _ ≤ n * (2 * (462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((462 * (467 - 1) * (569 - 1) * (571 - 1) * (573 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_630 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 467 ≤ p1) (hp2 : 479 ≤ p2) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p3 < 630 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 467) (b2 := 479) (b3 := 630) (b4 := 632)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 (by omega) (by omega)
  have hconst : 624 * 463 * 467 * 479 * 630 * 632 ≤
      2 * (462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315 := by norm_num
  set n := 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315) <
      (2 * n) * ((462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315) := by
    calc s * ((462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315)
        = s * (462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315 := by ring
      _ < n * (624 * 463 * 467 * 479 * 630 * 632) := hlt
      _ ≤ n * (2 * (462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((462 * (467 - 1) * (479 - 1) * (630 - 1) * (632 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p4_lt_895 {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 467 ≤ p1) (hp2 : 479 ≤ p2) (hp3 : 487 ≤ p3)
    (hAb : 2 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p4 < 895 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
    (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
    (b1 := 467) (b2 := 479) (b3 := 487) (b4 := 895)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 hp3 (by omega)
  have hconst : 624 * 463 * 467 * 479 * 487 * 895 ≤
      2 * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315 := by norm_num
  set n := 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : s * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315) <
      (2 * n) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315) := by
    calc s * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315)
        = s * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315 := by ring
      _ < n * (624 * 463 * 467 * 479 * 487 * 895) := hlt
      _ ≤ n * (2 * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (895 - 1)) * 315) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_540_lt_1081n {eQ p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 467 ≤ p1) (hp2 : 479 ≤ p2) (hp3 : 487 ≤ p3) (hp4 : 491 ≤ p4) :
    540 * (624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      1081 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hlt := tail_ratio_bound (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
    (b1 := 467) (b2 := 479) (b3 := 487) (b4 := 491)
    (by decide) (by decide) (by decide) (by decide)
    hp1 hp2 hp3 hp4
  have hconst : 540 * (624 * 463 * 467 * 479 * 487 * 491) ≤
      1081 * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315 := by norm_num
  set n := 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hfin : (540 * s) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315) <
      (1081 * n) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315) := by
    calc (540 * s) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315)
        = 540 * (s * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315) := by ring
      _ < 540 * (n * (624 * 463 * 467 * 479 * 487 * 491)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (540 * (624 * 463 * 467 * 479 * 487 * 491)) := by ring
      _ ≤ n * (1081 * (462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315) := Nat.mul_le_mul_left _ hconst
      _ = (1081 * n) * ((462 * (467 - 1) * (479 - 1) * (487 - 1) * (491 - 1)) * 315) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

/- ### Part 3: Verified merged interval-list subset-sum certifier for `sub63 p1` -/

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




private def divs315 : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def divs315Prop : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def sub47 (p1 : ℕ) : List ℕ :=
  (divs315 ++ (divs315.flatMap fun d => [d * 463, d * p1]) ++
    divs315Prop.map (· * (463 * p1))).reverse

private def bdryHi : List (ℕ × ℕ) :=
  [(467, 1242), (479, 1254), (491, 1266), (503, 1278)]

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub47 p1
  let S := L.sum
  let d1 := 315 * 463 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (1000 * d1 ≤ 1012 * S) &&
  decide (67393233 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1304) && decide (S - 1304 ≤ iv.2)) &&
  (if p1 == 467 then
    ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (306 ≤ iv.2))
   else true) &&
  (if bdryHi.any (fun e => e.1 == p1) then
    ivs.any (fun iv => decide (iv.1 ≤ 318) && decide (773 ≤ iv.2))
   else true) &&
  (List.range 109).all (fun k =>
    let t := 6 + 12 * k
    (p1 == 467 && t == 774) ||
    bdryHi.contains (p1, t) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all9_ok : primes9.all checkP1 = true := by decide +kernel

private lemma bdryHi_bounds {p1 Δ : ℕ} (h : (p1, Δ) ∈ bdryHi) :
    1242 ≤ Δ ∧ Δ ≤ p1 + 775 ∧ bdryHi.any (fun e => e.1 == p1) = true := by
  have hall : bdryHi.all (fun e =>
      decide (1242 ≤ e.2) && decide (e.2 ≤ e.1 + 775) &&
      bdryHi.any (fun f => f.1 == e.1)) = true := by decide
  have hx := List.all_eq_true.mp hall (p1, Δ) h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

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
          have hdisjT : Disjoint T1 T2' :=
            Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · -- High band: p * (Sk - L) + (S - L) < t ≤ S + p * Sk - L
          -- Since 2 * L + p * L ≤ S + 1, we have p * Sk + L ≤ t, so t - p * Sk ∈ [L, S - L].
          have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 2), (5, 1), (7, 1), (463, eQ)]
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
  rcases hys with ⟨hp1_465, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq : n = 315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 *
          (sigmaPE 463 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 463) eQ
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
  have hp1_467 : 467 ≤ p1 := prime_ge_467 hp1_p hp1_465
  have hp2_479 : 479 ≤ p2 := prime_ge_479 hp2_p (by omega)
  have hp3_487 : 487 ≤ p3 := prime_ge_487 hp3_p (by omega)
  have hp4_491 : 491 ≤ p4 := prime_ge_491 hp4_p (by omega)
  have hAb_raw : 2 * (315 * 463 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 463 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 538 := p1_lt_538 hp12 hp23 hp34 hAb_raw
  have hp2_lt : p2 < 569 := p2_lt_569 hp1_467 hp23 hp34 hAb_raw
  have hp3_lt : p3 < 630 := p3_lt_630 hp1_467 hp2_479 hp34 hAb_raw
  have hp4_lt : p4 < 895 := p4_lt_895 hp1_467 hp2_479 hp3_487 hAb_raw
  have hp1_mem : p1 ∈ primes9 := mem_primes9_of_prime hp1_p hp1_467 hp1_lt
  have hp1_le_523 : p1 ≤ 523 := by
    have hle : primes9.all (fun x => decide (x ≤ 523)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle p1 hp1_mem)
  -- Restrict (eQ, a1) ∈ {(1, 1), (2, 1), (1, 2)} from n < 10^21
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hQ_le_pow : 463 ≤ 463 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 463) heQ_lo
  have heQ_le2 : eQ ≤ 2 := by
    by_contra hgt
    have hq3 : 463 ^ 3 ≤ 463 ^ eQ := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 315 * 463 ^ 3 * 467 * 479 * 487 * 491 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hq3)
        (le_trans hp1_467 hp1_le_pow)) (le_trans hp2_479 hp2_le_pow))
        (le_trans hp3_487 hp3_le_pow)) (le_trans hp4_491 hp4_le_pow)
    have h2 : LIMIT ≤ 315 * 463 ^ 3 * 467 * 479 * 487 * 491 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have ha3 : 467 ^ 3 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_467 3) (Nat.pow_le_pow_right hp1_p.pos (by omega))
    have h1 : 315 * 463 * 467 ^ 3 * 479 * 487 * 491 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hQ_le_pow)
        ha3) (le_trans hp2_479 hp2_le_pow)) (le_trans hp3_487 hp3_le_pow)) (le_trans hp4_491 hp4_le_pow)
    have h2 : LIMIT ≤ 315 * 463 * 467 ^ 3 * 479 * 487 * 491 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (eQ = 2 ∧ a1 = 2) := by
    rintro ⟨heQ2, ha12⟩
    have ha2 : 467 ^ 2 ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_467 2
    have h1 : 315 * 463 ^ 2 * 467 ^ 2 * 479 * 487 * 491 ≤ n := by
      rw [hn_eq, heQ2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (315 * 463 ^ 2)) ha2)
        (le_trans hp2_479 hp2_le_pow)) (le_trans hp3_487 hp3_le_pow)) (le_trans hp4_491 hp4_le_pow)
    have h2 : LIMIT ≤ 315 * 463 ^ 2 * 467 ^ 2 * 479 * 487 * 491 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Modular congruence Δ % 12 = 6 and upper bound 540 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 463))).mul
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
  have h540_Del : 540 * Δ < n := by
    have h := sigma_mul_540_lt_1081n (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
      hp1_467 hp2_479 hp3_487 hp4_491
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub47 p1 from all9_ok
  have hck := List.all_eq_true.mp all9_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub47 p1
  set S0 := L0.sum
  set d1 := 315 * 463 * p1
  set dBase := 315 * 463 ^ eQ * p1 ^ a1
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hratio_b⟩, hS0_b⟩, hmain_iv⟩, hlow_iv⟩, hbdry_iv⟩, hsmall_all⟩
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
  have hratio : 1000 * d1 ≤ 1012 * S0 := of_decide_eq_true hratio_b
  have hS0_ge : 67393233 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 1304 ≤ t → t ≤ (∑ d ∈ A0, d) - 1304 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1304 := of_decide_eq_true hcond.1
    have hhi : S0 - 1304 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ dBase := by
    have hQ_eq : 463 ^ eQ = 463 * 463 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
    refine ⟨463 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1, dBase]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ dBase :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 463) eQ
      have h2 := pow_pos hp1_p.pos a1
      positivity) hd1_dvd_base
  have hBase_le_523d1 : dBase ≤ 523 * d1 := by
    have hea : (eQ = 1 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 1) ∨ (eQ = 1 ∧ a1 = 2) := by omega
    rcases hea with ⟨he1, ha1⟩ | ⟨he2, ha1⟩ | ⟨he1, ha2⟩
    · have hdb : dBase = d1 := by dsimp only [dBase, d1]; rw [he1, ha1]; ring
      rw [hdb]; omega
    · have hdb : dBase = 463 * d1 := by dsimp only [dBase, d1]; rw [he2, ha1]; ring
      rw [hdb]; exact Nat.mul_le_mul_right d1 (by decide)
    · have hdb : dBase = p1 * d1 := by dsimp only [dBase, d1]; rw [he1, ha2]; ring
      rw [hdb]; exact Nat.mul_le_mul_right d1 hp1_le_523
  have hBase_rat : dBase ≤ 530 * (∑ d ∈ A0, d) := by
    rw [hA0_sum]
    have h1 : 1000 * dBase ≤ 523 * (1000 * d1) := by
      have : 523 * (1000 * d1) = 1000 * (523 * d1) := by ring
      rw [this]; exact Nat.mul_le_mul_left 1000 hBase_le_523d1
    have h2 : 523 * (1000 * d1) ≤ 523 * (1012 * S0) := Nat.mul_le_mul_left 523 hratio
    have h3 : 523 * (1012 * S0) ≤ 1000 * (530 * S0) := by clear * -; omega
    exact Nat.le_of_mul_le_mul_left (le_trans h1 (le_trans h2 h3)) (by decide)
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hd_dvd hd1_dvd_base) _) _) _
    · rw [hn_eq]
      have h1 : d < dBase := lt_of_lt_of_le hd_lt hd1_le_base
      have h2 : dBase ≤ dBase * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
            (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4)))
      exact lt_of_lt_of_le h1 h2
  -- Prove ¬ q ∣ dBase for q > p1
  have hndvd_base : ∀ q : ℕ, q.Prime → p1 < q → ¬ q ∣ dBase := by
    intro q hq hqp hd
    dsimp only [dBase] at hd
    rcases hq.dvd_mul.mp hd with h1 | hp1d
    · rcases hq.dvd_mul.mp h1 with h315 | h463
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq prime_463).mp (hq.dvd_of_dvd_pow h463); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp1_p).mp (hq.dvd_of_dvd_pow hp1d); omega
  have hndvd_base_p2 : ¬ p2 ∣ dBase := hndvd_base p2 hp2_p (by omega)
  have hndvd_base_p3 : ¬ p3 ∣ dBase := hndvd_base p3 hp3_p (by omega)
  have hndvd_base_p4 : ¬ p4 ∣ dBase := hndvd_base p4 hp4_p (by omega)
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := fun h => hndvd_base_p2 (dvd_trans h hd1_dvd_base)
  -- Helper: p2 is a proper divisor of n
  have hp2_prop : p2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _) _
    · rw [hn_eq]
      have hpre : 1 < dBase := by
        dsimp only [dBase]
        have hq := pow_pos (by decide : 0 < 463) eQ
        have hp := pow_pos hp1_p.pos a1
        have h3 : 315 * 1 * 1 ≤ 315 * 463 ^ eQ * p1 ^ a1 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 315 hq) hp
        clear * - h3; omega
      have ha : 1 * p2 < dBase * p2 ^ a2 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp2_p.pos)
          (Nat.mul_le_mul_left _ hp2_le_pow)
      have hb : dBase * p2 ^ a2 ≤ dBase * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4))
      simpa only [one_mul] using lt_of_lt_of_le ha hb
  -- Main case split: Δ ≥ 1304 (3 symmetric lifts from A0 directly) vs Δ < 1304 (sub47 + single p2 shift)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1304 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h =>
        hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1304 + p2 * 1304 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_479; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, i, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_base_p3 (dvd_trans hxd (dvd_trans (hA0_div x hx).1 hd1_dvd_base))
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 67393233 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]; exact le_trans hS0_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1304 + p3 * 1304 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_487; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, j, _, rfl⟩ := hA2_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hyd | hp3d
        · obtain ⟨x, hx, i, _, rfl⟩ := hA1_el y hy
          rcases hp4_p.dvd_mul.mp hyd with hxd | hp2d
          · exact hndvd_base_p4 (dvd_trans hxd (dvd_trans (hA0_div x hx).1 hd1_dvd_base))
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS2_ge : 67393233 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]; exact le_trans hS1_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
      have hstep4 : 2 * 1304 + p4 * 1304 ≤ (∑ d ∈ A2, d) + 1 := by
        clear * - hp4_lt hS2_ge; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_491; omega) hndvd_A2_p4 hstep4
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a4
      have hA3_sub_n : A3 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨z, hz, k, hk, rfl⟩ := hA3_el d hd
        obtain ⟨y, hy, j, hj, rfl⟩ := hA2_el z hz
        obtain ⟨x, hx, i, hi, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_trans hx_dvd hd1_dvd_base)
            (Nat.pow_dvd_pow p2 hi)) (Nat.pow_dvd_pow p3 hj)) (Nat.pow_dvd_pow p4 hk)
        · rw [hn_eq]
          have hx_lt_base : x < dBase := lt_of_lt_of_le hx_lt hd1_le_base
          have h1 : x * p2 ^ i < dBase * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt_base (pow_pos hp2_p.pos i))
              (Nat.mul_le_mul_left dBase (Nat.pow_le_pow_right hp2_p.pos hi))
          have h2 : x * p2 ^ i * p3 ^ j < dBase * p2 ^ a2 * p3 ^ a3 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos j))
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hj))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp4_p.pos k))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hk))
      have hS3_eq : ∑ d ∈ A3, d = (∑ d ∈ A0, d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [hA3_sum, hA2_sum, hA1_sum]
      have hS3_ge : 67393233 ≤ ∑ d ∈ A3, d := by
        rw [hA3_sum]; exact le_trans hS2_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p4 a4))
      have hn_le_S3 : n ≤ 530 * (∑ d ∈ A3, d) := by
        rw [hn_eq, hS3_eq]
        have h1 : dBase * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤
            (530 * (∑ d ∈ A0, d)) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hBase_rat
            (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3)) (sigmaPE_ge_pow p4 a4)
        have h2 : (530 * (∑ d ∈ A0, d)) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
            530 * ((∑ d ∈ A0, d) * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
        rwa [h2] at h1
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE p4 a4 - 1304 := by
        rw [← hA3_sum]; clear * - h540_Del hn_le_S3 hS3_ge; omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · -- Small Δ < 1304 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 109 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hpair_ex | hcov_direct
      · rcases Bool.or_eq_true_iff.mp hpair_ex with h774 | hhi_ex
        · -- Low gap: p1 = 467 and Δ = 774 -> lift 774 - p2 ∈ [3, 306] via insert p2 T
          rw [Bool.and_eq_true] at h774
          have hD_eq : Δ = 774 := beq_iff_eq.mp h774.2
          rw [if_pos h774.1] at hlow_iv
          obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hlow_iv
          rw [Bool.and_eq_true] at hcond
          have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
          have hhi : 306 ≤ iv.2 := of_decide_eq_true hcond.2
          have hrem_lo : 3 ≤ Δ - p2 := by clear * - hD_eq hp2_lt; omega
          have hrem_hi : Δ - p2 ≤ 306 := by clear * - hD_eq hp2_479; omega
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
          have hp2_notMem : p2 ∉ T := fun hmem =>
            hndvd_d1_p2 (dvd_trans (dvd_refl p2) (hA0_div p2 (hT hmem)).1)
          refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hp2_notMem, hs]
          clear * - hp2_lt hD_eq; omega
        · -- High boundary gap: (p1, Δ) ∈ bdryHi -> lift Δ - p2 ∈ [318, 773] via insert p2 T
          have hmem_bdry : (p1, Δ) ∈ bdryHi := List.contains_iff_mem.mp hhi_ex
          obtain ⟨hD_lo, hD_hi, hcond_bdry⟩ := bdryHi_bounds hmem_bdry
          rw [if_pos hcond_bdry] at hbdry_iv
          obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hbdry_iv
          rw [Bool.and_eq_true] at hcond
          have hlo : iv.1 ≤ 318 := of_decide_eq_true hcond.1
          have hhi : 773 ≤ iv.2 := of_decide_eq_true hcond.2
          have hrem_lo : 318 ≤ Δ - p2 := by clear * - hD_lo hp2_lt; omega
          have hrem_hi : Δ - p2 ≤ 773 := by clear * - hD_hi hp12; omega
          obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
          have hp2_notMem : p2 ∉ T := fun hmem =>
            hndvd_d1_p2 (dvd_trans (dvd_refl p2) (hA0_div p2 (hT hmem)).1)
          refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
          rw [Finset.sum_insert hp2_notMem, hs]
          clear * - hp2_lt hD_lo; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff465P463H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 :=
  Erdos470Cutoff465P463H2.h2_proof
