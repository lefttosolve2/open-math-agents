import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main fbcab554a2848f0ec29798925939c1b001cad3b1, blob 51f078f2fb6e8a64374c9e6805fce2bf73806f4b);
-- reuses the audited zero-DFS pure-ℕ sigmaPE, merged interval-list coverage, two-divisor boost,
-- and symmetric multiplicative prime-power lifting framework from @bdolan02's checked cutoff-1153/1291 sibling proofs.

/-!
# Box Closure for `[(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1301, 1, false)]` + 3 Primes ≥ 1303 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1.H3`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1301, 1, false)] 1303 3 (10 ^ 21)`.

## Proof structure (zero DFS / zero linear sweep)
1. **Exact prime-tail, ratio, and exponent bounds:**
   First admissible tail primes satisfy `1303 ≤ p₁`, `1307 ≤ p₂`, `1319 ≤ p₃`, with minimum base
   `1155 · 1301 = 1,502,655`. The prefix ratio `(2304/1155) · (1301/1300)` forces strict ordered
   tail caps `p₁ < 1637` (`p₁ ∈ primes46`, the `46` primes in `[1303, 1627]`), `p₂ < 1880`,
   `p₃ < 3349`, and `1085 · Δ < n` (`Rmax = 2.00091971 < 2171/1085`). From `n < 10^21`,
   `(1155 · 1301 · 1303 · 1307 · 1319) · 1301² ≥ 10^21`, so
   `(e₁₃₀₁ - 1) + (a₁ - 1) + (a₂ - 1) + (a₃ - 1) ≤ 1` globally, giving both
   `(e₁₃₀₁, a₁) ∈ {(1, 1), (2, 1), (1, 2)}` and exact five-tuple exponent classification.
   Moreover `12 ∣ 2304 ∣ σ(n)`, `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`.
2. **Certified 63-divisor subset `sub63 p₁` for all `46` primes `p₁ ∈ primes46`:**
   For each `p₁ ∈ primes46`, `sub63 p₁ = divs(1155) · {1, 1301, p₁} ∪ properDivs(1155) · {1301 · p₁}`
   is certified via exact merged interval lists (`≤ 21` intervals per step) to cover `[5061, S₀ - 5061]`
   and `[3, 1146]` with `1,953,790,167 ≤ S₀` and `100 · d₁ ≤ 101 · S₀` (and `[1158, 2453]` for all
   `p₁ ≠ 1303`), and for every `t < 5061` with `t % 12 = 6`:
   - if `t = 2454` and `p₂ ≠ 1307`, then `1319 ≤ p₂ < 1880` gives `2454 - p₂ ∈ [575, 1135] ⊆ [3, 1146]`,
     covered via `insert p₂ T`;
   - if `t = 2454`, `p₂ = 1307`, and `p₃ ≤ 2451`, then `1319 ≤ p₃ ≤ 2451` gives
     `2454 - p₃ ∈ [3, 1135] ⊆ [3, 1146]`, covered via `insert p₃ T`;
   - if `t = 2454`, `p₂ = 1307`, and `2452 ≤ p₃`, then `p₁ = 1303` and the exact equation
     `σ(n) = 2 · n + 2454` has no integer solution `p₃` across all five admissible exponent tuples
     `{(1,1,1,1), (2,1,1,1), (1,2,1,1), (1,1,2,1), (1,1,1,2)}`;
   - every remaining uncovered gap occurs at `p₁ ≠ 1303` with `3038 ≤ t ≤ p₁ + 2455`, so
     `1158 ≤ t - p₂ ≤ 2453` lifts uniformly via `insert p₂ T`.
3. **Two-divisor boost for raised `e₁₃₀₁ = 2` or `a₁ = 2` & symmetric lifting:**
   When `e₁₃₀₁ = 2` or `a₁ = 2`, inserting `385 · q²` then `d₁` (`q ∈ {1301, p₁}`) via `insert_cover_sym`
   preserves `[5061, S(A₀') - 5061]` and yields `2 · (1155 · 1301^eQ · p₁^a₁) ≤ 1627 · S(A₀')`.
   Lifting `A₀'` over `p₂^a₂` (`p₂ < 1880`) and `p₃^a₃` (`p₃ < 3349`) gives `A₂ ⊆ n.properDivisors`
   covering `[5061, S(A₂) - 5061]` with `2170 · Δ < 2 · n ≤ 1627 · S(A₂)`, hence `Δ ≤ S(A₂) - 5061`
   unconditionally. Combining `5061 ≤ Δ` and `Δ < 5061` closes the box by complement pseudoperfectness.
-/

namespace Erdos470Cutoff1303H3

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

/- ### Part 2: Exact tail prime caps, `1085 * Δ < n`, and sieve completeness -/

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallDivs.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv {p : ℕ} (hp : p.Prime) (hge : 38 ≤ p)
    (hdiv : hasSmallDiv p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 37 := by
    have : smallDivs.all (fun x => decide (2 ≤ x) && decide (x ≤ 37)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_1307 {p : ℕ} (hp : p.Prime) (h : 1305 ≤ p) : 1307 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1306 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1319 {p : ℕ} (hp : p.Prime) (h : 1308 ≤ p) : 1319 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1318 := by omega
  interval_cases p <;> norm_num at hp

private def primes46 : List ℕ :=
  [1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433,
   1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531,
   1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
   1627]

private lemma primes46_complete_aux :
    (List.range 334).all (fun i =>
      let p := 1303 + i
      primes46.contains p || hasSmallDiv p) = true := by decide +kernel

private lemma mem_primes46_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1303 ≤ p) (hhi : p < 1637) :
    p ∈ primes46 := by
  have hi : p - 1303 ∈ List.range 334 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes46_complete_aux (p - 1303) hi
  have heq : 1303 + (p - 1303) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact absurd hdiv (by intro hd; exact not_prime_of_hasSmallDiv hp (by omega) hd)

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1300 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1301 * b1 * b2 * b3) := by
  have hQ : sigmaPE 1301 eQ * 1300 < 1301 ^ eQ * 1301 :=
    sigmaPE_mul_sub_lt_of_le (b := 1301) (by decide) le_rfl eQ
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1300 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1301 eQ * 1300) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1301 ^ eQ * 1301) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1301 * b1 * b2 * b3) := by ring

private lemma p1_lt_1637 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1637 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1637) (b2 := 1639) (b3 := 1641) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 2304 * 1301 * 1637 * 1639 * 1641 ≤
      2 * (1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155 := by norm_num
  set n := 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155) <
      (2 * n) * ((1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155) := by
    calc s * ((1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155)
        = s * (1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155 := by ring
      _ < n * (2304 * 1301 * 1637 * 1639 * 1641) := hlt
      _ ≤ n * (2 * (1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1300 * (1637 - 1) * (1639 - 1) * (1641 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_1880 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1303 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1880 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1303) (b2 := 1880) (b3 := 1882) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega)
  have hconst : 2304 * 1301 * 1303 * 1880 * 1882 ≤
      2 * (1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155 := by norm_num
  set n := 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155) <
      (2 * n) * ((1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155) := by
    calc s * ((1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155)
        = s * (1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155 := by ring
      _ < n * (2304 * 1301 * 1303 * 1880 * 1882) := hlt
      _ ≤ n * (2 * (1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1300 * (1303 - 1) * (1880 - 1) * (1882 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_3349 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1303 ≤ p1) (hp2 : 1307 ≤ p2)
    (hAb : 2 * (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 3349 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1303) (b2 := 1307) (b3 := 3349) (by decide) (by decide) (by decide)
    hp1 hp2 (by omega)
  have hconst : 2304 * 1301 * 1303 * 1307 * 3349 ≤
      2 * (1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155 := by norm_num
  set n := 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155) <
      (2 * n) * ((1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155) := by
    calc s * ((1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155)
        = s * (1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155 := by ring
      _ < n * (2304 * 1301 * 1303 * 1307 * 3349) := hlt
      _ ≤ n * (2 * (1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1300 * (1303 - 1) * (1307 - 1) * (3349 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_1085_lt_2171n {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1303 ≤ p1) (hp2 : 1307 ≤ p2) (hp3 : 1319 ≤ p3) :
    1085 * (2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
      2171 * (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1303) (b2 := 1307) (b3 := 1319) (by decide) (by decide) (by decide)
    hp1 hp2 hp3
  have hconst : 1085 * (2304 * 1301 * 1303 * 1307 * 1319) ≤
      2171 * (1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155 := by norm_num
  set n := 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : (1085 * s) * ((1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155) <
      (2171 * n) * ((1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155) := by
    calc (1085 * s) * ((1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155)
        = 1085 * (s * (1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155) := by ring
      _ < 1085 * (n * (2304 * 1301 * 1303 * 1307 * 1319)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (1085 * (2304 * 1301 * 1303 * 1307 * 1319)) := by ring
      _ ≤ n * (2171 * (1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2171 * n) * ((1300 * (1303 - 1) * (1307 - 1) * (1319 - 1)) * 1155) := by ring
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

private def divs1155 : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def divs1155Prop : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def sub63 (p1 : ℕ) : List ℕ :=
  (divs1155 ++ (divs1155.flatMap fun d => [d * 1301, d * p1]) ++
    divs1155Prop.map (· * (1301 * p1))).reverse

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub63 p1
  let S := L.sum
  let d1 := 1155 * 1301 * p1
  let xQ := 385 * 1301 * 1301
  let xP := 385 * p1 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (100 * d1 ≤ 101 * S) &&
  decide (1953790167 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 5061) && decide (S - 5061 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (1146 ≤ iv.2)) &&
  (if p1 == 1303 then true
   else ivs.any (fun iv => decide (iv.1 ≤ 1158) && decide (2453 ≤ iv.2))) &&
  (List.range 422).all (fun k =>
    let t := 6 + 12 * k
    decide (t = 2454) ||
    (if p1 == 1303 then false else decide (3038 ≤ t) && decide (t ≤ p1 + 2455)) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2))) &&
  (!(L.contains xQ) && !(L.contains xP) &&
   decide (xQ < d1) && decide (xP < d1) &&
   decide (xQ + 2 * 5061 ≤ S + 1) && decide (xP + 2 * 5061 ≤ S + 1) &&
   decide (d1 + 2 * 5061 ≤ S + xQ + 1) && decide (d1 + 2 * 5061 ≤ S + xP + 1) &&
   decide (2 * d1 ≤ S + xQ + d1) && decide (2 * d1 ≤ S + xP + d1))

private lemma all46_ok : primes46.all checkP1 = true := by decide +kernel

/- ### Part 4: Single-element insertion, symmetric prime-power lifting, exact gap exclusion & complement pseudoperfectness -/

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

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = 1 + p := by
  simp [sigmaPE]

private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = 1 + p + p * p := by
  simp [sigmaPE, pow_two]

private lemma no_gap_2454_at_1303_1307 {eQ a1 a2 p3 a3 : ℕ}
    (hexp5 : (eQ = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨
      (eQ = 2 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨
      (eQ = 1 ∧ a1 = 2 ∧ a2 = 1 ∧ a3 = 1) ∨
      (eQ = 1 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 1) ∨
      (eQ = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 2))
    (heq : 2304 * sigmaPE 1301 eQ * sigmaPE 1303 a1 * sigmaPE 1307 a2 * sigmaPE p3 a3 =
      2 * (1155 * 1301 ^ eQ * 1303 ^ a1 * 1307 ^ a2 * p3 ^ a3) + 2454) :
    False := by
  rcases hexp5 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_one, pow_one, pow_one, pow_one] at heq
    rcases le_or_gt p3 3327 with hle | hgt <;> omega
  · rw [sigmaPE_two, sigmaPE_one, sigmaPE_one, sigmaPE_one, pow_two, pow_one, pow_one, pow_one] at heq
    rcases le_or_gt p3 3334 with hle | hgt <;> omega
  · rw [sigmaPE_one, sigmaPE_two, sigmaPE_one, sigmaPE_one, pow_one, pow_two, pow_one, pow_one] at heq
    rcases le_or_gt p3 3334 with hle | hgt <;> omega
  · rw [sigmaPE_one, sigmaPE_one, sigmaPE_two, sigmaPE_one, pow_one, pow_one, pow_two, pow_one] at heq
    rcases le_or_gt p3 3334 with hle | hgt <;> omega
  · rw [sigmaPE_one, sigmaPE_one, sigmaPE_one, sigmaPE_two, pow_one, pow_one, pow_one, pow_two] at heq
    have hquad : 1537522854 * (p3 * p3) = 5116568518656 * p3 + 5116568516202 := by omega
    rcases le_or_gt p3 3328 with hle | hgt
    · have h1 : 1537522854 * p3 ≤ 5116876058112 := by omega
      have h2 : 1537522854 * (p3 * p3) ≤ 5116876058112 * p3 := by
        calc 1537522854 * (p3 * p3) = (1537522854 * p3) * p3 := by ring
          _ ≤ 5116876058112 * p3 := Nat.mul_le_mul_right p3 h1
      omega
    · have h1 : 5118413580966 ≤ 1537522854 * p3 := by omega
      have h2 : 5118413580966 * p3 ≤ 1537522854 * (p3 * p3) := by
        calc 5118413580966 * p3 ≤ (1537522854 * p3) * p3 := Nat.mul_le_mul_right p3 h1
          _ = 1537522854 * (p3 * p3) := by ring
      omega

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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1301, eQ)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pQ', eQ⟩, xs5, hQ, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hQ with ⟨_, rfl, heQ_lo, _⟩
  change 1 ≤ eQ at heQ_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_1303, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1301 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1301) eQ
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp2_1307 : 1307 ≤ p2 := prime_ge_1307 hp2_p (by omega)
  have hp3_1319 : 1319 ≤ p3 := prime_ge_1319 hp3_p (by omega)
  have hAb_raw : 2 * (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1301 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 1637 := p1_lt_1637 hp12 hp23 hAb_raw
  have hp2_lt : p2 < 1880 := p2_lt_1880 hp1_1303 hp23 hAb_raw
  have hp3_lt : p3 < 3349 := p3_lt_3349 hp1_1303 hp2_1307 hAb_raw
  have hp1_mem : p1 ∈ primes46 := mem_primes46_of_prime hp1_p hp1_1303 hp1_lt
  have hp1_le_1627 : p1 ≤ 1627 := by
    have hle : primes46.all (fun x => decide (x ≤ 1627)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle p1 hp1_mem)
  -- Global exponent sum bound from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hexp_sum : (eQ - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (eQ - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1) := by omega
    have hpow_ge : 1301 ^ ((eQ - 1) + (a1 - 1) + (a2 - 1) + (a3 - 1)) ≤
        1301 ^ (eQ - 1) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) := by
      rw [pow_add, pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (Nat.pow_le_pow_left (by omega : 1301 ≤ p1) _))
        (Nat.pow_le_pow_left (by omega : 1301 ≤ p2) _))
        (Nat.pow_le_pow_left (by omega : 1301 ≤ p3) _)
    have h1301_sq : 1301 ^ 2 ≤ 1301 ^ (eQ - 1) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1) :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 1301) hge2) hpow_ge
    have hbase_le : 1155 * 1301 * 1303 * 1307 * 1319 ≤ 1155 * 1301 * p1 * p2 * p3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1301)) hp1_1303) hp2_1307) hp3_1319
    have hn_fac : n = (1155 * 1301 * p1 * p2 * p3) *
        (1301 ^ (eQ - 1) * p1 ^ (a1 - 1) * p2 ^ (a2 - 1) * p3 ^ (a3 - 1)) := by
      have hq : 1301 ^ eQ = 1301 * 1301 ^ (eQ - 1) := by
        conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
      have h1 : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
        conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
      have h2 : p2 ^ a2 = p2 * p2 ^ (a2 - 1) := by
        conv_lhs => rw [show a2 = (a2 - 1) + 1 by omega, pow_succ']
      have h3 : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
        conv_lhs => rw [show a3 = (a3 - 1) + 1 by omega, pow_succ']
      rw [hn_eq, hq, h1, h2, h3]; ring
    have hn_ge : (1155 * 1301 * 1303 * 1307 * 1319) * 1301 ^ 2 ≤ n := by
      rw [hn_fac]
      exact Nat.mul_le_mul hbase_le h1301_sq
    have hlim : LIMIT ≤ (1155 * 1301 * 1303 * 1307 * 1319) * 1301 ^ 2 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hexp_cases : (eQ = 1 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 1) ∨ (eQ = 1 ∧ a1 = 2) := by omega
  -- Modular congruence Δ % 12 = 6 and uniform upper bound 1085 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1301))).mul
        (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have h1085_Del : 1085 * Δ < n := by
    have h := sigma_mul_1085_lt_2171n (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      hp1_1303 hp2_1307 hp3_1319
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub63 p1 from all46_ok
  have hck := List.all_eq_true.mp all46_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub63 p1
  set S0 := L0.sum
  set d1 := 1155 * 1301 * p1
  set xQ := 385 * 1301 * 1301
  set xP := 385 * p1 * p1
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hratio_b⟩, hS0_b⟩, hmain_iv⟩, hlow_iv⟩, hup_iv⟩, hsmall_all⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hxQ_not, hxP_not⟩, hxQ_lt_b⟩, hxP_lt_b⟩, hxQ_step_b⟩, hxP_step_b⟩, hd1_stepQ_b⟩, hd1_stepP_b⟩,
      h2d1Q_b⟩, h2d1P_b⟩⟩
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
  have hratio : 100 * d1 ≤ 101 * S0 := of_decide_eq_true hratio_b
  have hS0_ge : 1953790167 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 5061 ≤ t → t ≤ (∑ d ∈ A0, d) - 5061 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 5061 := of_decide_eq_true hcond.1
    have hhi : S0 - 5061 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ 1155 * 1301 ^ eQ * p1 ^ a1 := by
    have hQ_eq : 1301 ^ eQ = 1301 * 1301 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by clear * - heQ_lo; omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by clear * - ha1_pos; omega, pow_succ']
    refine ⟨1301 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ 1155 * 1301 ^ eQ * p1 ^ a1 :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 1301) eQ
      have h2 := pow_pos hp1_p.pos a1
      positivity) hd1_dvd_base
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans hd_dvd hd1_dvd_base) _) _
    · rw [hn_eq]
      have h1 : d < 1155 * 1301 ^ eQ * p1 ^ a1 := lt_of_lt_of_le hd_lt hd1_le_base
      have h2 : 1155 * 1301 ^ eQ * p1 ^ a1 ≤ 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
      exact lt_of_lt_of_le h1 h2
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := by
    intro hd
    dsimp only [d1] at hd
    rcases hp2_p.dvd_mul.mp hd with h1 | hp1d
    · rcases hp2_p.dvd_mul.mp h1 with h1155 | h1301
      · have := Nat.le_of_dvd (by decide) h1155; clear * - this hp2_1307; omega
      · have := Nat.le_of_dvd (by decide) h1301; clear * - this hp2_1307; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hp1d; clear * - this hp12; omega
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := by
    intro hd
    dsimp only [d1] at hd
    rcases hp3_p.dvd_mul.mp hd with h1 | hp1d
    · rcases hp3_p.dvd_mul.mp h1 with h1155 | h1301
      · have := Nat.le_of_dvd (by decide) h1155; clear * - this hp3_1319; omega
      · have := Nat.le_of_dvd (by decide) h1301; clear * - this hp3_1319; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hp1d; clear * - this hp12 hp23; omega
  -- Main case split: Δ ≥ 5061 (boosted + lifted interval) vs Δ < 5061 (sub63 + p2/p3 shift + exact exclusion)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 5061 ≤ Δ
    · set base := 1155 * 1301 ^ eQ * p1 ^ a1
      have hboost : ∃ A0' : Finset ℕ,
          (∀ d ∈ A0', d ∣ base ∧ d < base) ∧
          (∀ d ∈ A0', ¬ p2 ∣ d) ∧
          (∀ d ∈ A0', ¬ p3 ∣ d) ∧
          1953790167 ≤ ∑ d ∈ A0', d ∧
          2 * base ≤ 1627 * (∑ d ∈ A0', d) ∧
          (∀ t, 5061 ≤ t → t ≤ (∑ d ∈ A0', d) - 5061 → ∃ T ⊆ A0', ∑ d ∈ T, d = t) := by
        rcases hexp_cases with ⟨heQ1, ha11⟩ | ⟨heQ2, ha11⟩ | ⟨heQ1, ha12⟩
        · refine ⟨A0, ?_, fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1),
            fun d hd h => hndvd_d1_p3 (dvd_trans h (hA0_div d hd).1), ?_, ?_, hA0_cov_main⟩
          · intro d hd
            have hbeq : base = d1 := by dsimp only [base, d1]; rw [heQ1, ha11]; ring
            rw [hbeq]; exact hA0_div d hd
          · rw [hA0_sum]; exact hS0_ge
          · have hbeq : base = d1 := by dsimp only [base, d1]; rw [heQ1, ha11]; ring
            rw [hbeq, hA0_sum]; clear * - hratio; omega
        · -- eQ = 2, a1 = 1: insert xQ = 385 * 1301^2, then d1
          have hbeq : base = 1301 * d1 := by dsimp only [base, d1]; rw [heQ2, ha11]; ring
          have hxQ_notA0 : xQ ∉ A0 := by
            intro hmem
            have : L0.contains xQ = true := List.contains_iff_mem.mpr (List.mem_toFinset.mp hmem)
            rw [this] at hxQ_not; cases hxQ_not
          have hxQ_lt : xQ < d1 := of_decide_eq_true hxQ_lt_b
          have hxQ_step : xQ + 2 * 5061 ≤ (∑ d ∈ A0, d) + 1 := by rw [hA0_sum]; exact of_decide_eq_true hxQ_step_b
          have hcov1 := insert_cover_sym hxQ_notA0 hxQ_step hA0_cov_main
          have hd1_not1 : d1 ∉ insert xQ A0 := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with heq | h0
            · clear * - hxQ_lt heq; omega
            · have := (hA0_div d1 h0).2; clear * - this; omega
          have hsum1 : ∑ d ∈ insert xQ A0, d = xQ + S0 := by rw [Finset.sum_insert hxQ_notA0, hA0_sum]
          have hd1_step : d1 + 2 * 5061 ≤ (∑ d ∈ insert xQ A0, d) + 1 := by
            rw [hsum1]; have := of_decide_eq_true hd1_stepQ_b; clear * - this; omega
          have hcov2 := insert_cover_sym hd1_not1 hd1_step hcov1
          have hsum2 : ∑ d ∈ insert d1 (insert xQ A0), d = d1 + xQ + S0 := by
            rw [Finset.sum_insert hd1_not1, hsum1]; ring
          have h2d1 : 2 * d1 ≤ ∑ d ∈ insert d1 (insert xQ A0), d := by
            rw [hsum2]; have := of_decide_eq_true h2d1Q_b; clear * - this; omega
          have hxQ_dvd : xQ ∣ base := by
            refine ⟨3 * p1, ?_⟩; dsimp only [base, xQ]; rw [heQ2, ha11]; ring
          have hxQ_ndvd2 : ¬ p2 ∣ xQ := by
            intro hd; dsimp only [xQ] at hd
            rcases hp2_p.dvd_mul.mp hd with h1 | h2
            · rcases hp2_p.dvd_mul.mp h1 with h385 | h1301
              · have := Nat.le_of_dvd (by decide) h385; clear * - this hp2_1307; omega
              · have := Nat.le_of_dvd (by decide) h1301; clear * - this hp2_1307; omega
            · have := Nat.le_of_dvd (by decide) h2; clear * - this hp2_1307; omega
          have hxQ_ndvd3 : ¬ p3 ∣ xQ := by
            intro hd; dsimp only [xQ] at hd
            rcases hp3_p.dvd_mul.mp hd with h1 | h2
            · rcases hp3_p.dvd_mul.mp h1 with h385 | h1301
              · have := Nat.le_of_dvd (by decide) h385; clear * - this hp3_1319; omega
              · have := Nat.le_of_dvd (by decide) h1301; clear * - this hp3_1319; omega
            · have := Nat.le_of_dvd (by decide) h2; clear * - this hp3_1319; omega
          refine ⟨insert d1 (insert xQ A0), ?_, ?_, ?_, ?_, ?_, hcov2⟩
          · intro d hd
            have hd1_pos : 0 < d1 := by dsimp only [d1]; have := hp1_p.pos; positivity
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact ⟨⟨1301, by rw [hbeq]; ring⟩, by rw [hbeq]; clear * - hd1_pos; omega⟩
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact ⟨hxQ_dvd, by rw [hbeq]; clear * - hxQ_lt hd1_pos; omega⟩
              · obtain ⟨hdv, hlt⟩ := hA0_div d h0
                exact ⟨dvd_trans hdv ⟨1301, by rw [hbeq]; ring⟩, by rw [hbeq]; clear * - hlt hd1_pos; omega⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact hndvd_d1_p2
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact hxQ_ndvd2
              · exact fun h => hndvd_d1_p2 (dvd_trans h (hA0_div d h0).1)
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact hndvd_d1_p3
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact hxQ_ndvd3
              · exact fun h => hndvd_d1_p3 (dvd_trans h (hA0_div d h0).1)
          · rw [hsum2]; clear * - hS0_ge; omega
          · rw [hbeq]
            calc 2 * (1301 * d1) = 1301 * (2 * d1) := by ring
              _ ≤ 1301 * (∑ d ∈ insert d1 (insert xQ A0), d) := Nat.mul_le_mul_left 1301 h2d1
              _ ≤ 1627 * (∑ d ∈ insert d1 (insert xQ A0), d) := Nat.mul_le_mul_right _ (by decide)
        · -- eQ = 1, a1 = 2: insert xP = 385 * p1^2, then d1
          have hbeq : base = p1 * d1 := by dsimp only [base, d1]; rw [heQ1, ha12]; ring
          have hxP_notA0 : xP ∉ A0 := by
            intro hmem
            have : L0.contains xP = true := List.contains_iff_mem.mpr (List.mem_toFinset.mp hmem)
            rw [this] at hxP_not; cases hxP_not
          have hxP_lt : xP < d1 := of_decide_eq_true hxP_lt_b
          have hxP_step : xP + 2 * 5061 ≤ (∑ d ∈ A0, d) + 1 := by rw [hA0_sum]; exact of_decide_eq_true hxP_step_b
          have hcov1 := insert_cover_sym hxP_notA0 hxP_step hA0_cov_main
          have hd1_not1 : d1 ∉ insert xP A0 := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with heq | h0
            · clear * - hxP_lt heq; omega
            · have := (hA0_div d1 h0).2; clear * - this; omega
          have hsum1 : ∑ d ∈ insert xP A0, d = xP + S0 := by rw [Finset.sum_insert hxP_notA0, hA0_sum]
          have hd1_step : d1 + 2 * 5061 ≤ (∑ d ∈ insert xP A0, d) + 1 := by
            rw [hsum1]; have := of_decide_eq_true hd1_stepP_b; clear * - this; omega
          have hcov2 := insert_cover_sym hd1_not1 hd1_step hcov1
          have hsum2 : ∑ d ∈ insert d1 (insert xP A0), d = d1 + xP + S0 := by
            rw [Finset.sum_insert hd1_not1, hsum1]; ring
          have h2d1 : 2 * d1 ≤ ∑ d ∈ insert d1 (insert xP A0), d := by
            rw [hsum2]; have := of_decide_eq_true h2d1P_b; clear * - this; omega
          have hxP_dvd : xP ∣ base := by
            refine ⟨3 * 1301, ?_⟩; dsimp only [base, xP]; rw [heQ1, ha12]; ring
          have hxP_ndvd2 : ¬ p2 ∣ xP := by
            intro hd; dsimp only [xP] at hd
            rcases hp2_p.dvd_mul.mp hd with h1 | h2
            · rcases hp2_p.dvd_mul.mp h1 with h385 | hp1d
              · have := Nat.le_of_dvd (by decide) h385; clear * - this hp2_1307; omega
              · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hp1d; clear * - this hp12; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp h2; clear * - this hp12; omega
          have hxP_ndvd3 : ¬ p3 ∣ xP := by
            intro hd; dsimp only [xP] at hd
            rcases hp3_p.dvd_mul.mp hd with h1 | h2
            · rcases hp3_p.dvd_mul.mp h1 with h385 | hp1d
              · have := Nat.le_of_dvd (by decide) h385; clear * - this hp3_1319; omega
              · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hp1d; clear * - this hp12 hp23; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp h2; clear * - this hp12 hp23; omega
          refine ⟨insert d1 (insert xP A0), ?_, ?_, ?_, ?_, ?_, hcov2⟩
          · intro d hd
            have hd1_pos : 0 < d1 := by dsimp only [d1]; have := hp1_p.pos; positivity
            have hd1_lt_base : d1 < base := by
              rw [hbeq]
              calc d1 = 1 * d1 := by ring
                _ < p1 * d1 := Nat.mul_lt_mul_of_pos_right (by clear * - hp1_1303; omega) hd1_pos
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact ⟨⟨p1, by rw [hbeq]; ring⟩, hd1_lt_base⟩
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact ⟨hxP_dvd, lt_trans hxP_lt hd1_lt_base⟩
              · obtain ⟨hdv, hlt⟩ := hA0_div d h0
                exact ⟨dvd_trans hdv ⟨p1, by rw [hbeq]; ring⟩, lt_trans hlt hd1_lt_base⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact hndvd_d1_p2
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact hxP_ndvd2
              · exact fun h => hndvd_d1_p2 (dvd_trans h (hA0_div d h0).1)
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | h1
            · exact hndvd_d1_p3
            · rcases Finset.mem_insert.mp h1 with rfl | h0
              · exact hxP_ndvd3
              · exact fun h => hndvd_d1_p3 (dvd_trans h (hA0_div d h0).1)
          · rw [hsum2]; clear * - hS0_ge; omega
          · rw [hbeq]
            calc 2 * (p1 * d1) = p1 * (2 * d1) := by ring
              _ ≤ p1 * (∑ d ∈ insert d1 (insert xP A0), d) := Nat.mul_le_mul_left p1 h2d1
              _ ≤ 1627 * (∑ d ∈ insert d1 (insert xP A0), d) := Nat.mul_le_mul_right _ hp1_le_1627
      obtain ⟨A0', hA0'_div, hA0'_ndvd2, hA0'_ndvd3, hS0'_ge, h2base_le, hA0'_cov⟩ := hboost
      -- Lift A0' over p2^a2 then p3^a3
      have hstep2 : 2 * 5061 + p2 * 5061 ≤ (∑ d ∈ A0', d) + 1 := by
        clear * - hp2_lt hS0'_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1307; omega) hA0'_ndvd2 hstep2 hA0'_cov a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hA0'_ndvd3 x hx hxd
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1953790167 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum]
        exact le_trans hS0'_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 5061 + p3 * 5061 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1319; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0'_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_eq]
          have h1 : x * p2 ^ j < base * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
              (Nat.mul_le_mul_left base (Nat.pow_le_pow_right hp2_p.pos hj))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
      have hS2_eq : ∑ d ∈ A2, d = (∑ d ∈ A0', d) * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [hA2_sum, hA1_sum]
      have hS2_ge : 1953790167 ≤ ∑ d ∈ A2, d := by
        rw [hS2_eq]
        have hpos : 0 < sigmaPE p2 a2 * sigmaPE p3 a3 := Nat.mul_pos (sigmaPE_pos p2 a2) (sigmaPE_pos p3 a3)
        rw [mul_assoc]; exact le_trans hS0'_ge (Nat.le_mul_of_pos_right _ hpos)
      have h2n_le : 2 * n ≤ 1627 * (∑ d ∈ A2, d) := by
        rw [hn_eq, hS2_eq]
        calc 2 * (base * p2 ^ a2 * p3 ^ a3)
            = (2 * base) * p2 ^ a2 * p3 ^ a3 := by ring
          _ ≤ (1627 * (∑ d ∈ A0', d)) * p2 ^ a2 * p3 ^ a3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2base_le)
          _ = 1627 * ((∑ d ∈ A0', d) * p2 ^ a2 * p3 ^ a3) := by ring
          _ ≤ 1627 * ((∑ d ∈ A0', d) * sigmaPE p2 a2 * sigmaPE p3 a3) :=
              Nat.mul_le_mul_left 1627
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3))
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 5061 := by
        rw [← hA2_sum]; clear * - h1085_Del h2n_le hS2_ge; omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 5061 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 422 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hgap | hcov_direct
      · have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          refine ⟨?_, ?_⟩
          · rw [hn_eq]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _
          · rw [hn_eq]
            have h1 : 1 * p2 * 1 < 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
              have hpre : 1 < 1155 * 1301 ^ eQ * p1 ^ a1 := by
                have hq := pow_pos (by decide : 0 < 1301) eQ
                have hp := pow_pos hp1_p.pos a1
                have h3 : 1155 * 1 * 1 ≤ 1155 * 1301 ^ eQ * p1 ^ a1 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq) hp
                clear * - h3; omega
              have hp3pos : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
              have ha : 1 * p2 < (1155 * 1301 ^ eQ * p1 ^ a1) * p2 ^ a2 :=
                lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp2_p.pos)
                  (Nat.mul_le_mul_left _ hp2_le_pow)
              exact lt_of_lt_of_le (by simpa using ha) (Nat.le_mul_of_pos_right _ hp3pos)
            clear * - h1; omega
        rcases Bool.or_eq_true_iff.mp hgap with h2454_b | hup_band
        · have hDel_2454 : Δ = 2454 := of_decide_eq_true h2454_b
          obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hlow_iv
          rw [Bool.and_eq_true] at hcond
          have hlo : iv.1 ≤ 3 := of_decide_eq_true hcond.1
          have hhi : 1146 ≤ iv.2 := of_decide_eq_true hcond.2
          by_cases hp2_eq : p2 = 1307
          · by_cases hp3_le : p3 ≤ 2451
            · have hp3_prop : p3 ∈ n.properDivisors := by
                rw [Nat.mem_properDivisors]
                refine ⟨?_, ?_⟩
                · rw [hn_eq]
                  exact dvd_mul_of_dvd_right (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _
                · rw [hn_eq]
                  have hpre : 1 < 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 := by
                    have hq := pow_pos (by decide : 0 < 1301) eQ
                    have hp1pos := pow_pos hp1_p.pos a1
                    have hp2pos := pow_pos hp2_p.pos a2
                    have h3 : 1155 * 1 * 1 * 1 ≤ 1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2 :=
                      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq) hp1pos) hp2pos
                    clear * - h3; omega
                  have ha : 1 * p3 < (1155 * 1301 ^ eQ * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 :=
                    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp3_p.pos)
                      (Nat.mul_le_mul_left _ hp3_le_pow)
                  clear * - ha; omega
              have hrem_lo : 3 ≤ Δ - p3 := by clear * - hDel_2454 hp3_le; omega
              have hrem_hi : Δ - p3 ≤ 1146 := by clear * - hDel_2454 hp3_1319; omega
              obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
              have hp3_notMem : p3 ∉ T := fun hmem =>
                hndvd_d1_p3 (dvd_trans (dvd_refl p3) (hA0_div p3 (hT hmem)).1)
              refine ⟨insert p3 T, Finset.insert_subset hp3_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
              rw [Finset.sum_insert hp3_notMem, hs]
              clear * - hDel_2454 hp3_le; omega
            · -- p2 = 1307, p3 ≥ 2452, Δ = 2454 ⇒ p1 = 1303, excluded exactly across all 5 exponent tuples
              have hp1_eq : p1 = 1303 := by
                have hle : p1 ≤ 1305 := by clear * - hp12 hp2_eq; omega
                interval_cases p1
                · rfl
                · norm_num at hp1_p
                · norm_num at hp1_p
              have hsig_2454 : 2304 * sigmaPE 1301 eQ * sigmaPE 1303 a1 * sigmaPE 1307 a2 * sigmaPE p3 a3 =
                  2 * (1155 * 1301 ^ eQ * 1303 ^ a1 * 1307 ^ a2 * p3 ^ a3) + 2454 := by
                have h1 : ∑ d ∈ n.divisors, d = 2 * n + 2454 := by
                  dsimp only [Δ] at hDel_2454
                  clear * - hAb_div hDel_2454; omega
                rw [hsig_eq, hn_eq, hp1_eq, hp2_eq] at h1
                exact h1
              have hexp5 : (eQ = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨
                  (eQ = 2 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 1) ∨
                  (eQ = 1 ∧ a1 = 2 ∧ a2 = 1 ∧ a3 = 1) ∨
                  (eQ = 1 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 1) ∨
                  (eQ = 1 ∧ a1 = 1 ∧ a2 = 1 ∧ a3 = 2) := by
                clear * - heQ_lo ha1_pos ha2_pos ha3_pos hexp_sum; omega
              exact False.elim (no_gap_2454_at_1303_1307 hexp5 hsig_2454)
          · have hp2_1319 : 1319 ≤ p2 := prime_ge_1319 hp2_p (by clear * - hp2_1307 hp2_eq; omega)
            have hrem_lo : 3 ≤ Δ - p2 := by clear * - hDel_2454 hp2_lt; omega
            have hrem_hi : Δ - p2 ≤ 1146 := by clear * - hDel_2454 hp2_1319; omega
            obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
            have hp2_notMem : p2 ∉ T := fun hmem =>
              hndvd_d1_p2 (dvd_trans (dvd_refl p2) (hA0_div p2 (hT hmem)).1)
            refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
            rw [Finset.sum_insert hp2_notMem, hs]
            clear * - hDel_2454 hp2_lt; omega
        · by_cases hp1_eq : p1 = 1303
          · have hb_eq : (p1 == 1303) = true := by rw [hp1_eq]; decide
            rw [if_pos hb_eq] at hup_band
            cases hup_band
          · have hb_ne : (p1 == 1303) = false := beq_false_of_ne hp1_eq
            rw [if_neg (by rw [hb_ne]; decide)] at hup_band hup_iv
            rw [Bool.and_eq_true] at hup_band
            have hDel_lo : 3038 ≤ Δ := of_decide_eq_true hup_band.1
            have hDel_hi : Δ ≤ p1 + 2455 := of_decide_eq_true hup_band.2
            obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hup_iv
            rw [Bool.and_eq_true] at hcond
            have hlo : iv.1 ≤ 1158 := of_decide_eq_true hcond.1
            have hhi : 2453 ≤ iv.2 := of_decide_eq_true hcond.2
            have hrem_lo : 1158 ≤ Δ - p2 := by clear * - hDel_lo hp2_lt; omega
            have hrem_hi : Δ - p2 ≤ 2453 := by clear * - hDel_hi hp12; omega
            obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
            have hp2_notMem : p2 ∉ T := fun hmem =>
              hndvd_d1_p2 (dvd_trans (dvd_refl p2) (hA0_div p2 (hT hmem)).1)
            refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
            rw [Finset.sum_insert hp2_notMem, hs]
            clear * - hDel_lo hp2_lt; omega
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff1303H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1.H3 :=
  Erdos470Cutoff1303H3.h3_proof
