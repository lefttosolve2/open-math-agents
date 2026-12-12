import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main 712761659eeb97345ccdfd321ea138a724625851, blob 0baa9f1ffec812b42b0e29e192d0f865336d1482);
-- reuses the audited pure-ℕ sigmaPE, merged interval-list coverage, and symmetric multiplicative
-- prime-power lifting framework from @bdolan02's checked cutoff-1461 sibling proof.

/-!
# Box Closure for `[(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)]` + 3 Primes ≥ 1455 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1327, 1, false)] 1455 3 (10 ^ 21)`.

## Proof structure (zero DFS / zero linear sweep)
1. **Exact prime-tail and exponent bounds:**
   First admissible tail primes satisfy `1459 ≤ p₁`, `1471 ≤ p₂`, `1481 ≤ p₃`, with minimum base
   `1155 · 1327 = 1,532,685`. The prefix ratio `(2304/1155) · (1327/1326)` forces strict ordered
   tail caps `p₁ < 1623` (`p₁ ∈ primes26`, the `26` primes in `[1459, 1621]`), `p₂ < 1722`,
   `p₃ < 2079`, and `2000 · Δ < n` where `Δ = σ(n) - 2n`. From `n < 10^21`,
   `(e₁₃₂₇, a₁) ∈ {(1, 1), (2, 1), (1, 2)}`, hence `1327^(e₁₃₂₇ - 1) · p₁^(a₁ - 1) ≤ 1621`.
   Moreover `12 ∣ 2304 ∣ σ(n)`, `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`.
2. **Certified 63-divisor subset `sub63 p₁` for all `26` primes `p₁ ∈ primes26`:**
   For each `p₁ ∈ primes26`, `sub63 p₁ = divs(1155) · {1, 1327, p₁} ∪ properDivs(1155) · {1327 · p₁}`
   is certified by exact merged interval lists (`≤ 15` intervals at every step) to satisfy:
   - `Nodup`, every `d ∈ sub63 p₁` is a proper divisor of `d₁ = 1155 · 1327 · p₁`,
   - `2,230,992,105 ≤ S₀` and `100 · d₁ ≤ 101 · S₀`,
   - `[3984, S₀ - 3984]` is covered,
   - every `t < 3984` with `t % 12 = 6` is covered except `(1487, 3966)`, `(1489, 3966)`, and `(1499, 3978)`,
     for which `[1158, 3960]` is covered (so `t - p₂ ∈ [1158, 3960]` lifts via `insert p₂ T`).
3. **Symmetric multiplicative lifting over `p₂^a₂` and `p₃^a₃`:**
   Lifting `A₀ = (sub63 p₁).toFinset` over `p₂^a₂` (`p₂ < 1722`) and `p₃^a₃` (`p₃ < 2079`) yields
   `A₂ ⊆ n.properDivisors` covering `[3984, S(A₂) - 3984]`. Since `2000 · Δ < n ≤ 1621 · d₁ · p₂^a₂ · p₃^a₃`
   and `100 · d₁ ≤ 101 · S₀`, we always have `Δ ≤ S(A₂) - 3984`. Combining `3984 ≤ Δ` and `Δ < 3984`
   shows `Δ` is always a subset sum of `n.properDivisors`, contradicting `n.Weird` by complement.
-/

namespace Erdos470Cutoff1455H2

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

/- ### Part 2: Exact tail prime caps, `2000 * Δ < n`, and exponent bound -/

private lemma prime_ge_1459 {p : ℕ} (hp : p.Prime) (h : 1455 ≤ p) : 1459 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1458 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1471 {p : ℕ} (hp : p.Prime) (h : 1461 ≤ p) : 1471 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1470 := by omega
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1481 {p : ℕ} (hp : p.Prime) (h : 1473 ≤ p) : 1481 ≤ p := by
  by_contra hlt
  have hle : p ≤ 1480 := by omega
  interval_cases p <;> norm_num at hp

private def primes26 : List ℕ :=
  [1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
   1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallDivs.any (fun d => decide (n % d = 0))

private lemma primes26_complete_aux :
    (List.range 164).all (fun i =>
      let p := 1459 + i
      primes26.contains p || hasSmallDiv p) = true := by decide

private lemma mem_primes26_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1459 ≤ p) (hhi : p < 1623) :
    p ∈ primes26 := by
  have hi : p - 1459 ∈ List.range 164 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes26_complete_aux (p - 1459) hi
  have heq : 1459 + (p - 1459) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exfalso
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_bounds : 2 ≤ d ∧ d ≤ 37 := by
      have : smallDivs.all (fun x => decide (2 ≤ x) && decide (x ≤ 37)) = true := by decide
      have hx := List.all_eq_true.mp this d hd_mem
      exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
        of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
    rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1326 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1327 * b1 * b2 * b3) := by
  have hQ : sigmaPE 1327 eQ * 1326 < 1327 ^ eQ * 1327 :=
    sigmaPE_mul_sub_lt_of_le (b := 1327) (by decide) le_rfl eQ
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1326 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1327 eQ * 1326) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1327 ^ eQ * 1327) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1327 * b1 * b2 * b3) := by ring

private lemma p1_lt_1623 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1623 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1623) (b2 := 1625) (b3 := 1627) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 2304 * 1327 * 1623 * 1625 * 1627 ≤
      2 * (1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155 := by norm_num
  set n := 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155) <
      (2 * n) * ((1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155) := by
    calc s * ((1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155)
        = s * (1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155 := by ring
      _ < n * (2304 * 1327 * 1623 * 1625 * 1627) := hlt
      _ ≤ n * (2 * (1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1326 * (1623 - 1) * (1625 - 1) * (1627 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_1722 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1459 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 1722 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1459) (b2 := 1722) (b3 := 1724) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega)
  have hconst : 2304 * 1327 * 1459 * 1722 * 1724 ≤
      2 * (1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155 := by norm_num
  set n := 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155) <
      (2 * n) * ((1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155) := by
    calc s * ((1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155)
        = s * (1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155 := by ring
      _ < n * (2304 * 1327 * 1459 * 1722 * 1724) := hlt
      _ ≤ n * (2 * (1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1326 * (1459 - 1) * (1722 - 1) * (1724 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_2079 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1459 ≤ p1) (hp2 : 1471 ≤ p2)
    (hAb : 2 * (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 2079 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1459) (b2 := 1471) (b3 := 2079) (by decide) (by decide) (by decide)
    hp1 hp2 (by omega)
  have hconst : 2304 * 1327 * 1459 * 1471 * 2079 ≤
      2 * (1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155 := by norm_num
  set n := 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155) <
      (2 * n) * ((1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155) := by
    calc s * ((1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155)
        = s * (1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155 := by ring
      _ < n * (2304 * 1327 * 1459 * 1471 * 2079) := hlt
      _ ≤ n * (2 * (1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1326 * (1459 - 1) * (1471 - 1) * (2079 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_2000_lt_4001n {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1459 ≤ p1) (hp2 : 1471 ≤ p2) (hp3 : 1481 ≤ p3) :
    2000 * (2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
      4001 * (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hlt := tail_ratio_bound (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3)
    (b1 := 1459) (b2 := 1471) (b3 := 1481) (by decide) (by decide) (by decide)
    hp1 hp2 hp3
  have hconst : 2000 * (2304 * 1327 * 1459 * 1471 * 1481) ≤
      4001 * (1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155 := by norm_num
  set n := 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : (2000 * s) * ((1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155) <
      (4001 * n) * ((1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155) := by
    calc (2000 * s) * ((1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155)
        = 2000 * (s * (1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155) := by ring
      _ < 2000 * (n * (2304 * 1327 * 1459 * 1471 * 1481)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (2000 * (2304 * 1327 * 1459 * 1471 * 1481)) := by ring
      _ ≤ n * (4001 * (1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (4001 * n) * ((1326 * (1459 - 1) * (1471 - 1) * (1481 - 1)) * 1155) := by ring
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
  (divs1155 ++ (divs1155.flatMap fun d => [d * 1327, d * p1]) ++
    divs1155Prop.map (· * (1327 * p1))).reverse

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub63 p1
  let S := L.sum
  let d1 := 1155 * 1327 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (100 * d1 ≤ 101 * S) &&
  decide (2230992105 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3984) && decide (S - 3984 ≤ iv.2)) &&
  (if p1 == 1487 || p1 == 1489 || p1 == 1499 then
    ivs.any (fun iv => decide (iv.1 ≤ 1158) && decide (3960 ≤ iv.2))
   else true) &&
  (List.range 332).all (fun k =>
    let t := 6 + 12 * k
    ((p1 == 1487 || p1 == 1489) && t == 3966) ||
    (p1 == 1499 && t == 3978) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all26_ok : primes26.all checkP1 = true := by decide +kernel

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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1327, eQ)]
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
  rcases hys with ⟨hp1_1455, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1327 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1327) eQ
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp1_1459 : 1459 ≤ p1 := prime_ge_1459 hp1_p hp1_1455
  have hp2_1471 : 1471 ≤ p2 := prime_ge_1471 hp2_p (by omega)
  have hp3_1481 : 1481 ≤ p3 := prime_ge_1481 hp3_p (by omega)
  have hAb_raw : 2 * (1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1327 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 1623 := p1_lt_1623 hp12 hp23 hAb_raw
  have hp2_lt : p2 < 1722 := p2_lt_1722 hp1_1459 hp23 hAb_raw
  have hp3_lt : p3 < 2079 := p3_lt_2079 hp1_1459 hp2_1471 hAb_raw
  have hp1_mem : p1 ∈ primes26 := mem_primes26_of_prime hp1_p hp1_1459 hp1_lt
  have hp1_le_1621 : p1 ≤ 1621 := by
    have hle : primes26.all (fun x => decide (x ≤ 1621)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle p1 hp1_mem)
  -- Bound 1327^(eQ - 1) * p1^(a1 - 1) ≤ 1621 from n < 10^21
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hQ_le_pow : 1327 ≤ 1327 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1327) heQ_lo
  have heQ_le2 : eQ ≤ 2 := by
    by_contra hgt
    have hq3 : 1327 ^ 3 ≤ 1327 ^ eQ := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1327 ^ 3 * 1459 * 1471 * 1481 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        (le_trans hp1_1459 hp1_le_pow)) (le_trans hp2_1471 hp2_le_pow)) (le_trans hp3_1481 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1327 ^ 3 * 1459 * 1471 * 1481 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have ha3 : 1459 ^ 3 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_1459 3) (Nat.pow_le_pow_right hp1_p.pos (by omega))
    have h1 : 1155 * 1327 * 1459 ^ 3 * 1471 * 1481 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hQ_le_pow)
        ha3) (le_trans hp2_1471 hp2_le_pow)) (le_trans hp3_1481 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1327 * 1459 ^ 3 * 1471 * 1481 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (eQ = 2 ∧ a1 = 2) := by
    rintro ⟨heQ2, ha12⟩
    have ha2 : 1459 ^ 2 ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_1459 2
    have h1 : 1155 * 1327 ^ 2 * 1459 ^ 2 * 1471 * 1481 ≤ n := by
      rw [hn_eq, heQ2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1327 ^ 2)) ha2)
        (le_trans hp2_1471 hp2_le_pow)) (le_trans hp3_1481 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1327 ^ 2 * 1459 ^ 2 * 1471 * 1481 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hextra_le : 1327 ^ (eQ - 1) * p1 ^ (a1 - 1) ≤ 1621 := by
    have : (eQ = 1 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 1) ∨ (eQ = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num
    · norm_num
    · simpa using hp1_le_1621
  -- Modular congruence Δ % 12 = 6 and upper bound 2000 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1327))).mul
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
  have h2000_Del : 2000 * Δ < n := by
    have h := sigma_mul_2000_lt_4001n (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3)
      hp1_1459 hp2_1471 hp3_1481
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub63 p1 from all26_ok
  have hck := List.all_eq_true.mp all26_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub63 p1
  set S0 := L0.sum
  set d1 := 1155 * 1327 * p1
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hratio_b⟩, hS0_b⟩, hmain_iv⟩, hbdry_iv⟩, hsmall_all⟩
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
  have hS0_ge : 2230992105 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 3984 ≤ t → t ≤ (∑ d ∈ A0, d) - 3984 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3984 := of_decide_eq_true hcond.1
    have hhi : S0 - 3984 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ 1155 * 1327 ^ eQ * p1 ^ a1 := by
    have hQ_eq : 1327 ^ eQ = 1327 * 1327 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by clear * - heQ_lo; omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by clear * - ha1_pos; omega, pow_succ']
    refine ⟨1327 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ 1155 * 1327 ^ eQ * p1 ^ a1 :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 1327) eQ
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
      have h1 : d < 1155 * 1327 ^ eQ * p1 ^ a1 := lt_of_lt_of_le hd_lt hd1_le_base
      have h2 : 1155 * 1327 ^ eQ * p1 ^ a1 ≤ 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
      exact lt_of_lt_of_le h1 h2
  -- Prove ¬ p2 ∣ d1 and ¬ p3 ∣ d1
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := by
    intro hd
    dsimp only [d1] at hd
    rcases hp2_p.dvd_mul.mp hd with h1 | hp1d
    · rcases hp2_p.dvd_mul.mp h1 with h1155 | h1327
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) h1327; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hp1d; omega
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := by
    intro hd
    dsimp only [d1] at hd
    rcases hp3_p.dvd_mul.mp hd with h1 | hp1d
    · rcases hp3_p.dvd_mul.mp h1 with h1155 | h1327
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) h1327; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hp1d; omega
  -- Main case split: Δ ≥ 3984 (lifted interval) vs Δ < 3984 (sub63 + single p2 shift)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3984 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 3984 + p2 * 3984 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1471; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2230992105 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3984 + p3 * 3984 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1481; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_trans hx_dvd hd1_dvd_base)
            (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_eq]
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have h2 : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ a3 := by
            have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
              Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
            have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
            exact lt_of_lt_of_le ha hb
          have h3 : d1 * p2 ^ a2 * p3 ^ a3 ≤ 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd1_le_base)
          exact lt_of_lt_of_le h2 h3
      have hS2_eq : ∑ d ∈ A2, d = S0 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [hA2_sum, hA1_sum, hA0_sum]
      have hS2_ge : 2230992105 ≤ ∑ d ∈ A2, d := by
        rw [hS2_eq]
        have hpos : 0 < sigmaPE p2 a2 * sigmaPE p3 a3 := Nat.mul_pos (sigmaPE_pos p2 a2) (sigmaPE_pos p3 a3)
        rw [mul_assoc]; exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 hpos)
      have hn_le_S2 : 100 * n ≤ 163721 * (∑ d ∈ A2, d) := by
        have hbase_le : 1155 * 1327 ^ eQ * p1 ^ a1 ≤ 1621 * d1 := by
          have hQ_eq : 1327 ^ eQ = 1327 * 1327 ^ (eQ - 1) := by
            conv_lhs => rw [show eQ = (eQ - 1) + 1 by clear * - heQ_lo; omega, pow_succ']
          have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
            conv_lhs => rw [show a1 = (a1 - 1) + 1 by clear * - ha1_pos; omega, pow_succ']
          have heq : 1155 * 1327 ^ eQ * p1 ^ a1 = (1327 ^ (eQ - 1) * p1 ^ (a1 - 1)) * d1 := by
            dsimp only [d1]; rw [hQ_eq, hp1_eq]; ring
          rw [heq]; exact Nat.mul_le_mul_right d1 hextra_le
        have h1 : n ≤ 1621 * d1 * p2 ^ a2 * p3 ^ a3 := by
          rw [hn_eq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbase_le)
        have h2 : 100 * (1621 * d1 * p2 ^ a2 * p3 ^ a3) ≤ 163721 * (S0 * p2 ^ a2 * p3 ^ a3) := by
          calc 100 * (1621 * d1 * p2 ^ a2 * p3 ^ a3)
              = 1621 * (100 * d1) * (p2 ^ a2 * p3 ^ a3) := by ring
            _ ≤ 1621 * (101 * S0) * (p2 ^ a2 * p3 ^ a3) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1621 hratio)
            _ = 163721 * (S0 * p2 ^ a2 * p3 ^ a3) := by ring
        have h3 : S0 * p2 ^ a2 * p3 ^ a3 ≤ S0 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left S0 (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3)
        rw [hS2_eq]
        exact le_trans (Nat.mul_le_mul_left 100 h1) (le_trans h2 (Nat.mul_le_mul_left 163721 h3))
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3984 := by
        rw [← hA2_sum]; clear * - h2000_Del hn_le_S2 hS2_ge; omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3984 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 332 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Boundary exception: ((p1 = 1487 ∨ p1 = 1489) ∧ Δ = 3966) ∨ (p1 = 1499 ∧ Δ = 3978)
        have hcase : ((p1 = 1487 ∨ p1 = 1489) ∧ Δ = 3966) ∨ (p1 = 1499 ∧ Δ = 3978) := by
          rcases Bool.or_eq_true_iff.mp hexcept with h1 | h2
          · rw [Bool.and_eq_true] at h1
            rcases Bool.or_eq_true_iff.mp h1.1 with h87 | h89
            · exact Or.inl ⟨Or.inl (of_decide_eq_true h87), of_decide_eq_true h1.2⟩
            · exact Or.inl ⟨Or.inr (of_decide_eq_true h89), of_decide_eq_true h1.2⟩
          · rw [Bool.and_eq_true] at h2
            exact Or.inr ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩
        have hcond_bdry : (p1 == 1487 || p1 == 1489 || p1 == 1499) = true := by
          rcases hcase with ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        rw [if_pos hcond_bdry] at hbdry_iv
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hbdry_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 1158 := of_decide_eq_true hcond.1
        have hhi : 3960 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 1158 ≤ Δ - p2 := by
          rcases hcase with ⟨rfl | rfl, hD⟩ | ⟨rfl, hD⟩ <;> (clear * - hp12 hp2_lt hD; omega)
        have hrem_hi : Δ - p2 ≤ 3960 := by
          rcases hcase with ⟨rfl | rfl, hD⟩ | ⟨rfl, hD⟩ <;> (clear * - hp12 hp2_lt hD; omega)
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p2) (le_trans hlo hrem_lo) (le_trans hrem_hi hhi)
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (dvd_trans (dvd_refl p2) (hA0_div p2 (hT hmem)).1)
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          refine ⟨?_, ?_⟩
          · rw [hn_eq]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _
          · rw [hn_eq]
            have h1 : 1 * p2 * 1 < 1155 * 1327 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
              have hpre : 1 < 1155 * 1327 ^ eQ * p1 ^ a1 := by
                have hq := pow_pos (by decide : 0 < 1327) eQ
                have hp := pow_pos hp1_p.pos a1
                have h3 : 1155 * 1 * 1 ≤ 1155 * 1327 ^ eQ * p1 ^ a1 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq) hp
                clear * - h3; omega
              have hp3pos : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
              have ha : 1 * p2 < (1155 * 1327 ^ eQ * p1 ^ a1) * p2 ^ a2 :=
                lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp2_p.pos)
                  (Nat.mul_le_mul_left _ hp2_le_pow)
              exact lt_of_lt_of_le (by simpa using ha) (Nat.le_mul_of_pos_right _ hp3pos)
            clear * - h1; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        rcases hcase with ⟨_, hD⟩ | ⟨_, hD⟩ <;> (clear * - hp2_lt hD; omega)
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Cutoff1455H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 :=
  Erdos470Cutoff1455H2.h2_proof
