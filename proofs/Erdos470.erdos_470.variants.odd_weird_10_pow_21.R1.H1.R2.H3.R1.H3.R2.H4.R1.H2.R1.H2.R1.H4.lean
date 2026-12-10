import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H4:
-- hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main 7ebe19fa7d2184871fe587921ecf02cd57f8a239, blob 91455a6b9d3ba41ba91698fdc4e6378a05979c11);
-- adapts Math Neon 3's certified interval-coverage, symmetric prime-power lifting, and exact last-prime
-- elimination framework.

/-!
# Box Closure for `[(3, 3, true), (7, 1, true), (13, 2, true), (19, 1, true), (29, 1, false)]` + 3 Primes ≥ 735 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1.H4`:
`closes [(3, 3, true), (7, 1, true), (13, 2, true), (19, 1, true), (29, 1, false)] 735 3 (10 ^ 21)`.

## Proof structure
Let `M_fix = 3^3 · 7 · 13^2 · 19 = 606,879` with `σ(M_fix) = 40 · 8 · 183 · 20 = 1,171,200`
(so `12 ∣ σ(n)` and `27 ∣ n`), and `Δ = σ(n) - 2n`.
1. **Large excess (`Δ ≥ 19`) — closed uniformly across all `(e29, a1, a2, a3)`:**
   The fixed 47-element proper-divisor set `properDivs(M_fix)` (`S₀ = 564,321`, `M_fix ≤ 2 · S₀`,
   `≤ 9` merged intervals) covers `[19, 564302]`. Since `p1 < 4989` (from abundance),
   `p2 < 277286`, `p3 < 103482436` (from `n < 10^21`), and `145 · Δ < n`, four symmetric
   prime-power lifts (`29^e29`, `p1^a1`, `p2^a2`, `p3^a3`) produce `A₄ ⊆ n.properDivisors`
   covering `[19, S(A₄) - 19]` with `n ≤ 2 · S(A₄)` and `Δ ≤ S(A₄) - 19`, contradicting `n.Weird`.
2. **Small excess (`Δ < 19`) — reduced to `Δ = 18` and `e29 ∈ {1, 3}`:**
   `12 ∣ σ(n)`, `3 ∣ n`, and `Odd n` give `Δ % 12 = 6`, so `Δ ∈ {6, 18}`.
   - `e29 ≥ 4` is excluded by proper-divisor deficiency of `M_fix · 29^e29 · p1^a1 · p2^a2`
     (which forces `1663 ≤ p1`, `3326 ≤ p2`, `3328 ≤ p3`, whence `n ≥ 7.90 × 10^21 > 10^21`).
   - `e29 = 2` gives `13 ∣ 871 = σ(29^2)` and `13 ∣ n`, so `13 ∣ Δ`, contradicting `Δ ∈ {6, 18}`.
   - `e29 ∈ {1, 3}` gives `9 ∣ σ(M_fix · 29^e29) ∣ σ(n)` and `9 ∣ n`, so `9 ∣ Δ`, ruling out `Δ = 6`.
3. **Exact last-prime elimination for `Δ = 18`, `e29 ∈ {1, 3}`:**
   Since `27 ∣ n` and `Δ = 18`, `¬ 27 ∣ σ(n)`, forcing `¬ 3 ∣ σ(p_i^a_i)` (`p_i % 3 = 1` when `a_i = 1`,
   `p_i % 3 = 2` when `a_i = 2`). Proper-divisor deficiency of `m = n / p3^a3` and `n < 10^21`
   restrict `(e29, a1, a2, a3)` to `e29 = 3, (1, 1, 1)` (`1660 ≤ p1 < 4073`, `3319 ≤ p2 < 6380`) and
   `e29 = 1, (a1, a2, a3) ∈ {(1,1,1), (1,1,2), (2,1,1), (1,2,1)}` (`739 ≤ p1 < 1674`, `1118 ≤ p2 < 4579`).
   Setting `D = 2m - σ(m) > 0`, `a3 = 1` forces `D · p3 = σ(m) - 18` while `a3 = 2` forces
   `σ(m) < D · p3 < σ(m) + D`, uniquely pinning `p3 = σ(m) / D + 1`. Sharded kernel checks verify
   zero integer solutions across all admissible `(p1, p2)` pairs.
-/

namespace Erdos470Cutoff735Base29H4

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




/- ### Part 2: Small-divisor primality sieve, abundance caps, and exponent lemmas -/

private def smallDivs79 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79]

private def hasSmallDiv79 (n : ℕ) : Bool :=
  smallDivs79.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv79 {p : ℕ} (hp : p.Prime) (hgt : 79 < p)
    (hdiv : hasSmallDiv79 p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 79 := by
    have : smallDivs79.all (fun x => decide (2 ≤ x) && decide (x ≤ 79)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_739 {p : ℕ} (hp : p.Prime) (h : 735 ≤ p) : 739 ≤ p := by
  by_contra hlt
  have hall : (List.range 4).all (fun i => hasSmallDiv79 (735 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 735) (List.mem_range.mpr (by omega))
  rw [show 735 + (p - 735) = p by omega] at hi
  exact not_prime_of_hasSmallDiv79 hp (by omega) hi

private lemma prime_ge_743 {p : ℕ} (hp : p.Prime) (h : 741 ≤ p) : 743 ≤ p := by
  by_contra hlt
  have hall : (List.range 2).all (fun i => hasSmallDiv79 (741 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 741) (List.mem_range.mpr (by omega))
  rw [show 741 + (p - 741) = p by omega] at hi
  exact not_prime_of_hasSmallDiv79 hp (by omega) hi

private lemma prime_ge_751 {p : ℕ} (hp : p.Prime) (h : 745 ≤ p) : 751 ≤ p := by
  by_contra hlt
  have hall : (List.range 6).all (fun i => hasSmallDiv79 (745 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 745) (List.mem_range.mpr (by omega))
  rw [show 745 + (p - 745) = p by omega] at hi
  exact not_prime_of_hasSmallDiv79 hp (by omega) hi

private lemma sigmaPE_ge_add_one {p a : ℕ} (ha : 1 ≤ a) :
    p ^ a + p ^ (a - 1) ≤ sigmaPE p a := by
  cases a with
  | zero => omega
  | succ k =>
    simp only [sigmaPE, Nat.add_sub_cancel]
    have h := sigmaPE_ge_pow p k
    omega

private lemma sigmaPE_mul_ge_of_le {p b a : ℕ} (ha : 1 ≤ a) (hpb : p ≤ b) :
    p ^ a * (b + 1) ≤ sigmaPE p a * b := by
  have h1 : p ^ a + p ^ (a - 1) ≤ sigmaPE p a := sigmaPE_ge_add_one ha
  have h2 : p * p ^ (a - 1) = p ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
  have h3 : p ^ a * (b + 1) ≤ (p ^ a + p ^ (a - 1)) * b := by
    have h4 : p ^ a ≤ p ^ (a - 1) * b := by
      rw [← h2]; rw [mul_comm p (p ^ (a - 1))]; exact Nat.mul_le_mul_left _ hpb
    calc p ^ a * (b + 1) = p ^ a * b + p ^ a := by ring
      _ ≤ p ^ a * b + p ^ (a - 1) * b := Nat.add_le_add_left h4 _
      _ = (p ^ a + p ^ (a - 1)) * b := by ring
  exact le_trans h3 (Nat.mul_le_mul_right b h1)

private lemma sigmaPE_ge_ratio_base {p e0 e : ℕ} (he : e0 ≤ e) :
    sigmaPE p e0 * p ^ e ≤ sigmaPE p e * p ^ e0 := by
  induction he with
  | refl => exact le_refl _
  | @step k hk ih =>
    have hsucc : sigmaPE p (k + 1) = 1 + p * sigmaPE p k := sigmaPE_succ_eq p k
    have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    rw [hsucc, hpow]
    calc sigmaPE p e0 * (p * p ^ k) = p * (sigmaPE p e0 * p ^ k) := by ring
      _ ≤ p * (sigmaPE p k * p ^ e0) := Nat.mul_le_mul_left p ih
      _ ≤ (1 + p * sigmaPE p k) * p ^ e0 := by
        have : p * (sigmaPE p k * p ^ e0) = (p * sigmaPE p k) * p ^ e0 := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

private lemma tail_ratio_bound {e29 p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (28 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 606879 <
    (606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (1171200 * 29 * b1 * b2 * b3) := by
  have hQ : sigmaPE 29 e29 * 28 < 29 ^ e29 * 29 :=
    sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) le_rfl e29
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 1171200 * 606879)
  calc (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (28 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 606879
      = (1171200 * 606879) * ((((sigmaPE 29 e29 * 28) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (1171200 * 606879) * ((((29 ^ e29 * 29) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (1171200 * 29 * b1 * b2 * b3) := by ring

private lemma p1_lt_4989 {e29 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 4989 := by
  by_contra hge
  have hlt := tail_ratio_bound (e29 := e29) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 4989) (b2 := 4991) (b3 := 4993) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 1171200 * 29 * 4989 * 4991 * 4993 ≤
      2 * (28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879 := by norm_num
  set n := 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879) <
      (2 * n) * ((28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879) := by
    calc s * ((28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879)
        = s * (28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879 := by ring
      _ < n * (1171200 * 29 * 4989 * 4991 * 4993) := hlt
      _ ≤ n * (2 * (28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((28 * (4989 - 1) * (4991 - 1) * (4993 - 1)) * 606879) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_145_lt_291n {e29 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 739 ≤ p1) (hp2 : 743 ≤ p2) (hp3 : 751 ≤ p3) :
    145 * (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
      291 * (606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hlt := tail_ratio_bound (e29 := e29) (a1 := a1) (a2 := a2) (a3 := a3)
    (b1 := 739) (b2 := 743) (b3 := 751) (by decide) (by decide) (by decide)
    hp1 hp2 hp3
  have hconst : 145 * (1171200 * 29 * 739 * 743 * 751) ≤
      291 * (28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879 := by norm_num
  set n := 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : (145 * s) * ((28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879) <
      (291 * n) * ((28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879) := by
    calc (145 * s) * ((28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879)
        = 145 * (s * (28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879) := by ring
      _ < 145 * (n * (1171200 * 29 * 739 * 743 * 751)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (145 * (1171200 * 29 * 739 * 743 * 751)) := by ring
      _ ≤ n * (291 * (28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879) := Nat.mul_le_mul_left _ hconst
      _ = (291 * n) * ((28 * (739 - 1) * (743 - 1) * (751 - 1)) * 606879) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma e1_tail_ratio_bound {p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      ((b1 - 1) * (b2 - 1) * (b3 - 1)) * 17599491 <
    (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (35136000 * b1 * b2 * b3) := by
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 35136000 * 17599491)
  calc (35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        ((b1 - 1) * (b2 - 1) * (b3 - 1)) * 17599491
      = (35136000 * 17599491) * (((sigmaPE p1 a1 * (b1 - 1)) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (35136000 * 17599491) * (((p1 ^ a1 * b1) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (35136000 * b1 * b2 * b3) := by ring

private lemma e1_p1_lt_1674 {p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1674 := by
  by_contra hge
  have hlt := e1_tail_ratio_bound (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1674) (b2 := 1676) (b3 := 1678) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 35136000 * 1674 * 1676 * 1678 ≤
      2 * ((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491 := by norm_num
  set n := 17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * (((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491) <
      (2 * n) * (((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491) := by
    calc s * (((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491)
        = s * ((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491 := by ring
      _ < n * (35136000 * 1674 * 1676 * 1678) := hlt
      _ ≤ n * (2 * ((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * (((1674 - 1) * (1676 - 1) * (1678 - 1)) * 17599491) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma e1_p2_lt_4579 {p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 739 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 4579 := by
  by_contra hge
  have hlt := e1_tail_ratio_bound (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 739) (b2 := 4579) (b3 := 4581) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega)
  have hconst : 35136000 * 739 * 4579 * 4581 ≤
      2 * ((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491 := by norm_num
  set n := 17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * (((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491) <
      (2 * n) * (((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491) := by
    calc s * (((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491)
        = s * ((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491 := by ring
      _ < n * (35136000 * 739 * 4579 * 4581) := hlt
      _ ≤ n * (2 * ((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * (((739 - 1) * (4579 - 1) * (4581 - 1)) * 17599491) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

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




private def divsFix : List ℕ :=
  [1, 3, 7, 9, 13, 19, 21, 27, 39, 57,
   63, 91, 117, 133, 169, 171, 189, 247, 273, 351,
   399, 507, 513, 741, 819, 1183, 1197, 1521, 1729, 2223,
   2457, 3211, 3549, 3591, 4563, 5187, 6669, 9633, 10647, 15561,
   22477, 28899, 31941, 46683, 67431, 86697, 202293].reverse

private def checkFix : Bool :=
  let S := divsFix.sum
  nodupBool divsFix &&
  divsFix.all (fun d => decide (606879 % d = 0) && decide (d < 606879)) &&
  decide (S = 564321) &&
  (subsetSumIvs divsFix).any (fun iv => decide (iv.1 ≤ 19) && decide (S - 19 ≤ iv.2))

private lemma checkFix_ok : checkFix = true := by decide +kernel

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


/- ### Part 5: Sharded exact last-prime elimination for `Δ = 18` (`e29 ∈ {1, 3}`) -/

private def pE1P1M1_0 : List ℕ :=
  [739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937,
   967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129,
   1153, 1171, 1201]

private def pE1P1M1_1 : List ℕ :=
  [1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447,
   1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657,
   1663, 1669]

private def pE1P1M1 : List ℕ := pE1P1M1_0 ++ pE1P1M1_1

private def pE1P1M2_0 : List ℕ :=
  [743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941,
   947, 953, 971, 977, 983, 1013, 1019, 1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151,
   1163, 1181, 1187, 1193]

private def pE1P1M2_1 : List ℕ :=
  [1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427,
   1433, 1439, 1451, 1481, 1487, 1493, 1499, 1511, 1523, 1553, 1559, 1571, 1583, 1601, 1607,
   1613, 1619, 1637, 1667]

private def pE1P1M2 : List ℕ := pE1P1M2_0 ++ pE1P1M2_1

private def pE1P2M1 : List ℕ :=
  [1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327,
   1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579,
   1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777,
   1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017,
   2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269,
   2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521,
   2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731,
   2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037,
   3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271,
   3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511,
   3517, 3529, 3541, 3547, 3559, 3571, 3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691, 3697,
   3709, 3727, 3733, 3739, 3769, 3793, 3823, 3847, 3853, 3877, 3889, 3907, 3919, 3931, 3943,
   3967, 4003, 4021, 4027, 4051, 4057, 4093, 4099, 4111, 4129, 4153, 4159, 4177, 4201, 4219,
   4231, 4243, 4261, 4273, 4297, 4327, 4339, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513,
   4519, 4549, 4561, 4567]

private def pE1P2M2 : List ℕ :=
  [1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259, 1277, 1283, 1289, 1301, 1307, 1319,
   1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499, 1511, 1523, 1553,
   1559, 1571, 1583, 1601, 1607, 1613, 1619, 1637, 1667, 1697, 1709, 1721, 1733, 1787, 1811,
   1823, 1847, 1871, 1877, 1889, 1901, 1907, 1913, 1931, 1949, 1973, 1979, 1997, 2003, 2027,
   2039, 2063, 2069, 2081, 2087, 2099, 2111, 2129, 2141, 2153, 2207, 2213, 2237, 2243, 2267,
   2273, 2297, 2309, 2333, 2339, 2351, 2357, 2381, 2393, 2399, 2411, 2417, 2423, 2441, 2447,
   2459, 2477, 2531, 2543, 2549, 2579, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699,
   2711, 2729, 2741, 2753, 2777, 2789, 2801, 2819, 2837, 2843, 2861, 2879, 2897, 2903, 2909,
   2927, 2939, 2957, 2963, 2969, 2999, 3011, 3023, 3041, 3083, 3089, 3119, 3137, 3167, 3191,
   3203, 3209, 3221, 3251, 3257, 3299, 3323, 3329, 3347, 3359, 3371, 3389, 3407, 3413, 3449,
   3461, 3467, 3491, 3527, 3533, 3539, 3557, 3581, 3593, 3617, 3623, 3659, 3671, 3677, 3701,
   3719, 3761, 3767, 3779, 3797, 3803, 3821, 3833, 3851, 3863, 3881, 3911, 3917, 3923, 3929,
   3947, 3989, 4001, 4007, 4013, 4019, 4049, 4073, 4079, 4091, 4127, 4133, 4139, 4157, 4211,
   4217, 4229, 4241, 4253, 4259, 4271, 4283, 4289, 4337, 4349, 4373, 4391, 4397, 4409, 4421,
   4451, 4457, 4463, 4481, 4493, 4517, 4523, 4547]

private def pE3P1M1_0 : List ℕ :=
  [1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861,
   1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113,
   2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341,
   2347, 2371, 2377, 2383, 2389, 2437]

private def pE3P1M1_1 : List ℕ :=
  [2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689,
   2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953,
   2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217,
   3229, 3253, 3259, 3271, 3301]

private def pE3P1M1_2 : List ℕ :=
  [3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517,
   3529, 3541, 3547, 3559, 3571, 3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691, 3697, 3709,
   3727, 3733, 3739, 3769, 3793, 3823, 3847, 3853, 3877, 3889, 3907, 3919, 3931, 3943, 3967,
   4003, 4021, 4027, 4051, 4057]

private def pE3P1M1 : List ℕ := pE3P1M1_0 ++ pE3P1M1_1 ++ pE3P1M1_2

private def pE3P2M1 : List ℕ :=
  [3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541,
   3547, 3559, 3571, 3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691, 3697, 3709, 3727, 3733,
   3739, 3769, 3793, 3823, 3847, 3853, 3877, 3889, 3907, 3919, 3931, 3943, 3967, 4003, 4021,
   4027, 4051, 4057, 4093, 4099, 4111, 4129, 4153, 4159, 4177, 4201, 4219, 4231, 4243, 4261,
   4273, 4297, 4327, 4339, 4357, 4363, 4423, 4441, 4447, 4483, 4507, 4513, 4519, 4549, 4561,
   4567, 4591, 4597, 4603, 4621, 4639, 4651, 4657, 4663, 4723, 4729, 4759, 4783, 4789, 4801,
   4813, 4831, 4861, 4903, 4909, 4933, 4951, 4957, 4969, 4987, 4993, 4999, 5011, 5023, 5059,
   5077, 5101, 5107, 5113, 5119, 5167, 5179, 5197, 5209, 5227, 5233, 5281, 5323, 5347, 5407,
   5413, 5419, 5431, 5437, 5443, 5449, 5479, 5503, 5521, 5527, 5557, 5563, 5569, 5581, 5623,
   5641, 5647, 5653, 5659, 5683, 5689, 5701, 5737, 5743, 5749, 5779, 5791, 5821, 5827, 5839,
   5851, 5857, 5869, 5881, 5923, 5953, 6007, 6037, 6043, 6067, 6073, 6079, 6091, 6121, 6133,
   6151, 6163, 6199, 6211, 6217, 6229, 6247, 6271, 6277, 6301, 6337, 6343, 6361, 6367, 6373,
   6379]

private lemma complete_6step (lo count : ℕ) (ps : List ℕ)
    (h : (List.range count).all (fun k =>
      let p := lo + 6 * k
      ps.contains p || hasSmallDiv79 p) = true)
    {p : ℕ} (hp : p.Prime) (hgt : 79 < p)
    (hlo : lo ≤ p) (hhi : p < lo + 6 * count) (hmod : (p - lo) % 6 = 0) :
    p ∈ ps := by
  have hk : (p - lo) / 6 ∈ List.range count := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp h ((p - lo) / 6) hk
  have heq : lo + 6 * ((p - lo) / 6) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv79 hp hgt hdiv)

private lemma mod6_1_ge {lo p : ℕ} (hodd : Odd p) (hm3 : p % 3 = 1)
    (hlo : lo - 5 ≤ p) (hlo1 : lo % 6 = 1) :
    lo ≤ p ∧ (p - lo) % 6 = 0 := by
  rcases hodd with ⟨u, hu⟩; omega

private lemma mod6_5_ge {lo p : ℕ} (hodd : Odd p) (hm3 : p % 3 = 2)
    (hlo : lo - 5 ≤ p) (hlo5 : lo % 6 = 5) :
    lo ≤ p ∧ (p - lo) % 6 = 0 := by
  rcases hodd with ⟨u, hu⟩; omega

private lemma e1_p1_m1_aux : (List.range 156).all (fun k => let p := 739 + 6 * k; pE1P1M1.contains p || hasSmallDiv79 p) = true := by decide +kernel
private lemma e1_p1_m2_aux : (List.range 156).all (fun k => let p := 743 + 6 * k; pE1P1M2.contains p || hasSmallDiv79 p) = true := by decide +kernel
private lemma e1_p2_m1_aux : (List.range 576).all (fun k => let p := 1123 + 6 * k; pE1P2M1.contains p || hasSmallDiv79 p) = true := by decide +kernel
private lemma e1_p2_m2_aux : (List.range 577).all (fun k => let p := 1121 + 6 * k; pE1P2M2.contains p || hasSmallDiv79 p) = true := by decide +kernel
private lemma e3_p1_m1_aux : (List.range 402).all (fun k => let p := 1663 + 6 * k; pE3P1M1.contains p || hasSmallDiv79 p) = true := by decide +kernel
private lemma e3_p2_m1_aux : (List.range 511).all (fun k => let p := 3319 + 6 * k; pE3P2M1.contains p || hasSmallDiv79 p) = true := by decide +kernel

private def noA3_1 (M S p1 sp1 p2 sp2 : ℕ) (a1 a2 : ℕ) : Bool :=
  let m := M * p1 ^ a1 * p2 ^ a2
  let sm := S * sp1 * sp2
  if decide (sm < 2 * m) && decide (m * (p2 + 2) < LIMIT) then
    let D := 2 * m - sm
    decide ((sm - 18) % D ≠ 0) ||
    let p3 := (sm - 18) / D
    decide (p3 ≤ p2) || decide (LIMIT ≤ m * p3)
  else true

private def noA3_2 (M S p1 p2 : ℕ) : Bool :=
  let m := M * p1 * p2
  let sm := S * (p1 + 1) * (p2 + 1)
  if decide (sm < 2 * m) && decide (m * (p2 + 2) ^ 2 < LIMIT) then
    let D := 2 * m - sm
    let q := sm / D + 1
    decide (D * q * q ≠ sm * (q + 1) - 18) ||
    decide (q ≤ p2) || decide (LIMIT ≤ m * q * q)
  else true

private def checkE1_11 (ps1 : List ℕ) : Bool :=
  ps1.all fun p1 =>
    pE1P2M1.all fun p2 =>
      if decide (p1 < p2) then
        noA3_1 17599491 35136000 p1 (p1 + 1) p2 (p2 + 1) 1 1 &&
        noA3_2 17599491 35136000 p1 p2
      else true

private def checkE1_21 (ps1 : List ℕ) : Bool :=
  ps1.all fun p1 =>
    pE1P2M1.all fun p2 =>
      if decide (p1 < p2) then
        noA3_1 17599491 35136000 p1 (p1 ^ 2 + p1 + 1) p2 (p2 + 1) 2 1
      else true

private def checkE1_12 (ps1 : List ℕ) : Bool :=
  ps1.all fun p1 =>
    pE1P2M2.all fun p2 =>
      if decide (p1 < p2) then
        noA3_1 17599491 35136000 p1 (p1 + 1) p2 (p2 ^ 2 + p2 + 1) 1 2
      else true

private def checkE3_11 (ps1 : List ℕ) : Bool :=
  ps1.all fun p1 =>
    pE3P2M1.all fun p2 =>
      if decide (p1 < p2) then
        noA3_1 14801171931 29584512000 p1 (p1 + 1) p2 (p2 + 1) 1 1
      else true

private lemma ok_e1_11_0 : checkE1_11 pE1P1M1_0 = true := by decide +kernel
private lemma ok_e1_11_1 : checkE1_11 pE1P1M1_1 = true := by decide +kernel
private lemma ok_e1_21_0 : checkE1_21 pE1P1M2_0 = true := by decide +kernel
private lemma ok_e1_21_1 : checkE1_21 pE1P1M2_1 = true := by decide +kernel
private lemma ok_e1_12_0 : checkE1_12 pE1P1M1_0 = true := by decide +kernel
private lemma ok_e1_12_1 : checkE1_12 pE1P1M1_1 = true := by decide +kernel
private lemma ok_e3_11_0 : checkE3_11 pE3P1M1_0 = true := by decide +kernel
private lemma ok_e3_11_1 : checkE3_11 pE3P1M1_1 = true := by decide +kernel
private lemma ok_e3_11_2 : checkE3_11 pE3P1M1_2 = true := by decide +kernel

private lemma contra_of_noA3_1 {M S p1 sp1 p2 sp2 a1 a2 p3 : ℕ}
    (hchk : noA3_1 M S p1 sp1 p2 sp2 a1 a2 = true)
    (hdef : S * sp1 * sp2 < 2 * (M * p1 ^ a1 * p2 ^ a2))
    (hp23 : p2 + 2 ≤ p3)
    (hnlt : M * p1 ^ a1 * p2 ^ a2 * p3 < LIMIT)
    (heq : S * sp1 * sp2 * (p3 + 1) = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3) + 18) : False := by
  set m := M * p1 ^ a1 * p2 ^ a2
  set sm := S * sp1 * sp2
  have hmlt : m * (p2 + 2) < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left m hp23) hnlt
  dsimp only [noA3_1] at hchk
  change (if decide (sm < 2 * m) && decide (m * (p2 + 2) < LIMIT) then _ else true) = true at hchk
  rw [if_pos (by simp [hdef, hmlt])] at hchk
  set D := 2 * m - sm
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp3 : D * p3 = sm - 18 := by
    have h1 : D * p3 + sm * p3 = 2 * m * p3 := by
      have : D + sm = 2 * m := by dsimp only [D]; omega
      calc D * p3 + sm * p3 = (D + sm) * p3 := by ring
        _ = 2 * m * p3 := by rw [this]
    have h2 : sm * p3 + sm = 2 * m * p3 + 18 := by linarith
    omega
  have hmod0 : (sm - 18) % D = 0 := by
    rw [← hDp3, Nat.mul_mod_right]
  have hdiv : (sm - 18) / D = p3 := by
    rw [← hDp3, Nat.mul_div_cancel_left p3 hD_pos]
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hne | hle | hge
  · exact hne hmod0
  · rw [hdiv] at hle; omega
  · rw [hdiv] at hge; dsimp only [m] at hnlt; omega

private lemma contra_of_noA3_2 {M S p1 p2 p3 : ℕ}
    (hchk : noA3_2 M S p1 p2 = true)
    (hdef : S * (p1 + 1) * (p2 + 1) < 2 * (M * p1 * p2))
    (hp23 : p2 + 2 ≤ p3)
    (hsm18 : 18 < S * (p1 + 1) * (p2 + 1))
    (hnlt : M * p1 * p2 * p3 ^ 2 < LIMIT)
    (heq : S * (p1 + 1) * (p2 + 1) * (p3 ^ 2 + p3 + 1) = 2 * (M * p1 * p2 * p3 ^ 2) + 18) : False := by
  set m := M * p1 * p2
  set sm := S * (p1 + 1) * (p2 + 1)
  have hmlt : m * (p2 + 2) ^ 2 < LIMIT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hp23 2)) hnlt
  dsimp only [noA3_2] at hchk
  change (if decide (sm < 2 * m) && decide (m * (p2 + 2) ^ 2 < LIMIT) then _ else true) = true at hchk
  rw [if_pos (by simp [hdef, hmlt])] at hchk
  set D := 2 * m - sm
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp3sq : D * p3 * p3 = sm * (p3 + 1) - 18 := by
    have h1 : D * p3 ^ 2 + sm * p3 ^ 2 = 2 * m * p3 ^ 2 := by
      have : D + sm = 2 * m := by dsimp only [D]; omega
      calc D * p3 ^ 2 + sm * p3 ^ 2 = (D + sm) * p3 ^ 2 := by ring
        _ = 2 * m * p3 ^ 2 := by rw [this]
    have h2 : sm * p3 ^ 2 + sm * (p3 + 1) = 2 * m * p3 ^ 2 + 18 := by linarith
    have hsq : D * p3 * p3 = D * p3 ^ 2 := by ring
    omega
  -- Prove sm < D * p3 < sm + D, hence p3 = sm / D + 1
  have hsm_lt : sm < D * p3 := by
    have h1 : sm * p3 < D * p3 * p3 := by
      have : sm * (p3 + 1) = sm * p3 + sm := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hlt_smD : D * p3 < sm + D := by
    by_contra hge
    have h1 : D ≤ D * p3 - sm := by omega
    have h2 : D * p3 ≤ (D * p3 - sm) * p3 := Nat.mul_le_mul_right p3 h1
    have h3 : (D * p3 - sm) * p3 = D * p3 * p3 - sm * p3 := Nat.sub_mul (D * p3) sm p3
    have h4 : D * p3 * p3 - sm * p3 = sm - 18 := by
      have : sm * (p3 + 1) = sm * p3 + sm := by ring
      omega
    rw [h3, h4] at h2
    omega
  have hp3_eq : sm / D + 1 = p3 := by
    have hdm : sm = D * (sm / D) + sm % D := (Nat.div_add_mod sm D).symm
    have hrem : sm % D < D := Nat.mod_lt sm hD_pos
    have hmul1 : D * (sm / D) ≤ sm := Nat.mul_div_le sm D
    have hge_q : sm / D + 1 ≤ p3 := by
      by_contra hlt
      have hle : p3 ≤ sm / D := by omega
      have := Nat.mul_le_mul_left D hle
      omega
    have hle_q : p3 ≤ sm / D + 1 := by
      by_contra hgt
      have hge2 : sm / D + 2 ≤ p3 := by omega
      have hmul3 : D * (sm / D + 2) ≤ D * p3 := Nat.mul_le_mul_left D hge2
      have hmul4 : D * (sm / D + 2) = D * (sm / D) + 2 * D := by ring
      omega
    omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (hne | hle) | hge
  · rw [hp3_eq] at hne; exact hne hDp3sq
  · rw [hp3_eq] at hle; omega
  · rw [hp3_eq] at hge
    have hrew : M * p1 * p2 * p3 * p3 = M * p1 * p2 * p3 ^ 2 := by ring
    rw [hrew] at hge; dsimp only [m] at hnlt
    omega

/- ### Part 6: Main Theorem `h4_proof` -/

private lemma h4_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  -- Unpack xs = [(3, 3), (7, 1), (13, 2), (19, 1), (29, e29)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7', e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p19', e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p29', e29⟩, xs5, h29, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h29 with ⟨_, rfl, he29_lo, _⟩
  change 1 ≤ e29 at he29_lo
  have he3 : e3 = 3 := (he3_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he13 : e13 = 2 := (he13_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  subst he3; subst he7; subst he13; subst he19
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3)]
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_735, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 13 2 * sigmaPE 19 1 = 1171200 := by decide
    calc sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 13 2 * (sigmaPE 19 1 *
          (sigmaPE 29 e29 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 13 2 * sigmaPE 19 1) *
          sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 29) e29
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp1_739 : 739 ≤ p1 := prime_ge_739 hp1_p hp1_735
  have hp2_743 : 743 ≤ p2 := prime_ge_743 hp2_p (by omega)
  have hp3_751 : 751 ≤ p3 := prime_ge_751 hp3_p (by omega)
  have hAb_raw : 2 * (606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt_glob : p1 < 4989 := p1_lt_4989 hp12 hp23 hAb_raw
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have h29_le_pow : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he29_lo
  have hp2_lt_glob : p2 < 277286 := by
    by_contra hge
    have h1 : 17599491 * 739 * 277286 ^ 2 ≤ n := by
      rw [hn_eq]
      have ha : 17599491 ≤ 606879 * 29 ^ e29 := by
        have := Nat.mul_le_mul_left 606879 h29_le_pow; norm_num at this ⊢; exact this
      have hb : 277286 ^ 2 ≤ p2 ^ a2 * p3 ^ a3 := by
        rw [sq]; exact Nat.mul_le_mul (le_trans (by omega) hp2_le_pow) (le_trans (by omega) hp3_le_pow)
      have hc : 17599491 * 739 * 277286 ^ 2 = (17599491 * 739) * 277286 ^ 2 := by ring
      have hd : 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
          ((606879 * 29 ^ e29) * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3) := by ring
      rw [hc, hd]
      exact Nat.mul_le_mul (Nat.mul_le_mul ha (le_trans hp1_739 hp1_le_pow)) hb
    have h2 : LIMIT ≤ 17599491 * 739 * 277286 ^ 2 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp3_lt_glob : p3 < 103482436 := by
    by_contra hge
    have h1 : 17599491 * 739 * 743 * 103482436 ≤ n := by
      rw [hn_eq]
      have ha : 17599491 ≤ 606879 * 29 ^ e29 := by
        have := Nat.mul_le_mul_left 606879 h29_le_pow; norm_num at this ⊢; exact this
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha
        (le_trans hp1_739 hp1_le_pow)) (le_trans hp2_743 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
    have h2 : LIMIT ≤ 17599491 * 739 * 743 * 103482436 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Modular congruence Δ % 12 = 6 and upper bound 145 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 606879).mul (Odd.pow (by decide : Odd 29))).mul
        (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 606879) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 1171200) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have h145_Del : 145 * Δ < n := by
    have h := sigma_mul_145_lt_291n (e29 := e29) (a1 := a1) (a2 := a2) (a3 := a3)
      hp1_739 hp2_743 hp3_751
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Case split: Δ ≥ 19 (uniform 4-lift from properDivs(606879)) vs Δ < 19 (Δ = 18 exact elimination)
  by_cases hDel_big : 19 ≤ Δ
  · -- Extract certified properties of divsFix
    have hck := checkFix_ok
    dsimp only [checkFix] at hck
    simp only [Bool.and_eq_true] at hck
    rcases hck with ⟨⟨⟨hnd_b, hall_div⟩, hS0_eq_b⟩, hmain_iv⟩
    have hnd : divsFix.Nodup := nodup_of_nodupBool hnd_b
    set A0 := divsFix.toFinset
    have hS0 : ∑ d ∈ A0, d = 564321 := by
      dsimp only [A0]; rw [List.sum_toFinset _ hnd]; simpa using of_decide_eq_true hS0_eq_b
    have hvalid0 : ValidIvs A0 (subsetSumIvs divsFix) := validIvs_subsetSumIvs divsFix hnd
    have hA0_div : ∀ d ∈ A0, d ∣ 606879 ∧ d < 606879 := by
      intro d hd
      have hmem : d ∈ divsFix := List.mem_toFinset.mp hd
      have hpair := List.all_eq_true.mp hall_div d hmem
      rw [Bool.and_eq_true] at hpair
      exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair.1), of_decide_eq_true hpair.2⟩
    have hA0_cov : ∀ t, 19 ≤ t → t ≤ (∑ d ∈ A0, d) - 19 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
      rw [Bool.and_eq_true] at hcond
      have hlo : iv.1 ≤ 19 := of_decide_eq_true hcond.1
      have hhi : divsFix.sum - 19 ≤ iv.2 := of_decide_eq_true hcond.2
      have hsum_eq : divsFix.sum = ∑ d ∈ A0, d := by
        dsimp only [A0]; rw [List.sum_toFinset _ hnd]; simp
      intro t ht1 ht2
      rw [← hsum_eq] at ht2
      exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
    have hndvd_fix : ∀ q : ℕ, q.Prime → 29 ≤ q → ¬ q ∣ 606879 := by
      intro q hq hq29 hd
      have hfact : 606879 = 3 ^ 3 * 7 * 13 ^ 2 * 19 := by norm_num
      rw [hfact] at hd
      rcases hq.dvd_mul.mp hd with h1 | h19
      · rcases hq.dvd_mul.mp h1 with h2 | h13
        · rcases hq.dvd_mul.mp h2 with h3 | h7
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3); omega
          · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h7; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h13); omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h19; omega
    have hndvd_A0_29 : ∀ d ∈ A0, ¬ 29 ∣ d := fun d hd h =>
      hndvd_fix 29 (by decide) le_rfl (dvd_trans h (hA0_div d hd).1)
    -- Lift 1: over 29^e29
    have hstep0 : 2 * 19 + 29 * 19 ≤ (∑ d ∈ A0, d) + 1 := by rw [hS0]; omega
    obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by decide) hndvd_A0_29 hstep0 hA0_cov e29
    have hS1_ge : 564321 * 30 ≤ ∑ d ∈ A1, d := by
      rw [hA1_sum, hS0]
      have h30 : 30 ≤ sigmaPE 29 e29 := by
        have h := sigmaPE_ge_add_one (p := 29) he29_lo
        have h2 : 29 ≤ 29 ^ e29 := h29_le_pow
        have h3 : 1 ≤ 29 ^ (e29 - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      exact Nat.mul_le_mul_left 564321 h30
    -- Lift 2: over p1^a1
    have hndvd_A1_p1 : ∀ d ∈ A1, ¬ p1 ∣ d := by
      intro d hd hdiv
      obtain ⟨x, hx, i, _, rfl⟩ := hA1_el d hd
      rcases hp1_p.dvd_mul.mp hdiv with hxd | h29d
      · exact hndvd_fix p1 hp1_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
      · have := (Nat.prime_dvd_prime_iff_eq hp1_p (by decide)).mp (hp1_p.dvd_of_dvd_pow h29d); omega
    have hstep1 : 2 * 19 + p1 * 19 ≤ (∑ d ∈ A1, d) + 1 := by clear * - hp1_lt_glob hS1_ge; omega
    obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp1_739; omega) hndvd_A1_p1 hstep1
        (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a1
    have hS2_ge : 564321 * 30 * 740 ≤ ∑ d ∈ A2, d := by
      rw [hA2_sum]
      have h740 : 740 ≤ sigmaPE p1 a1 := by
        have h := sigmaPE_ge_add_one (p := p1) ha1_pos
        have h2 : 1 ≤ p1 ^ (a1 - 1) := Nat.one_le_pow _ _ hp1_p.pos
        omega
      exact Nat.mul_le_mul hS1_ge h740
    -- Lift 3: over p2^a2
    have hndvd_A2_p2 : ∀ d ∈ A2, ¬ p2 ∣ d := by
      intro d hd hdiv
      obtain ⟨y, hy, j, _, rfl⟩ := hA2_el d hd
      rcases hp2_p.dvd_mul.mp hdiv with hyd | hp1d
      · obtain ⟨x, hx, i, _, rfl⟩ := hA1_el y hy
        rcases hp2_p.dvd_mul.mp hyd with hxd | h29d
        · exact hndvd_fix p2 hp2_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p (by decide)).mp (hp2_p.dvd_of_dvd_pow h29d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
    have hstep2 : 2 * 19 + p2 * 19 ≤ (∑ d ∈ A2, d) + 1 := by clear * - hp2_lt_glob hS2_ge; omega
    obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp2_743; omega) hndvd_A2_p2 hstep2
        (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a2
    have hS3_ge : 564321 * 30 * 740 * 744 ≤ ∑ d ∈ A3, d := by
      rw [hA3_sum]
      have h744 : 744 ≤ sigmaPE p2 a2 := by
        have h := sigmaPE_ge_add_one (p := p2) ha2_pos
        have h2 : 1 ≤ p2 ^ (a2 - 1) := Nat.one_le_pow _ _ hp2_p.pos
        omega
      exact Nat.mul_le_mul hS2_ge h744
    -- Lift 4: over p3^a3
    have hndvd_A3_p3 : ∀ d ∈ A3, ¬ p3 ∣ d := by
      intro d hd hdiv
      obtain ⟨z, hz, k, _, rfl⟩ := hA3_el d hd
      rcases hp3_p.dvd_mul.mp hdiv with hzd | hp2d
      · obtain ⟨y, hy, j, _, rfl⟩ := hA2_el z hz
        rcases hp3_p.dvd_mul.mp hzd with hyd | hp1d
        · obtain ⟨x, hx, i, _, rfl⟩ := hA1_el y hy
          rcases hp3_p.dvd_mul.mp hyd with hxd | h29d
          · exact hndvd_fix p3 hp3_p (by omega) (dvd_trans hxd (hA0_div x hx).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p (by decide)).mp (hp3_p.dvd_of_dvd_pow h29d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
    have hstep3 : 2 * 19 + p3 * 19 ≤ (∑ d ∈ A3, d) + 1 := by clear * - hp3_lt_glob hS3_ge; omega
    obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp3_751; omega) hndvd_A3_p3 hstep3
        (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) a3
    have hA4_sub_n : A4 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨w, hw, l, hl, rfl⟩ := hA4_el d hd
      obtain ⟨z, hz, k, hk, rfl⟩ := hA3_el w hw
      obtain ⟨y, hy, j, hj, rfl⟩ := hA2_el z hz
      obtain ⟨x, hx, i, hi, rfl⟩ := hA1_el y hy
      obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · rw [hn_eq]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd
          (Nat.pow_dvd_pow 29 hi)) (Nat.pow_dvd_pow p1 hj)) (Nat.pow_dvd_pow p2 hk))
          (Nat.pow_dvd_pow p3 hl)
      · rw [hn_eq]
        have h1 : x * 29 ^ i < 606879 * 29 ^ e29 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos (by decide) i))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi))
        have h2 : x * 29 ^ i * p1 ^ j < 606879 * 29 ^ e29 * p1 ^ a1 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp1_p.pos j))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hj))
        have h3 : x * 29 ^ i * p1 ^ j * p2 ^ k < 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp2_p.pos k))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hk))
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp3_p.pos l))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hl))
    have hS4_eq : ∑ d ∈ A4, d = 564321 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hA4_sum, hA3_sum, hA2_sum, hA1_sum, hS0]
    have hS4_ge : 564321 ≤ ∑ d ∈ A4, d := by
      rw [hS4_eq]
      have hpos : 0 < sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sigmaPE_pos 29 e29) (sigmaPE_pos p1 a1))
          (sigmaPE_pos p2 a2)) (sigmaPE_pos p3 a3)
      have hrew : 564321 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
          564321 * (sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      rw [hrew]; exact Nat.le_mul_of_pos_right _ hpos
    have hn_le_2S4 : n ≤ 2 * (∑ d ∈ A4, d) := by
      rw [hn_eq, hS4_eq]
      have h0 : 606879 ≤ 2 * 564321 := by decide
      have h1 : 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤
          (2 * 564321) * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0
          (sigmaPE_ge_pow 29 e29)) (sigmaPE_ge_pow p1 a1)) (sigmaPE_ge_pow p2 a2))
          (sigmaPE_ge_pow p3 a3)
      have h2 : (2 * 564321) * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
          2 * (564321 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      rwa [h2] at h1
    have hDel_hi : Δ ≤ (∑ d ∈ A3, d) * sigmaPE p3 a3 - 19 := by
      rw [← hA4_sum]; clear * - h145_Del hn_le_2S4 hS4_ge; omega
    obtain ⟨T, hT, hs⟩ := hA4_cov Δ hDel_big hDel_hi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA4_sub_n) hs)
  · -- Small Δ < 19 with Δ % 12 = 6 => Δ = 6 ∨ Δ = 18
    have hDel_6_18 : Δ = 6 ∨ Δ = 18 := by clear * - hDel_big hDel_mod12; omega
    -- Proper divisor m = n / p3^a3 is deficient: ∑ d ∈ m.divisors, d < 2 * m
    set m_list : List (ℕ × ℕ) := [(3, 3), (7, 1), (13, 2), (19, 1), (29, e29), (p1, a1), (p2, a2)]
    set m : ℕ := 606879 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2
    have hm_eq_prod : (m_list.map fun (p, e) => p ^ e).prod = m := by
      dsimp only [m_list, m]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      dsimp only [m]
      have h1 := pow_pos (by decide : 0 < 29) e29
      have h2 := pow_pos hp1_p.pos a1
      have h3 := pow_pos hp2_p.pos a2
      positivity
    have hm_prop : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p3 ^ a3, by rw [hn_eq]⟩, ?_⟩
      rw [hn_eq]
      exact lt_mul_of_one_lt_right hm_pos (by have := hp3_le_pow; omega)
    have hm_def_raw : 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * m := by
      have hdef := hPrim m hm_prop
      have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
        rw [← Nat.insert_self_properDivisors hm_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hmsig : ∑ d ∈ m.divisors, d = 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
        have hsub_primes : ∀ x ∈ m_list, x.1.Prime := by
          intro x hx; apply hprimes x
          simp only [m_list, List.mem_cons, List.not_mem_nil, or_false] at hx
          simp only [List.cons_append, List.nil_append, List.mem_cons]
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have hsub_pw : m_list.Pairwise (fun x y => x.1 < y.1) := by
          dsimp only [m_list]
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨⟨by decide, by decide, by decide, by decide, by omega, by omega⟩,
            ⟨by decide, by decide, by decide, by omega, by omega⟩,
            ⟨by decide, by decide, by omega, by omega⟩,
            ⟨by decide, by omega, by omega⟩,
            ⟨by omega, by omega⟩,
            by omega, ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
        have h := sum_divisors_eq_prod_sigmaPE m_list hsub_primes hsub_pw
        rw [hm_eq_prod] at h
        rw [h]
        dsimp only [m_list]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have hc : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 13 2 * sigmaPE 19 1 = 1171200 := by decide
        calc sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 13 2 * (sigmaPE 19 1 *
              (sigmaPE 29 e29 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * 1))))))
            = (sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 13 2 * sigmaPE 19 1) *
              sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 := by ring
          _ = 1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 := by rw [hc]
      have : ∑ d ∈ m.properDivisors, d < m := hdef
      omega
    -- Step A: Exclude e29 ≥ 4 using deficiency of m and n < 10^21
    have he29_le3 : e29 ≤ 3 := by
      by_contra hge
      have h29_rat : 732541 * 29 ^ e29 ≤ sigmaPE 29 e29 * 707281 := by
        have h := sigmaPE_ge_ratio_base (p := 29) (e0 := 4) (e := e29) (by omega)
        have hc1 : sigmaPE 29 4 = 732541 := by decide
        have hc2 : 29 ^ 4 = 707281 := by norm_num
        rwa [hc1, hc2] at h
      have hp1_1663 : 1663 ≤ p1 := by
        by_contra hlt
        have hp1_r : p1 ^ a1 * 1663 ≤ sigmaPE p1 a1 * 1662 := sigmaPE_mul_ge_of_le ha1_pos (by omega)
        have hp2_r : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
        have hconst : 2 * 606879 * 707281 * 1662 ≤ 1171200 * 732541 * 1663 := by norm_num
        have h1 : (2 * m) * (707281 * 1662) ≤
            (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2) * (707281 * 1662) := by
          calc (2 * m) * (707281 * 1662)
              = (2 * 606879 * 707281 * 1662) * (29 ^ e29 * p1 ^ a1 * p2 ^ a2) := by dsimp only [m]; ring
            _ ≤ (1171200 * 732541 * 1663) * (29 ^ e29 * p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hconst
            _ = 1171200 * ((732541 * 29 ^ e29) * (p1 ^ a1 * 1663) * p2 ^ a2) := by ring
            _ ≤ 1171200 * ((sigmaPE 29 e29 * 707281) * (sigmaPE p1 a1 * 1662) * sigmaPE p2 a2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h29_rat hp1_r) hp2_r)
            _ = (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2) * (707281 * 1662) := by ring
        have := Nat.le_of_mul_le_mul_right h1 (by decide)
        omega
      have hp2_3326 : 3326 ≤ p2 := by
        by_contra hlt
        have hp1_r : p1 ^ a1 * 3326 ≤ sigmaPE p1 a1 * 3325 := sigmaPE_mul_ge_of_le ha1_pos (by omega)
        have hp2_r : p2 ^ a2 * 3326 ≤ sigmaPE p2 a2 * 3325 := sigmaPE_mul_ge_of_le ha2_pos (by omega)
        have hconst : 2 * 606879 * 707281 * 3325 * 3325 ≤ 1171200 * 732541 * 3326 * 3326 := by norm_num
        have h1 : (2 * m) * (707281 * 3325 * 3325) ≤
            (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2) * (707281 * 3325 * 3325) := by
          calc (2 * m) * (707281 * 3325 * 3325)
              = (2 * 606879 * 707281 * 3325 * 3325) * (29 ^ e29 * p1 ^ a1 * p2 ^ a2) := by dsimp only [m]; ring
            _ ≤ (1171200 * 732541 * 3326 * 3326) * (29 ^ e29 * p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hconst
            _ = 1171200 * ((732541 * 29 ^ e29) * (p1 ^ a1 * 3326) * (p2 ^ a2 * 3326)) := by ring
            _ ≤ 1171200 * ((sigmaPE 29 e29 * 707281) * (sigmaPE p1 a1 * 3325) * (sigmaPE p2 a2 * 3325)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h29_rat hp1_r) hp2_r)
            _ = (1171200 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2) * (707281 * 3325 * 3325) := by ring
        have := Nat.le_of_mul_le_mul_right h1 (by decide)
        omega
      have hq4 : 29 ^ 4 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : 606879 * 29 ^ 4 * 1663 * 3326 * 3328 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 606879 hq4)
          (le_trans hp1_1663 hp1_le_pow)) (le_trans hp2_3326 hp2_le_pow))
          (le_trans (by omega) hp3_le_pow)
      have h2 : LIMIT ≤ 606879 * 29 ^ 4 * 1663 * 3326 * 3328 := by norm_num [LIMIT]
      have : n < LIMIT := hn_lt
      omega
    -- Step B: Split e29 ∈ {1, 2, 3}
    have he29_cases : e29 = 1 ∨ e29 = 2 ∨ e29 = 3 := by omega
    rcases he29_cases with he29_1 | he29_2 | he29_3
    · -- Case e29 = 1
      subst he29_1
      have hM1_eq : m = 17599491 * p1 ^ a1 * p2 ^ a2 := by dsimp only [m]; ring
      have hn1_eq : n = 17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_eq]; ring
      have hS1_eq : ∑ d ∈ n.divisors, d = 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [hsig_eq]; have hc : sigmaPE 29 1 = 30 := by decide
        rw [hc]
      have h9_sig : 9 ∣ ∑ d ∈ n.divisors, d := by
        rw [hS1_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 35136000) _) _) _
      have h27_n : 27 ∣ n := by
        rw [hn1_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 27 ∣ 17599491) _) _) _
      have hDel18 : Δ = 18 := by
        rcases h9_sig with ⟨w, hw⟩
        rcases h27_n with ⟨v, hv⟩
        have hDel_add : Δ + 2 * n = 9 * w := by dsimp only [Δ]; omega
        rcases hDel_6_18 with h6 | h18
        · omega
        · exact h18
      have hnot27_sig : ¬ 27 ∣ ∑ d ∈ n.divisors, d := by
        intro ⟨w, hw⟩
        rcases h27_n with ⟨v, hv⟩
        have hDel_add : Δ + 2 * n = 27 * w := by dsimp only [Δ]; omega
        omega
      have hnot3_p1 : ¬ 3 ∣ sigmaPE p1 a1 := by
        intro ⟨k, hk⟩; apply hnot27_sig
        rw [hS1_eq, hk]
        exact ⟨3904000 * k * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
      have hnot3_p2 : ¬ 3 ∣ sigmaPE p2 a2 := by
        intro ⟨k, hk⟩; apply hnot27_sig
        rw [hS1_eq, hk]
        exact ⟨3904000 * sigmaPE p1 a1 * k * sigmaPE p3 a3, by ring⟩
      have hm1_def : 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (17599491 * p1 ^ a1 * p2 ^ a2) := by
        have hc : sigmaPE 29 1 = 30 := by decide
        rw [hc] at hm_def_raw
        rw [← hM1_eq]
        have hl : 1171200 * 30 * sigmaPE p1 a1 * sigmaPE p2 a2 = 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 := by ring
        rwa [← hl]
      have hAb1 : 2 * (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
          35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [← hn1_eq, ← hS1_eq]; exact hAb_div
      have hp1_lt : p1 < 1674 := e1_p1_lt_1674 hp12 hp23 hAb1
      have hp2_lt : p2 < 4579 := e1_p2_lt_4579 hp1_739 hp23 hAb1
      have hp2_1118 : 1118 ≤ p2 := by
        by_contra hlt
        have hp1_r : p1 ^ a1 * 1116 ≤ sigmaPE p1 a1 * 1115 := sigmaPE_mul_ge_of_le ha1_pos (by omega)
        have hp2_r : p2 ^ a2 * 1118 ≤ sigmaPE p2 a2 * 1117 := sigmaPE_mul_ge_of_le ha2_pos (by omega)
        have hconst : 2 * 17599491 * 1115 * 1117 ≤ 35136000 * 1116 * 1118 := by norm_num
        have h1 : (2 * (17599491 * p1 ^ a1 * p2 ^ a2)) * (1115 * 1117) ≤
            (35136000 * sigmaPE p1 a1 * sigmaPE p2 a2) * (1115 * 1117) := by
          calc (2 * (17599491 * p1 ^ a1 * p2 ^ a2)) * (1115 * 1117)
              = (2 * 17599491 * 1115 * 1117) * (p1 ^ a1 * p2 ^ a2) := by ring
            _ ≤ (35136000 * 1116 * 1118) * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hconst
            _ = 35136000 * ((p1 ^ a1 * 1116) * (p2 ^ a2 * 1118)) := by ring
            _ ≤ 35136000 * ((sigmaPE p1 a1 * 1115) * (sigmaPE p2 a2 * 1117)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hp1_r hp2_r)
            _ = (35136000 * sigmaPE p1 a1 * sigmaPE p2 a2) * (1115 * 1117) := by ring
        have := Nat.le_of_mul_le_mul_right h1 (by decide)
        omega
      -- Restrict (a1, a2, a3) ∈ {(1,1,1), (1,1,2), (2,1,1), (1,2,1)}
      have ha1_le2 : a1 ≤ 2 := by
        by_contra hgt
        have h1 : 17599491 * 739 ^ 3 * 1118 * 1120 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (le_trans (Nat.pow_le_pow_left hp1_739 3) (Nat.pow_le_pow_right hp1_p.pos (by omega))))
            (le_trans hp2_1118 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
        have h2 : LIMIT ≤ 17599491 * 739 ^ 3 * 1118 * 1120 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have ha2_le2 : a2 ≤ 2 := by
        by_contra hgt
        have h1 : 17599491 * 739 * 1118 ^ 3 * 1120 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (le_trans hp1_739 hp1_le_pow))
            (le_trans (Nat.pow_le_pow_left hp2_1118 3) (Nat.pow_le_pow_right hp2_p.pos (by omega))))
            (le_trans (by omega) hp3_le_pow)
        have h2 : LIMIT ≤ 17599491 * 739 * 1118 ^ 3 * 1120 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have ha3_le2 : a3 ≤ 2 := by
        by_contra hgt
        have h1 : 17599491 * 739 * 1118 * 1120 ^ 3 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (le_trans hp1_739 hp1_le_pow)) (le_trans hp2_1118 hp2_le_pow))
            (le_trans (Nat.pow_le_pow_left (by omega : 1120 ≤ p3) 3) (Nat.pow_le_pow_right hp3_p.pos (by omega)))
        have h2 : LIMIT ≤ 17599491 * 739 * 1118 * 1120 ^ 3 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hnot_a12 : ¬ (a1 = 2 ∧ a2 = 2) := by
        rintro ⟨rfl, rfl⟩
        have h1 : 17599491 * 739 ^ 2 * 1118 ^ 2 * 1120 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (Nat.pow_le_pow_left hp1_739 2)) (Nat.pow_le_pow_left hp2_1118 2))
            (le_trans (by omega) hp3_le_pow)
        have h2 : LIMIT ≤ 17599491 * 739 ^ 2 * 1118 ^ 2 * 1120 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hnot_a13 : ¬ (a1 = 2 ∧ a3 = 2) := by
        rintro ⟨rfl, rfl⟩
        have h1 : 17599491 * 739 ^ 2 * 1118 * 1120 ^ 2 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (Nat.pow_le_pow_left hp1_739 2)) (le_trans hp2_1118 hp2_le_pow))
            (Nat.pow_le_pow_left (by omega : 1120 ≤ p3) 2)
        have h2 : LIMIT ≤ 17599491 * 739 ^ 2 * 1118 * 1120 ^ 2 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hnot_a23 : ¬ (a2 = 2 ∧ a3 = 2) := by
        rintro ⟨rfl, rfl⟩
        have h1 : 17599491 * 739 * 1118 ^ 2 * 1120 ^ 2 ≤ n := by
          rw [hn1_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 17599491
            (le_trans hp1_739 hp1_le_pow)) (Nat.pow_le_pow_left hp2_1118 2))
            (Nat.pow_le_pow_left (by omega : 1120 ≤ p3) 2)
        have h2 : LIMIT ≤ 17599491 * 739 * 1118 ^ 2 * 1120 ^ 2 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hMod3_ne0 : ∀ q : ℕ, q.Prime → 3 < q → q % 3 ≠ 0 := by
        intro q hq hgt h0
        rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hEq18 : 35136000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 =
          2 * (17599491 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 18 := by
        rw [← hn1_eq, ← hS1_eq]; dsimp only [Δ] at hDel18; omega
      have ha_cases : (a1 = 1 ∧ a2 = 1 ∧ (a3 = 1 ∨ a3 = 2)) ∨
          (a1 = 2 ∧ a2 = 1 ∧ a3 = 1) ∨ (a1 = 1 ∧ a2 = 2 ∧ a3 = 1) := by omega
      rcases ha_cases with ⟨rfl, rfl, ha3_12⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · -- (1, 1, a3) with a3 ∈ {1, 2}
        have hsp1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hp1_m3 : p1 % 3 = 1 := by
          have hne0 := hMod3_ne0 p1 hp1_p (by omega)
          rw [hsp1] at hnot3_p1; omega
        have hp2_m3 : p2 % 3 = 1 := by
          have hne0 := hMod3_ne0 p2 hp2_p (by omega)
          rw [hsp2] at hnot3_p2; omega
        obtain ⟨hp1_lo', hp1_m6⟩ := mod6_1_ge (lo := 739) hp1_odd hp1_m3 (by clear * - hp1_739; omega) (by decide)
        obtain ⟨hp2_lo', hp2_m6⟩ := mod6_1_ge (lo := 1123) hp2_odd hp2_m3 (by clear * - hp2_1118; omega) (by decide)
        have hp1_mem : p1 ∈ pE1P1M1 :=
          complete_6step 739 156 pE1P1M1 e1_p1_m1_aux hp1_p (by clear * - hp1_739; omega) hp1_lo' (by clear * - hp1_lt; omega) hp1_m6
        have hp2_mem : p2 ∈ pE1P2M1 :=
          complete_6step 1123 576 pE1P2M1 e1_p2_m1_aux hp2_p (by clear * - hp2_1118; omega) hp2_lo' (by clear * - hp2_lt; omega) hp2_m6
        have hchk_all : checkE1_11 pE1P1M1 = true := by
          dsimp only [checkE1_11, pE1P1M1]; rw [List.all_append]
          exact Bool.and_eq_true_iff.mpr ⟨ok_e1_11_0, ok_e1_11_1⟩
        have hchk_pair := List.all_eq_true.mp (List.all_eq_true.mp hchk_all p1 hp1_mem) p2 hp2_mem
        rw [if_pos (decide_eq_true (by clear * - hp12; omega : p1 < p2))] at hchk_pair
        rw [Bool.and_eq_true] at hchk_pair
        rw [hsp1, hsp2] at hm1_def hEq18
        rcases ha3_12 with rfl | rfl
        · have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          rw [hsp3] at hEq18
          exact contra_of_noA3_1 hchk_pair.1 hm1_def hp23 (by simpa [hn1_eq, LIMIT] using hn_lt) (by simpa using hEq18)
        · have hsp3 : sigmaPE p3 2 = p3 ^ 2 + p3 + 1 := by simp [sigmaPE]; ring
          rw [hsp3] at hEq18
          have hsm18 : 18 < 35136000 * (p1 + 1) * (p2 + 1) := by
            have hpos : 0 < (p1 + 1) * (p2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            rw [mul_assoc]
            exact lt_of_lt_of_le (by decide : 18 < 35136000) (Nat.le_mul_of_pos_right _ hpos)
          exact contra_of_noA3_2 hchk_pair.2 (by simpa using hm1_def) hp23 hsm18
            (by simpa [hn1_eq, LIMIT] using hn_lt) (by simpa using hEq18)
      · -- (2, 1, 1)
        have hsp1 : sigmaPE p1 2 = p1 ^ 2 + p1 + 1 := by simp [sigmaPE]; ring
        have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hp1_m3 : p1 % 3 = 2 := by
          have hne0 := hMod3_ne0 p1 hp1_p (by omega)
          rw [hsp1] at hnot3_p1
          by_contra hne2
          have h1 : p1 % 3 = 1 := by omega
          apply hnot3_p1
          refine ⟨(p1 ^ 2 + p1 + 1) / 3, ?_⟩
          have hmod : (p1 ^ 2 + p1 + 1) % 3 = 0 := by
            rw [sq]; simp [Nat.add_mod, Nat.mul_mod, h1]
          omega
        have hp2_m3 : p2 % 3 = 1 := by
          have hne0 := hMod3_ne0 p2 hp2_p (by omega)
          rw [hsp2] at hnot3_p2; omega
        obtain ⟨hp1_lo', hp1_m6⟩ := mod6_5_ge (lo := 743) hp1_odd hp1_m3 (by clear * - hp1_739; omega) (by decide)
        obtain ⟨hp2_lo', hp2_m6⟩ := mod6_1_ge (lo := 1123) hp2_odd hp2_m3 (by clear * - hp2_1118; omega) (by decide)
        have hp1_mem : p1 ∈ pE1P1M2 :=
          complete_6step 743 156 pE1P1M2 e1_p1_m2_aux hp1_p (by clear * - hp1_739; omega) hp1_lo' (by clear * - hp1_lt; omega) hp1_m6
        have hp2_mem : p2 ∈ pE1P2M1 :=
          complete_6step 1123 576 pE1P2M1 e1_p2_m1_aux hp2_p (by clear * - hp2_1118; omega) hp2_lo' (by clear * - hp2_lt; omega) hp2_m6
        have hchk_all : checkE1_21 pE1P1M2 = true := by
          dsimp only [checkE1_21, pE1P1M2]; rw [List.all_append]
          exact Bool.and_eq_true_iff.mpr ⟨ok_e1_21_0, ok_e1_21_1⟩
        have hchk_pair := List.all_eq_true.mp (List.all_eq_true.mp hchk_all p1 hp1_mem) p2 hp2_mem
        rw [if_pos (decide_eq_true (by clear * - hp12; omega : p1 < p2))] at hchk_pair
        rw [hsp1, hsp2] at hm1_def
        rw [hsp1, hsp2, hsp3] at hEq18
        exact contra_of_noA3_1 hchk_pair hm1_def hp23 (by simpa [hn1_eq, LIMIT] using hn_lt) (by simpa using hEq18)
      · -- (1, 2, 1)
        have hsp1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
        have hsp2 : sigmaPE p2 2 = p2 ^ 2 + p2 + 1 := by simp [sigmaPE]; ring
        have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hp1_m3 : p1 % 3 = 1 := by
          have hne0 := hMod3_ne0 p1 hp1_p (by omega)
          rw [hsp1] at hnot3_p1; omega
        have hp2_m3 : p2 % 3 = 2 := by
          have hne0 := hMod3_ne0 p2 hp2_p (by omega)
          rw [hsp2] at hnot3_p2
          by_contra hne2
          have h1 : p2 % 3 = 1 := by omega
          apply hnot3_p2
          refine ⟨(p2 ^ 2 + p2 + 1) / 3, ?_⟩
          have hmod : (p2 ^ 2 + p2 + 1) % 3 = 0 := by
            rw [sq]; simp [Nat.add_mod, Nat.mul_mod, h1]
          omega
        obtain ⟨hp1_lo', hp1_m6⟩ := mod6_1_ge (lo := 739) hp1_odd hp1_m3 (by clear * - hp1_739; omega) (by decide)
        obtain ⟨hp2_lo', hp2_m6⟩ := mod6_5_ge (lo := 1121) hp2_odd hp2_m3 (by clear * - hp2_1118; omega) (by decide)
        have hp1_mem : p1 ∈ pE1P1M1 :=
          complete_6step 739 156 pE1P1M1 e1_p1_m1_aux hp1_p (by clear * - hp1_739; omega) hp1_lo' (by clear * - hp1_lt; omega) hp1_m6
        have hp2_mem : p2 ∈ pE1P2M2 :=
          complete_6step 1121 577 pE1P2M2 e1_p2_m2_aux hp2_p (by clear * - hp2_1118; omega) hp2_lo' (by clear * - hp2_lt; omega) hp2_m6
        have hchk_all : checkE1_12 pE1P1M1 = true := by
          dsimp only [checkE1_12, pE1P1M1]; rw [List.all_append]
          exact Bool.and_eq_true_iff.mpr ⟨ok_e1_12_0, ok_e1_12_1⟩
        have hchk_pair := List.all_eq_true.mp (List.all_eq_true.mp hchk_all p1 hp1_mem) p2 hp2_mem
        rw [if_pos (decide_eq_true (by clear * - hp12; omega : p1 < p2))] at hchk_pair
        rw [hsp1, hsp2] at hm1_def
        rw [hsp1, hsp2, hsp3] at hEq18
        exact contra_of_noA3_1 hchk_pair hm1_def hp23 (by simpa [hn1_eq, LIMIT] using hn_lt) (by simpa using hEq18)
    · -- Case e29 = 2: 13 ∣ 871 = sigmaPE 29 2 and 13 ∣ n => 13 ∣ Δ, contradicting Δ ∈ {6, 18}
      subst he29_2
      have h13_n : 13 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (by decide : 13 ∣ 606879) _) _) _) _
      have h13_sig : 13 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]
        have hc : 13 ∣ sigmaPE 29 2 := by decide
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hc _) _) _) _
      rcases h13_n with ⟨u, hu⟩
      rcases h13_sig with ⟨v, hv⟩
      have hDel_add : Δ + 2 * n = 13 * v := by dsimp only [Δ]; omega
      rcases hDel_6_18 with h6 | h18 <;> omega
    · -- Case e29 = 3
      subst he29_3
      have hM3_eq : m = 14801171931 * p1 ^ a1 * p2 ^ a2 := by dsimp only [m]; ring
      have hn3_eq : n = 14801171931 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_eq]; ring
      have hS3_eq : ∑ d ∈ n.divisors, d = 29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [hsig_eq]; have hc : sigmaPE 29 3 = 25260 := by decide
        rw [hc]
      have h9_sig : 9 ∣ ∑ d ∈ n.divisors, d := by
        rw [hS3_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 29584512000) _) _) _
      have h27_n : 27 ∣ n := by
        rw [hn3_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 27 ∣ 14801171931) _) _) _
      have hDel18 : Δ = 18 := by
        rcases h9_sig with ⟨w, hw⟩
        rcases h27_n with ⟨v, hv⟩
        have hDel_add : Δ + 2 * n = 9 * w := by dsimp only [Δ]; omega
        rcases hDel_6_18 with h6 | h18
        · omega
        · exact h18
      have hnot27_sig : ¬ 27 ∣ ∑ d ∈ n.divisors, d := by
        intro ⟨w, hw⟩
        rcases h27_n with ⟨v, hv⟩
        have hDel_add : Δ + 2 * n = 27 * w := by dsimp only [Δ]; omega
        omega
      have hnot3_p1 : ¬ 3 ∣ sigmaPE p1 a1 := by
        intro ⟨k, hk⟩; apply hnot27_sig
        rw [hS3_eq, hk]
        exact ⟨3287168000 * k * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
      have hnot3_p2 : ¬ 3 ∣ sigmaPE p2 a2 := by
        intro ⟨k, hk⟩; apply hnot27_sig
        rw [hS3_eq, hk]
        exact ⟨3287168000 * sigmaPE p1 a1 * k * sigmaPE p3 a3, by ring⟩
      have hm3_def : 29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (14801171931 * p1 ^ a1 * p2 ^ a2) := by
        have hc : sigmaPE 29 3 = 25260 := by decide
        rw [hc] at hm_def_raw
        rw [← hM3_eq]
        have hl : 1171200 * 25260 * sigmaPE p1 a1 * sigmaPE p2 a2 = 29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2 := by ring
        rwa [← hl]
      have hp1_1660 : 1660 ≤ p1 := by
        by_contra hlt
        have hp1_r : p1 ^ a1 * 1660 ≤ sigmaPE p1 a1 * 1659 := sigmaPE_mul_ge_of_le ha1_pos (by omega)
        have hp2_r : p2 ^ a2 ≤ sigmaPE p2 a2 := sigmaPE_ge_pow p2 a2
        have hconst : 2 * 14801171931 * 1659 ≤ 29584512000 * 1660 := by norm_num
        have h1 : (2 * (14801171931 * p1 ^ a1 * p2 ^ a2)) * 1659 ≤
            (29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2) * 1659 := by
          calc (2 * (14801171931 * p1 ^ a1 * p2 ^ a2)) * 1659
              = (2 * 14801171931 * 1659) * (p1 ^ a1 * p2 ^ a2) := by ring
            _ ≤ (29584512000 * 1660) * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hconst
            _ = 29584512000 * ((p1 ^ a1 * 1660) * p2 ^ a2) := by ring
            _ ≤ 29584512000 * ((sigmaPE p1 a1 * 1659) * sigmaPE p2 a2) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hp1_r hp2_r)
            _ = (29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2) * 1659 := by ring
        have := Nat.le_of_mul_le_mul_right h1 (by decide)
        omega
      have hp2_3319 : 3319 ≤ p2 := by
        by_contra hlt
        have hp1_r : p1 ^ a1 * 3319 ≤ sigmaPE p1 a1 * 3318 := sigmaPE_mul_ge_of_le ha1_pos (by omega)
        have hp2_r : p2 ^ a2 * 3319 ≤ sigmaPE p2 a2 * 3318 := sigmaPE_mul_ge_of_le ha2_pos (by omega)
        have hconst : 2 * 14801171931 * 3318 * 3318 ≤ 29584512000 * 3319 * 3319 := by norm_num
        have h1 : (2 * (14801171931 * p1 ^ a1 * p2 ^ a2)) * (3318 * 3318) ≤
            (29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2) * (3318 * 3318) := by
          calc (2 * (14801171931 * p1 ^ a1 * p2 ^ a2)) * (3318 * 3318)
              = (2 * 14801171931 * 3318 * 3318) * (p1 ^ a1 * p2 ^ a2) := by ring
            _ ≤ (29584512000 * 3319 * 3319) * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hconst
            _ = 29584512000 * ((p1 ^ a1 * 3319) * (p2 ^ a2 * 3319)) := by ring
            _ ≤ 29584512000 * ((sigmaPE p1 a1 * 3318) * (sigmaPE p2 a2 * 3318)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hp1_r hp2_r)
            _ = (29584512000 * sigmaPE p1 a1 * sigmaPE p2 a2) * (3318 * 3318) := by ring
        have := Nat.le_of_mul_le_mul_right h1 (by decide)
        omega
      -- Force a1 = a2 = a3 = 1 and p1 < 4073, p2 < 6380
      have ha1_eq1 : a1 = 1 := by
        by_contra hne
        have h1 : 14801171931 * 1660 ^ 2 * 3319 * 3321 ≤ n := by
          rw [hn3_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14801171931
            (le_trans (Nat.pow_le_pow_left hp1_1660 2) (Nat.pow_le_pow_right hp1_p.pos (by omega))))
            (le_trans hp2_3319 hp2_le_pow)) (le_trans (by omega) hp3_le_pow)
        have h2 : LIMIT ≤ 14801171931 * 1660 ^ 2 * 3319 * 3321 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have ha2_eq1 : a2 = 1 := by
        by_contra hne
        have h1 : 14801171931 * 1660 * 3319 ^ 2 * 3321 ≤ n := by
          rw [hn3_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14801171931
            (le_trans hp1_1660 hp1_le_pow))
            (le_trans (Nat.pow_le_pow_left hp2_3319 2) (Nat.pow_le_pow_right hp2_p.pos (by omega))))
            (le_trans (by omega) hp3_le_pow)
        have h2 : LIMIT ≤ 14801171931 * 1660 * 3319 ^ 2 * 3321 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have ha3_eq1 : a3 = 1 := by
        by_contra hne
        have h1 : 14801171931 * 1660 * 3319 * 3321 ^ 2 ≤ n := by
          rw [hn3_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14801171931
            (le_trans hp1_1660 hp1_le_pow)) (le_trans hp2_3319 hp2_le_pow))
            (le_trans (Nat.pow_le_pow_left (by omega : 3321 ≤ p3) 2) (Nat.pow_le_pow_right hp3_p.pos (by omega)))
        have h2 : LIMIT ≤ 14801171931 * 1660 * 3319 * 3321 ^ 2 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      subst ha1_eq1; subst ha2_eq1; subst ha3_eq1
      have hp1_lt3 : p1 < 4073 := by
        by_contra hge
        have h1 : 14801171931 * 4073 ^ 3 ≤ n := by
          rw [hn3_eq]
          have hc : 14801171931 * 4073 ^ 3 = 14801171931 * 4073 * 4073 * 4073 := by ring
          rw [hc]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14801171931 (by omega))
            (by omega)) (by omega)
        have h2 : LIMIT ≤ 14801171931 * 4073 ^ 3 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hp2_lt3 : p2 < 6380 := by
        by_contra hge
        have h1 : 14801171931 * 1660 * 6380 ^ 2 ≤ n := by
          rw [hn3_eq]
          have hc : 14801171931 * 1660 * 6380 ^ 2 = 14801171931 * 1660 * 6380 * 6380 := by ring
          rw [hc]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 14801171931 (by rw [pow_one]; exact hp1_1660))
            (by rw [pow_one]; clear * - hge; omega)) (by rw [pow_one]; clear * - hge hp23; omega)
        have h2 : LIMIT ≤ 14801171931 * 1660 * 6380 ^ 2 := by norm_num [LIMIT]
        have : n < LIMIT := hn_lt
        omega
      have hsp1 : sigmaPE p1 1 = p1 + 1 := by simp [sigmaPE]; ring
      have hsp2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
      have hsp3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
      have hMod3_ne0 : ∀ q : ℕ, q.Prime → 3 < q → q % 3 ≠ 0 := by
        intro q hq hgt h0
        rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hp1_m3 : p1 % 3 = 1 := by
        have hne0 := hMod3_ne0 p1 hp1_p (by omega)
        rw [hsp1] at hnot3_p1; omega
      have hp2_m3 : p2 % 3 = 1 := by
        have hne0 := hMod3_ne0 p2 hp2_p (by omega)
        rw [hsp2] at hnot3_p2; omega
      obtain ⟨hp1_lo', hp1_m6⟩ := mod6_1_ge (lo := 1663) hp1_odd hp1_m3 (by clear * - hp1_1660; omega) (by decide)
      obtain ⟨hp2_lo', hp2_m6⟩ := mod6_1_ge (lo := 3319) hp2_odd hp2_m3 (by clear * - hp2_3319; omega) (by decide)
      have hp1_mem : p1 ∈ pE3P1M1 :=
        complete_6step 1663 402 pE3P1M1 e3_p1_m1_aux hp1_p (by clear * - hp1_1660; omega) hp1_lo' (by clear * - hp1_lt3; omega) hp1_m6
      have hp2_mem : p2 ∈ pE3P2M1 :=
        complete_6step 3319 511 pE3P2M1 e3_p2_m1_aux hp2_p (by clear * - hp2_3319; omega) hp2_lo' (by clear * - hp2_lt3; omega) hp2_m6
      have hchk_all : checkE3_11 pE3P1M1 = true := by
        dsimp only [checkE3_11, pE3P1M1]
        rw [List.all_append, List.all_append]
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok_e3_11_0, ok_e3_11_1⟩, ok_e3_11_2⟩
      have hchk_pair := List.all_eq_true.mp (List.all_eq_true.mp hchk_all p1 hp1_mem) p2 hp2_mem
      rw [if_pos (decide_eq_true (by clear * - hp12; omega : p1 < p2))] at hchk_pair
      have hEq18 : 29584512000 * (p1 + 1) * (p2 + 1) * (p3 + 1) =
          2 * (14801171931 * p1 ^ 1 * p2 ^ 1 * p3) + 18 := by
        have h : ∑ d ∈ n.divisors, d = 2 * n + 18 := by dsimp only [Δ] at hDel18; omega
        rw [hS3_eq, hn3_eq, hsp1, hsp2, hsp3] at h
        simpa only [pow_one] using h
      rw [hsp1, hsp2] at hm3_def
      exact contra_of_noA3_1 hchk_pair hm3_def hp23 (by simpa [hn3_eq, LIMIT] using hn_lt) hEq18

end Erdos470Cutoff735Base29H4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1.H4 :=
  Erdos470Cutoff735Base29H4.h4_proof
