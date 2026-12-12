import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main bf70d489052f46aa15033d3d5f1fc9618947815b, blob 66105b914426a645b4dd6fca4e9f6461467e9d90);
-- reuses Math Neon 3's checked cutoff-1251 (prefix 1249) 63-divisor, p2-shift, two-insert square-divisor
-- doubling, and symmetric prime-power lifting framework.

/-!
# Box Closure for `[(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1201, 1, false)]` + 3 Primes ≥ 1203 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1201, 1, false)] 1203 3 (10 ^ 21)`.

## Proof structure (zero DFS / zero linear sweep)
1. **Exact prime-tail and exponent bounds:**
   First admissible tail primes satisfy `1213 ≤ p₁`, `1217 ≤ p₂`, `1223 ≤ p₃`. The prefix ratio
   `(2304/1155) · (1201/1200) = 19216/9625` forces strict ordered tail caps `p₁ < 1696`
   (`p₁ ∈ primes67`, the `67` primes in `[1213, 1693]`, certified via `smallDivs` up to `41`),
   `p₂ < 2121`, `p₃ < 8264`, and `715 · Δ < n` where `Δ = σ(n) - 2n`. From `n < 10^21`,
   `(e₁₂₀₁, a₁) ∈ {(1, 1), (2, 1), (1, 2)}`. Moreover `4, 3 ∣ 2304 ∣ σ(n)`, `3 ∣ n`, and `Odd n`
   give `Δ % 12 = 6`.
2. **Certified 63-divisor subset `sub63 p₁` for all `67` primes `p₁ ∈ primes67`:**
   For each `p₁ ∈ primes67`, `sub63 p₁ = divs(1155) · {1, 1201, p₁} ∪ properDivs(1155) · {1201 · p₁}`
   is certified by exact merged interval lists (`≤ 15` intervals at every step) to satisfy:
   - `Nodup`, every `d ∈ sub63 p₁` is a proper divisor of `d₁ = 1155 · 1201 · p₁`,
   - `1,679,442,297 ≤ S₀` and `100 · d₁ ≤ 101 · S₀`,
   - `[3603, S₀ - 3603]` is covered,
   - every `t < 3603` with `t % 12 = 6` is covered except the `3` boundary pairs
     `(1217, 3570), (1229, 3582), (1231, 3582)`, each satisfying `3570 ≤ t ≤ p₁ + 2353` and
     covering `[1158, 2351]`, so `t - p₂ ∈ [1450, 2351]` lifts immediately via `insert p₂ T`.
3. **Raised-exponent doubling & symmetric multiplicative lifting over `p₂^a₂` and `p₃^a₃`:**
   When `(e₁₂₀₁, a₁) = (2, 1)` (resp. `(1, 2)`), inserting the two disjoint proper square divisors
   `385 · q²` and `1155 · q²` (`q = 1201` resp. `q = p₁`) into `A₀` via `cover_insert_sym` preserves
   symmetric `[3603, S - 3603]` coverage and (with `100 · d₁ ≤ 101 · S₀`) enforces
   `1155 · 1201^eQ · p₁^a1 ≤ 680 · S_base` in all three exponent cases. Lifting `A_base` over
   `p₂^a₂` (`p₂ < 2121`) and `p₃^a₃` (`p₃ < 8264`) yields `A₂ ⊆ n.properDivisors` covering
   `[3603, S(A₂) - 3603]` with `n ≤ 680 · S(A₂)`, so `715 · Δ < n` forces `Δ ≤ S(A₂) - 3603`
   unconditionally, contradicting `n.Weird` by complement.
-/

namespace Erdos470Cutoff1203P1201H1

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

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallDivs.any (fun d => decide (n % d = 0))

private lemma not_prime_of_hasSmallDiv {p : ℕ} (hp : p.Prime) (hgt : 41 < p)
    (hdiv : hasSmallDiv p = true) : False := by
  obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
  have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
  have hd_bounds : 2 ≤ d ∧ d ≤ 41 := by
    have : smallDivs.all (fun x => decide (2 ≤ x) && decide (x ≤ 41)) = true := by decide
    have hx := List.all_eq_true.mp this d hd_mem
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2⟩
  rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl <;> omega

private lemma prime_ge_1213 {p : ℕ} (hp : p.Prime) (h : 1203 ≤ p) : 1213 ≤ p := by
  by_contra hlt
  have hall : (List.range 10).all (fun i => hasSmallDiv (1203 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 1203) (List.mem_range.mpr (by omega))
  rw [show 1203 + (p - 1203) = p by omega] at hi
  exact not_prime_of_hasSmallDiv hp (by omega) hi

private lemma prime_ge_1217 {p : ℕ} (hp : p.Prime) (h : 1215 ≤ p) : 1217 ≤ p := by
  by_contra hlt
  have hall : (List.range 2).all (fun i => hasSmallDiv (1215 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 1215) (List.mem_range.mpr (by omega))
  rw [show 1215 + (p - 1215) = p by omega] at hi
  exact not_prime_of_hasSmallDiv hp (by omega) hi

private lemma prime_ge_1223 {p : ℕ} (hp : p.Prime) (h : 1219 ≤ p) : 1223 ≤ p := by
  by_contra hlt
  have hall : (List.range 4).all (fun i => hasSmallDiv (1219 + i)) = true := by decide
  have hi := List.all_eq_true.mp hall (p - 1219) (List.mem_range.mpr (by omega))
  rw [show 1219 + (p - 1219) = p by omega] at hi
  exact not_prime_of_hasSmallDiv hp (by omega) hi

private def primes67 : List ℕ :=
  [1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
   1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433,
   1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531,
   1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621,
   1627, 1637, 1657, 1663, 1667, 1669, 1693]

private lemma primes67_complete_aux :
    (List.range 483).all (fun i =>
      let p := 1213 + i
      primes67.contains p || hasSmallDiv p) = true := by decide +kernel

private lemma mem_primes67_of_prime {p : ℕ} (hp : p.Prime) (hlo : 1213 ≤ p) (hhi : p < 1696) :
    p ∈ primes67 := by
  have hi : p - 1213 ∈ List.range 483 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp primes67_complete_aux (p - 1213) hi
  have heq : 1213 + (p - 1213) = p := by omega
  rw [heq] at hall
  rcases Bool.or_eq_true_iff.mp hall with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact False.elim (not_prime_of_hasSmallDiv hp (by omega) hdiv)

private lemma prime_1201 : Nat.Prime 1201 := by decide +kernel

private lemma tail_ratio_bound {eQ p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1200 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1201 * b1 * b2 * b3) := by
  have hQ : sigmaPE 1201 eQ * 1200 < 1201 ^ eQ * 1201 :=
    sigmaPE_mul_sub_lt_of_le (b := 1201) (by decide) le_rfl eQ
  have h1 : sigmaPE p1 a1 * (b1 - 1) < p1 ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hQ h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1200 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1201 eQ * 1200) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1201 ^ eQ * 1201) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1201 * b1 * b2 * b3) := by ring

private lemma p1_lt_1696 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1696 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1696) (b2 := 1698) (b3 := 1700) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  have hconst : 2304 * 1201 * 1696 * 1698 * 1700 ≤
      2 * (1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155) <
      (2 * n) * ((1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155) := by
    calc s * ((1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155)
        = s * (1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1696 * 1698 * 1700) := hlt
      _ ≤ n * (2 * (1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * (1696 - 1) * (1698 - 1) * (1700 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_2121 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1213 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2121 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1213) (b2 := 2121) (b3 := 2123) (by decide) (by decide) (by decide)
    hp1 (by omega) (by omega)
  have hconst : 2304 * 1201 * 1213 * 2121 * 2123 ≤
      2 * (1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155) <
      (2 * n) * ((1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155) := by
    calc s * ((1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155)
        = s * (1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1213 * 2121 * 2123) := hlt
      _ ≤ n * (2 * (1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * (1213 - 1) * (2121 - 1) * (2123 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_8264 {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1213 ≤ p1) (hp2 : 1217 ≤ p2)
    (hAb : 2 * (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 8264 := by
  by_contra hge
  have hlt := tail_ratio_bound (eQ := eQ) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 1213) (b2 := 1217) (b3 := 8264) (by decide) (by decide) (by decide)
    hp1 hp2 (by omega)
  have hconst : 2304 * 1201 * 1213 * 1217 * 8264 ≤
      2 * (1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155) <
      (2 * n) * ((1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155) := by
    calc s * ((1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155)
        = s * (1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155 := by ring
      _ < n * (2304 * 1201 * 1213 * 1217 * 8264) := hlt
      _ ≤ n * (2 * (1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1200 * (1213 - 1) * (1217 - 1) * (8264 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_mul_715_lt_1431n {eQ p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 1213 ≤ p1) (hp2 : 1217 ≤ p2) (hp3 : 1223 ≤ p3) :
    715 * (2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
      1431 * (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hlt := tail_ratio_bound (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3)
    (b1 := 1213) (b2 := 1217) (b3 := 1223) (by decide) (by decide) (by decide)
    hp1 hp2 hp3
  have hconst : 715 * (2304 * 1201 * 1213 * 1217 * 1223) ≤
      1431 * (1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155 := by norm_num
  set n := 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : (715 * s) * ((1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155) <
      (1431 * n) * ((1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155) := by
    calc (715 * s) * ((1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155)
        = 715 * (s * (1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155) := by ring
      _ < 715 * (n * (2304 * 1201 * 1213 * 1217 * 1223)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (715 * (2304 * 1201 * 1213 * 1217 * 1223)) := by ring
      _ ≤ n * (1431 * (1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (1431 * n) * ((1200 * (1213 - 1) * (1217 - 1) * (1223 - 1)) * 1155) := by ring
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
  (divs1155 ++ (divs1155.flatMap fun d => [d * 1201, d * p1]) ++
    divs1155Prop.map (· * (1201 * p1))).reverse

private def bdryExceptions : List (ℕ × ℕ) :=
  [(1217, 3570), (1229, 3582), (1231, 3582)]

private def checkP1 (p1 : ℕ) : Bool :=
  let L := sub63 p1
  let S := L.sum
  let d1 := 1155 * 1201 * p1
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (100 * d1 ≤ 101 * S) &&
  decide (1679442297 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3603) && decide (S - 3603 ≤ iv.2)) &&
  (if bdryExceptions.any (fun e => e.1 == p1) then
    ivs.any (fun iv => decide (iv.1 ≤ 1158) && decide (2351 ≤ iv.2))
   else true) &&
  (List.range 300).all (fun k =>
    let t := 6 + 12 * k
    bdryExceptions.contains (p1, t) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma all67_ok : primes67.all checkP1 = true := by decide +kernel

private lemma bdryExceptions_bounds {p1 Δ : ℕ} (h : (p1, Δ) ∈ bdryExceptions) :
    3570 ≤ Δ ∧ Δ ≤ p1 + 2353 ∧ bdryExceptions.any (fun e => e.1 == p1) = true := by
  have hall : bdryExceptions.all (fun e =>
      decide (3570 ≤ e.2) && decide (e.2 ≤ e.1 + 2353) &&
      bdryExceptions.any (fun f => f.1 == e.1)) = true := by decide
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

private lemma cover_insert_sym {A : Finset ℕ} {L x : ℕ}
    (hx : x ∉ A) (hx_le : x + 2 * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ (∑ d ∈ insert x A, d) - L → ∃ T ⊆ insert x A, ∑ d ∈ T, d = t := by
  rw [Finset.sum_insert hx]
  intro t ht1 ht2
  by_cases h1 : t ≤ (∑ d ∈ A, d) - L
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 h1
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x A), hs⟩
  · have hlo : L ≤ t - x := by omega
    have hhi : t - x ≤ (∑ d ∈ A, d) - L := by omega
    obtain ⟨T, hT, hs⟩ := hcov (t - x) hlo hhi
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert (fun h => hx (hT h)), hs]; omega

/- ### Part 5: Main Theorem `h1_proof` -/

private lemma h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1201, eQ)]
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
  rcases hys with ⟨hp1_1203, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1201 eQ * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1201) eQ
    have h2 := pow_pos hp1_p.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp1_1213 : 1213 ≤ p1 := prime_ge_1213 hp1_p hp1_1203
  have hp2_1217 : 1217 ≤ p2 := prime_ge_1217 hp2_p (by omega)
  have hp3_1223 : 1223 ≤ p3 := prime_ge_1223 hp3_p (by omega)
  have hAb_raw : 2 * (1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1201 eQ * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 1696 := p1_lt_1696 hp12 hp23 hAb_raw
  have hp2_lt : p2 < 2121 := p2_lt_2121 hp1_1213 hp23 hAb_raw
  have hp3_lt : p3 < 8264 := p3_lt_8264 hp1_1213 hp2_1217 hAb_raw
  have hp1_mem : p1 ∈ primes67 := mem_primes67_of_prime hp1_p hp1_1213 hp1_lt
  have hp1_le_1693 : p1 ≤ 1693 := by
    have hle : primes67.all (fun x => decide (x ≤ 1693)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hle p1 hp1_mem)
  -- Restrict (eQ, a1) ∈ {(1, 1), (2, 1), (1, 2)} from n < 10^21
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hQ_le_pow : 1201 ≤ 1201 ^ eQ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1201) heQ_lo
  have heQ_le2 : eQ ≤ 2 := by
    by_contra hgt
    have hq3 : 1201 ^ 3 ≤ 1201 ^ eQ := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1201 ^ 3 * 1213 * 1217 * 1223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        (le_trans hp1_1213 hp1_le_pow)) (le_trans hp2_1217 hp2_le_pow)) (le_trans hp3_1223 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 3 * 1213 * 1217 * 1223 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have ha3 : 1213 ^ 3 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_1213 3) (Nat.pow_le_pow_right hp1_p.pos (by omega))
    have h1 : 1155 * 1201 * 1213 ^ 3 * 1217 * 1223 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hQ_le_pow)
        ha3) (le_trans hp2_1217 hp2_le_pow)) (le_trans hp3_1223 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 * 1213 ^ 3 * 1217 * 1223 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (eQ = 2 ∧ a1 = 2) := by
    rintro ⟨heQ2, ha12⟩
    have ha2 : 1213 ^ 2 ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_1213 2
    have h1 : 1155 * 1201 ^ 2 * 1213 ^ 2 * 1217 * 1223 ≤ n := by
      rw [hn_eq, heQ2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1201 ^ 2)) ha2)
        (le_trans hp2_1217 hp2_le_pow)) (le_trans hp3_1223 hp3_le_pow)
    have h2 : LIMIT ≤ 1155 * 1201 ^ 2 * 1213 ^ 2 * 1217 * 1223 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Modular congruence Δ % 12 = 6 and upper bound 715 * Δ < n
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1201))).mul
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
  have h715_Del : 715 * Δ < n := by
    have h := sigma_mul_715_lt_1431n (eQ := eQ) (a1 := a1) (a2 := a2) (a3 := a3)
      hp1_1213 hp2_1217 hp3_1223
    rw [← hn_eq, ← hsig_eq] at h
    dsimp only [Δ]; omega
  -- Extract verified properties of sub63 p1 from all67_ok
  have hck := List.all_eq_true.mp all67_ok p1 hp1_mem
  dsimp only [checkP1] at hck
  set L0 := sub63 p1
  set S0 := L0.sum
  set d1 := 1155 * 1201 * p1
  set dBase := 1155 * 1201 ^ eQ * p1 ^ a1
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
  have hS0_ge : 1679442297 ≤ S0 := of_decide_eq_true hS0_b
  have hA0_cov_main : ∀ t, 3603 ≤ t → t ≤ (∑ d ∈ A0, d) - 3603 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 3603 := of_decide_eq_true hcond.1
    have hhi : S0 - 3603 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hd1_dvd_base : d1 ∣ dBase := by
    have hQ_eq : 1201 ^ eQ = 1201 * 1201 ^ (eQ - 1) := by
      conv_lhs => rw [show eQ = (eQ - 1) + 1 by omega, pow_succ']
    have hp1_eq : p1 ^ a1 = p1 * p1 ^ (a1 - 1) := by
      conv_lhs => rw [show a1 = (a1 - 1) + 1 by omega, pow_succ']
    refine ⟨1201 ^ (eQ - 1) * p1 ^ (a1 - 1), ?_⟩
    dsimp only [d1, dBase]; rw [hQ_eq, hp1_eq]; ring
  have hd1_le_base : d1 ≤ dBase :=
    Nat.le_of_dvd (by
      have h1 := pow_pos (by decide : 0 < 1201) eQ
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
      have h1 : d < dBase := lt_of_lt_of_le hd_lt hd1_le_base
      have h2 : dBase ≤ dBase * p2 ^ a2 * p3 ^ a3 :=
        le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos a2))
          (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
      exact lt_of_lt_of_le h1 h2
  -- Prove ¬ p2 ∣ dBase and ¬ p3 ∣ dBase (and hence ¬ p2 ∣ d1)
  have hndvd_base : ∀ q : ℕ, q.Prime → p1 < q → ¬ q ∣ dBase := by
    intro q hq hqp hd
    dsimp only [dBase] at hd
    rcases hq.dvd_mul.mp hd with h1 | hp1d
    · rcases hq.dvd_mul.mp h1 with h1155 | h1201
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq prime_1201).mp (hq.dvd_of_dvd_pow h1201); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq hp1_p).mp (hq.dvd_of_dvd_pow hp1d); omega
  have hndvd_base_p2 : ¬ p2 ∣ dBase := hndvd_base p2 hp2_p (by omega)
  have hndvd_base_p3 : ¬ p3 ∣ dBase := hndvd_base p3 hp3_p (by omega)
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := fun h => hndvd_base_p2 (dvd_trans h hd1_dvd_base)
  -- Helper: p2 is a proper divisor of n
  have hp2_prop : p2 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _) _
    · rw [hn_eq]
      have h1 : 1 * p2 * 1 < 1155 * 1201 ^ eQ * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        have hpre : 1 < 1155 * 1201 ^ eQ * p1 ^ a1 := by
          have hq := pow_pos (by decide : 0 < 1201) eQ
          have hp := pow_pos hp1_p.pos a1
          have h3 : 1155 * 1 * 1 ≤ 1155 * 1201 ^ eQ * p1 ^ a1 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq) hp
          clear * - h3; omega
        have hp3pos : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
        have ha : 1 * p2 < (1155 * 1201 ^ eQ * p1 ^ a1) * p2 ^ a2 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre hp2_p.pos)
            (Nat.mul_le_mul_left _ hp2_le_pow)
        exact lt_of_lt_of_le (by simpa using ha) (Nat.le_mul_of_pos_right _ hp3pos)
      simpa only [one_mul, mul_one, dBase] using h1
  -- Main case split: Δ ≥ 3603 (doubled base + symmetric lifts) vs Δ < 3603 (sub63 + single p2 shift)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 3603 ≤ Δ
    · -- Construct ABase ⊆ properDivisors(dBase) with dBase ≤ 680 * ∑ ABase and [3603, S - 3603] coverage
      have hABase_ex : ∃ ABase : Finset ℕ,
          (∀ d ∈ ABase, d ∣ dBase ∧ d < dBase) ∧
          1679442297 ≤ ∑ d ∈ ABase, d ∧
          dBase ≤ 680 * (∑ d ∈ ABase, d) ∧
          (∀ t, 3603 ≤ t → t ≤ (∑ d ∈ ABase, d) - 3603 → ∃ T ⊆ ABase, ∑ d ∈ T, d = t) := by
        have hea : (eQ = 1 ∧ a1 = 1) ∨ (eQ = 2 ∧ a1 = 1) ∨ (eQ = 1 ∧ a1 = 2) := by omega
        rcases hea with ⟨he1, ha1⟩ | ⟨he2, ha1⟩ | ⟨he1, ha2⟩
        · refine ⟨A0, ?_, by rw [hA0_sum]; exact hS0_ge, ?_, hA0_cov_main⟩
          · intro d hd; obtain ⟨h1, h2⟩ := hA0_div d hd
            exact ⟨dvd_trans h1 hd1_dvd_base, lt_of_lt_of_le h2 hd1_le_base⟩
          · have hdb : dBase = d1 := by dsimp only [dBase, d1]; rw [he1, ha1]; ring
            rw [hdb, hA0_sum]; clear * - hratio; omega
        · -- (eQ, a1) = (2, 1): insert x1 = 385 * 1201^2 and x2 = 1155 * 1201^2 into A0
          have hdb : dBase = 1155 * 1201 ^ 2 * p1 := by dsimp only [dBase]; rw [he2, ha1]; ring
          set x1 : ℕ := 385 * 1201 ^ 2
          set x2 : ℕ := 1155 * 1201 ^ 2
          have hndvd_sq : ¬ 1201 ^ 2 ∣ d1 := by
            intro ⟨k, hk⟩
            have h1 : 1201 * (1201 * k) = 1201 * (1155 * p1) := by dsimp only [d1] at hk; linarith
            have h2 : 1201 * k = 1155 * p1 := Nat.eq_of_mul_eq_mul_left (by decide) h1
            have hdvd : 1201 ∣ 1155 * p1 := ⟨k, h2.symm⟩
            rcases prime_1201.dvd_mul.mp hdvd with h1155 | hp1d
            · have := Nat.le_of_dvd (by decide) h1155; omega
            · have := (Nat.prime_dvd_prime_iff_eq prime_1201 hp1_p).mp hp1d; omega
          have hx1_not : x1 ∉ A0 := fun h => hndvd_sq (dvd_trans ⟨385, by dsimp only [x1]; ring⟩ (hA0_div x1 h).1)
          have hx2_not0 : x2 ∉ A0 := fun h => hndvd_sq (dvd_trans ⟨1155, by dsimp only [x2]; ring⟩ (hA0_div x2 h).1)
          have hx2_not : x2 ∉ insert x1 A0 := by
            rw [Finset.mem_insert]; push Not
            exact ⟨by dsimp only [x1, x2]; norm_num, hx2_not0⟩
          have hx1_le : x1 + 2 * 3603 ≤ (∑ d ∈ A0, d) + 1 := by
            rw [hA0_sum]; dsimp only [x1]; clear * - hS0_ge; omega
          have hcov1 := cover_insert_sym hx1_not hx1_le hA0_cov_main
          have hsum1 : ∑ d ∈ insert x1 A0, d = x1 + S0 := by rw [Finset.sum_insert hx1_not, hA0_sum]
          have hx2_le : x2 + 2 * 3603 ≤ (∑ d ∈ insert x1 A0, d) + 1 := by
            rw [hsum1]; dsimp only [x1, x2]; clear * - hS0_ge; omega
          have hcov2 := cover_insert_sym hx2_not hx2_le hcov1
          have hsum2 : ∑ d ∈ insert x2 (insert x1 A0), d = x2 + x1 + S0 := by
            rw [Finset.sum_insert hx2_not, hsum1]; ring
          refine ⟨insert x2 (insert x1 A0), ?_, by rw [hsum2]; omega, ?_, hcov2⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hd1
            · rw [hdb]; exact ⟨⟨p1, rfl⟩,
                lt_mul_of_one_lt_right (by dsimp only [x2]; norm_num) (by omega)⟩
            · rcases Finset.mem_insert.mp hd1 with rfl | hd0
              · rw [hdb]; exact ⟨⟨3 * p1, by dsimp only [x1]; ring⟩, by
                  dsimp only [x1]; have : 385 * 1201 ^ 2 < 1155 * 1201 ^ 2 := by norm_num
                  exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ (by omega))⟩
              · obtain ⟨h1, h2⟩ := hA0_div d hd0
                exact ⟨dvd_trans h1 hd1_dvd_base, lt_of_lt_of_le h2 hd1_le_base⟩
          · rw [hdb, hsum2]; dsimp only [x1, x2]
            have hS : 680 * (100 * d1) ≤ 680 * (101 * S0) := Nat.mul_le_mul_left 680 hratio
            have hrem : 53301 * d1 ≤ 680 * 101 * (1155 * 1201 ^ 2 + 385 * 1201 ^ 2) := by
              have hd1_le : d1 ≤ 1155 * 1201 * 1693 := by
                dsimp only [d1]; exact Nat.mul_le_mul_left _ hp1_le_1693
              exact le_trans (Nat.mul_le_mul_left 53301 hd1_le) (by norm_num)
            have htot : 101 * (1155 * 1201 ^ 2 * p1) ≤ 101 * (680 * (1155 * 1201 ^ 2 + 385 * 1201 ^ 2 + S0)) := by
              have hl : 101 * (1155 * 1201 ^ 2 * p1) = 680 * (100 * d1) + 53301 * d1 := by dsimp only [d1]; ring
              have hr : 101 * (680 * (1155 * 1201 ^ 2 + 385 * 1201 ^ 2 + S0)) =
                  680 * (101 * S0) + 680 * 101 * (1155 * 1201 ^ 2 + 385 * 1201 ^ 2) := by ring
              rw [hl, hr]
              exact Nat.add_le_add hS hrem
            exact Nat.le_of_mul_le_mul_left htot (by decide)
        · -- (eQ, a1) = (1, 2): insert y1 = 385 * p1^2 and y2 = 1155 * p1^2 into A0
          have hdb : dBase = 1155 * 1201 * p1 ^ 2 := by dsimp only [dBase]; rw [he1, ha2]; ring
          set y1 : ℕ := 385 * p1 ^ 2
          set y2 : ℕ := 1155 * p1 ^ 2
          have hndvd_sq : ¬ p1 ^ 2 ∣ d1 := by
            intro ⟨k, hk⟩
            have h1 : p1 * (p1 * k) = p1 * (1155 * 1201) := by dsimp only [d1] at hk; linarith
            have h2 : p1 * k = 1155 * 1201 := Nat.eq_of_mul_eq_mul_left hp1_p.pos h1
            have hdvd : p1 ∣ 1155 * 1201 := ⟨k, h2.symm⟩
            rcases hp1_p.dvd_mul.mp hdvd with h1155 | h1201
            · have := Nat.le_of_dvd (by decide) h1155; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp1_p prime_1201).mp h1201; omega
          have hy1_not : y1 ∉ A0 := fun h => hndvd_sq (dvd_trans ⟨385, by dsimp only [y1]; ring⟩ (hA0_div y1 h).1)
          have hy2_not0 : y2 ∉ A0 := fun h => hndvd_sq (dvd_trans ⟨1155, by dsimp only [y2]; ring⟩ (hA0_div y2 h).1)
          have hy2_not : y2 ∉ insert y1 A0 := by
            rw [Finset.mem_insert]; push Not
            refine ⟨?_, hy2_not0⟩
            dsimp only [y1, y2]
            have hp1sq : 0 < p1 ^ 2 := pow_pos hp1_p.pos 2
            omega
          have hy1_le : y1 + 2 * 3603 ≤ (∑ d ∈ A0, d) + 1 := by
            rw [hA0_sum]; dsimp only [y1]
            have hsq : p1 ^ 2 ≤ 1693 ^ 2 := Nat.pow_le_pow_left hp1_le_1693 2
            clear * - hsq hS0_ge; omega
          have hcov1 := cover_insert_sym hy1_not hy1_le hA0_cov_main
          have hsum1 : ∑ d ∈ insert y1 A0, d = y1 + S0 := by rw [Finset.sum_insert hy1_not, hA0_sum]
          have hy2_le : y2 + 2 * 3603 ≤ (∑ d ∈ insert y1 A0, d) + 1 := by
            rw [hsum1]; dsimp only [y1, y2]
            have h1 : 101 * (385 * p1 ^ 2) + 138715500 * p1 ≤ 101 * (385 * p1 ^ 2 + S0) := by
              have h100 : 100 * d1 = 138715500 * p1 := by dsimp only [d1]; ring
              rw [h100] at hratio
              clear * - hratio; omega
            have h2 : 101 * (1155 * p1 ^ 2 + 2 * 3603) ≤ 101 * (385 * p1 ^ 2) + 138715500 * p1 := by
              have ha : p1 ^ 2 ≤ 1693 * p1 := by rw [sq]; exact Nat.mul_le_mul_right p1 hp1_le_1693
              have hlin : 77770 * p1 ^ 2 + 727806 ≤ 138715500 * p1 := by
                have hb : 77770 * p1 ^ 2 ≤ 77770 * (1693 * p1) := Nat.mul_le_mul_left 77770 ha
                have hc : 77770 * (1693 * p1) = 131664610 * p1 := by ring
                rw [hc] at hb
                clear * - hb hp1_1213; omega
              have hsplit : 101 * (1155 * p1 ^ 2 + 2 * 3603) = 101 * (385 * p1 ^ 2) + (77770 * p1 ^ 2 + 727806) := by ring
              rw [hsplit]
              exact Nat.add_le_add_left hlin _
            have h3 : 101 * (1155 * p1 ^ 2 + 2 * 3603) ≤ 101 * (385 * p1 ^ 2 + S0) := le_trans h2 h1
            exact Nat.le_succ_of_le (Nat.le_of_mul_le_mul_left h3 (by decide))
          have hcov2 := cover_insert_sym hy2_not hy2_le hcov1
          have hsum2 : ∑ d ∈ insert y2 (insert y1 A0), d = y2 + y1 + S0 := by
            rw [Finset.sum_insert hy2_not, hsum1]; ring
          refine ⟨insert y2 (insert y1 A0), ?_, by rw [hsum2]; omega, ?_, hcov2⟩
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hd1
            · rw [hdb]; exact ⟨⟨1201, by dsimp only [y2]; ring⟩,
                Nat.mul_lt_mul_of_pos_right (by norm_num : 1155 < 1155 * 1201) (pow_pos hp1_p.pos 2)⟩
            · rcases Finset.mem_insert.mp hd1 with rfl | hd0
              · rw [hdb]; exact ⟨⟨3 * 1201, by dsimp only [y1]; ring⟩,
                  Nat.mul_lt_mul_of_pos_right (by norm_num : 385 < 1155 * 1201) (pow_pos hp1_p.pos 2)⟩
              · obtain ⟨h1, h2⟩ := hA0_div d hd0
                exact ⟨dvd_trans h1 hd1_dvd_base, lt_of_lt_of_le h2 hd1_le_base⟩
          · rw [hdb, hsum2]; dsimp only [y1, y2]
            have h100 : 100 * d1 = 138715500 * p1 := by dsimp only [d1]; ring
            have hS : 94326540000 * p1 ≤ 680 * (101 * S0) := by
              have hratio' : 138715500 * p1 ≤ 101 * S0 := by rw [← h100]; exact hratio
              have hmul := Nat.mul_le_mul_left 680 hratio'
              have hc : 680 * (138715500 * p1) = 94326540000 * p1 := by ring
              rwa [hc] at hmul
            have hrem : 34335455 * p1 ^ 2 ≤ 94326540000 * p1 := by
              have ha : p1 ^ 2 ≤ 1693 * p1 := by rw [sq]; exact Nat.mul_le_mul_right p1 hp1_le_1693
              have hb : 34335455 * p1 ^ 2 ≤ 34335455 * (1693 * p1) := Nat.mul_le_mul_left 34335455 ha
              have hc : 34335455 * (1693 * p1) = 58129925315 * p1 := by ring
              rw [hc] at hb
              exact le_trans hb (Nat.mul_le_mul_right p1 (by norm_num))
            have htot : 101 * (1155 * 1201 * p1 ^ 2) ≤ 101 * (680 * (1155 * p1 ^ 2 + 385 * p1 ^ 2 + S0)) := by
              have hl : 101 * (1155 * 1201 * p1 ^ 2) = 34335455 * p1 ^ 2 + 105767200 * p1 ^ 2 := by ring
              have hr : 101 * (680 * (1155 * p1 ^ 2 + 385 * p1 ^ 2 + S0)) = 680 * (101 * S0) + 105767200 * p1 ^ 2 := by ring
              rw [hl, hr]
              exact Nat.add_le_add_right (le_trans hrem hS) _
            exact Nat.le_of_mul_le_mul_left htot (by decide)
      -- Lift ABase over p2^a2 then p3^a3
      obtain ⟨ABase, hABase_div, hSBase_ge, hBase_rat, hABase_cov⟩ := hABase_ex
      have hndvd_ABase_p2 : ∀ d ∈ ABase, ¬ p2 ∣ d := fun d hd h =>
        hndvd_base_p2 (dvd_trans h (hABase_div d hd).1)
      have hstep2 : 2 * 3603 + p2 * 3603 ≤ (∑ d ∈ ABase, d) + 1 := by
        clear * - hp2_lt hSBase_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1217; omega) hndvd_ABase_p2 hstep2 hABase_cov a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_base_p3 (dvd_trans hxd (hABase_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1679442297 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum]
        exact le_trans hSBase_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 3603 + p3 * 3603 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1223; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hABase_div x hx
        rw [Nat.mem_properDivisors]
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_eq]
          have h1 : x * p2 ^ j < dBase * p2 ^ a2 := by
            have ha : x * p2 ^ j < dBase * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : dBase * p2 ^ j ≤ dBase * p2 ^ a2 := Nat.mul_le_mul_left dBase (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < dBase * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : dBase * p2 ^ a2 * p3 ^ k ≤ dBase * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : ∑ d ∈ A2, d = (∑ d ∈ ABase, d) * sigmaPE p2 a2 * sigmaPE p3 a3 := by
        rw [hA2_sum, hA1_sum]
      have hS2_ge : 1679442297 ≤ ∑ d ∈ A2, d := by
        rw [hS2_eq]
        have hpos : 0 < sigmaPE p2 a2 * sigmaPE p3 a3 := Nat.mul_pos (sigmaPE_pos p2 a2) (sigmaPE_pos p3 a3)
        rw [mul_assoc]; exact le_trans hSBase_ge (Nat.le_mul_of_pos_right _ hpos)
      have hn_le_S2 : n ≤ 680 * (∑ d ∈ A2, d) := by
        rw [hn_eq, hS2_eq]
        have h1 : dBase * p2 ^ a2 * p3 ^ a3 ≤ 680 * (∑ d ∈ ABase, d) * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBase_rat)
        have h2 : (∑ d ∈ ABase, d) * p2 ^ a2 * p3 ^ a3 ≤ (∑ d ∈ ABase, d) * sigmaPE p2 a2 * sigmaPE p3 a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)) (sigmaPE_ge_pow p3 a3)
        have h3 : 680 * (∑ d ∈ ABase, d) * p2 ^ a2 * p3 ^ a3 = 680 * ((∑ d ∈ ABase, d) * p2 ^ a2 * p3 ^ a3) := by ring
        rw [h3] at h1
        exact le_trans h1 (Nat.mul_le_mul_left 680 h2)
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 3603 := by
        rw [← hA2_sum]; clear * - h715_Del hn_le_S2 hS2_ge; omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 3603 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 300 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hexcept | hcov_direct
      · -- Boundary exception: (p1, Δ) ∈ bdryExceptions -> lift Δ - p2 ∈ [1158, 2351] via insert p2 T
        have hmem_bdry : (p1, Δ) ∈ bdryExceptions := List.contains_iff_mem.mp hexcept
        obtain ⟨hD_lo, hD_hi, hcond_bdry⟩ := bdryExceptions_bounds hmem_bdry
        rw [if_pos hcond_bdry] at hbdry_iv
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hbdry_iv
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 ≤ 1158 := of_decide_eq_true hcond.1
        have hhi : 2351 ≤ iv.2 := of_decide_eq_true hcond.2
        have hrem_lo : 1158 ≤ Δ - p2 := by clear * - hD_lo hp2_lt; omega
        have hrem_hi : Δ - p2 ≤ 2351 := by clear * - hD_hi hp12; omega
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

end Erdos470Cutoff1203P1201H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 :=
  Erdos470Cutoff1203P1201H1.h1_proof
