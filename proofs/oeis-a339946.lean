import OMAStatements.S_oeis_a339946
-- oeis-a339946: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Bala's supercongruence a_m(p) ≡ a_m(1) (mod p^5) for A339946

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/VictorLiwentao/fc-palomar-proofs at commit 91184b57
(`FCPalomar/OeisA339946/Solution.lean`); the definitions of `legendreP`, `mobius` and `am` come
from the statement. The original copyright and licence notice follows.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# OEIS A339946 and A361717: Bala's prime-level supercongruences

This file proves three statements of Peter Bala.
- `am_congr`: for every $m \ge 1$ and every prime $p \ge 7$, $a_m(p) \equiv a_m(1) = 2 \pmod{p^5}$,
  where $a_m(n) = [x^{mn}]\, 1/P_n\bigl(\frac{1-x}{1+x}\bigr)$ (A339946, Mar 2022).
- `a339946_congr`: the case $m = 1$, $a(p) \equiv a(1) \pmod{p^5}$ (A339946, Dec 2020).
- `a361717_conj2`: $a(p-1) \equiv 1 - 2p - p^2 \pmod{p^3}$ for every prime $p \ne 3$, where
  $a(n) = \sum_{k<n} \binom{n-1}{k}^2 \binom{n+k}{k}$ (A361717, Conjecture 2).
It also proves the sharpness at $p = 5$: $a_m(5) \equiv 2 + 625m^2 \pmod{5^5}$ (`am_five`), so
$a_m(5) \equiv a_m(1) \pmod{5^5}$ exactly when $5 \mid m$ (`am_five_congr_iff`).

The same tools also give the known A357511 congruence (`a357511_congr`, not a Challenge statement):
$p^4$ divides the numerator of
$S(p-1) = \sum_{k=1}^{p-1} \frac1k \binom{p-1}{k}^2 \binom{p-1+k}{k}^2$ for every prime $p \ge 7$.
It is due to O. Kutal (2026) and to Z. Chen, Q. Wang and Y. Feng, *Mathematics* 14 (2026) 2832,
both with Lean proofs; the proof below is the same expansion.

## A339946

Put $Q_n(x) = \sum_k \binom{n}{k}^2 x^k$.
1. **Legendre bridge** (`shiftedLegendre_eq`). Rodrigues' formula
   (`Polynomial.factorial_mul_shiftedLegendre_eq`) and Leibniz' rule give
   $\tilde P_n(y) = \sum_k \binom{n}{k}^2 (-y)^k (1-y)^{n-k}$. At $y = \frac{x}{1+x}$, which is
   $\frac{1-t}{2}$ for $t = \frac{1-x}{1+x}$, this is $P_n(t) = (1+x)^{-n} Q_n(-x)$
   (`aeval_legendreP_mobius`). So $1/P_n(t) = (1+x)^n Q_n(-x)^{-1}$, the image of an integer series,
   because $Q_n(-x)$ has constant term $1$ (`inv_aeval_legendreP_mobius`). Hence
   $a_m(n) = c_m(n) \in \mathbb{Z}$ with $c_m(n) = [x^{mn}] (1+x)^n Q_n(-x)^{-1}$ (`am_eq_cz`).
2. **$n = 1$** (`cz_one`). $Q_1(-x) = 1 - x$, so $c_m(1) = [x^m] \frac{1+x}{1-x} = 2$.
3. **$n = p$, modulo $p^5$** (`cz_prime`). For odd $p$,
   $Q_p(-x) = 1 - x^p + V$ with $V = p^2 E$ and $E = \sum_{0<k<p} (-1)^k (\binom{p}{k}/p)^2 x^k$
   (`Qz_eq`). In `ZMod (p ^ 5)`, $V^3 = 0$, so with $S = (1 - x^p)^{-1}$,
   $(1 - x^p + V)^{-1} = S - V S^2 + V^2 S^3$. The powers of $S$ are supported on multiples of $p$.
   If a series $A$ vanishes at all multiples of $p$, then $[x^{pm}] A S^j = 0$
   (`coeff_mul_eq_zero`). This gives three terms.
   - $j = 0$: $(1+x)^p = 1 + x^p + W$ with $W$ vanishing at multiples of $p$, and
     $[x^{pm}] (1 + x^p) S = 2$ for $m \ge 1$ (`coeff_one_add_X_pow_mul_S`).
   - $j = 1$: $(1+x)^p V$ vanishes at all multiples of $p$, exactly in $\mathbb{Z}$ (`ann1`). At $0$
     and at $tp$ with $t \ge 2$ this is a degree count. At $p$ the coefficient is
     $\sum_{0<k<p} (-1)^k \binom{p}{k}^3 = 0$, since $k \mapsto p - k$ changes its sign (`sym_sum`).
   - $j = 2$: $(1+x)^p V^2 = p^4 (1+x)^p E^2$. Modulo $p$, $(1+x)^p = 1 + x^p$ and
     $E \equiv \sum_{0<k<p} (-1)^k k^{-2} x^k$, since $k \binom{p}{k}/p = \binom{p-1}{k-1}
     \equiv (-1)^{k-1}$ (`choose_div_cast`). So the multiples of $p$ meet $E^2$ only at $x^p$, where
     the coefficient is $-\sum_k k^{-4} = 0$ in $\mathbb{F}_p$ for $p \ge 7$
     (`FiniteField.sum_pow_lt_card_sub_one`; `Ebar_sq_p`, `ann2`).
   So $c_m(p) \equiv 2 \pmod{p^5}$, and `am_congr` follows.
4. **$p = 5$** (`cz_five`). Steps 1–3 hold for every odd $p$ except the vanishing of the $j = 2$
   term (`cz_prime_gen`). For $p = 5$, $\sum_{k<5} k^{-4} = 4 \equiv -1$, so the $x^5$
   coefficient of $E^2$ is $1$ modulo $5$ (`Ebar5_sq`). Hence $P = (1+x)^5 V^2$ has coefficient
   $625$ at $x^5$ and $x^{10}$, and $0$ at the other multiples of $5$ (`coeff_P5`). The
   coefficients $g_m = [x^{5m}] P S^3$ satisfy $g_{m+3} - 3g_{m+2} + 3g_{m+1} - g_m = 0$, from
   $(1 - x^5)^3 P S^3 = P$ (`coeff_cube_mul`), with $g_0 = 0$, $g_1 = 625$, $g_2 = 2500$. So
   $g_m = 625m^2$ and $c_m(5) \equiv 2 + 625m^2 \pmod{5^5}$.

## A361717, Conjecture 2

The case $p = 2$ is a direct check. Let $p \ge 5$, work in `ZMod (p ^ 3)` and write
$H_j = \sum_{i \le j} i^{-1}$ (`hsum`) and $H^{(2)}_j = \sum_{i \le j} i^{-2}$ (`hsum2`).
1. **Products** (`choose_A`, `choose_B`, by induction on $k$). For $1 \le k \le p - 2$:
   $\binom{p-1+k}{k} \equiv \frac{p}{k}(1 + pH_{k-1}) \pmod{p^3}$ and
   $\binom{p-2}{k} \equiv (-1)^k (k+1)(1 - p(H_{k+1} - 1)) \pmod{p^2}$. Hence (`term_C`)
   $\binom{p-2}{k}^2 \binom{p-1+k}{k} \equiv p\frac{(k+1)^2}{k} + p^2 \frac{(k+1)^2}{k}
   (H_{k-1} - 2H_{k+1} + 2) \pmod{p^3}$.
2. **Wolstenholme** (`wolst`). Pairing $i$ with $p - i$ gives $2H_{p-1} = p\sum_i i^{-1}(p-i)^{-1}$,
   and the sum is $\equiv -H^{(2)}_{p-1} \equiv 0 \pmod p$. So $pH_{p-1} \equiv 0 \pmod{p^3}$.
3. **First-order part** (`partA`). $\sum_{k=1}^{p-2} \frac{(k+1)^2}{k} = \sum (k + 2) + H_{p-2}$, and
   step 2 with $(p-1)^{-1} \equiv -1 - p \pmod{p^2}$ gives $2p \sum \equiv 3p^2 - 4p$.
4. **Second-order part** (`partB`), modulo $p$, in the field `ZMod p`. Closed forms proved by
   induction (`S0`–`S3`): $\sum_{k \le n} H_{k-1} = nH_n - n$,
   $4\sum_{k \le n} kH_{k-1} = 2n(n+1)H_n - n^2 - 3n$ and
   $2\sum_{k \le n} H_{k-1}/k = H_n^2 - H^{(2)}_n$. With $n = p - 2 \equiv -2$, $H_{p-2} \equiv 1$ and
   $H^{(2)}_{p-2} \equiv -1$ (from $H_{p-1} \equiv H^{(2)}_{p-1} \equiv 0$), the second sum is
   $\equiv -\frac52$ (`Bsum_eq`).
5. So $a(p-1) \equiv 1 + \frac12(3p^2 - 4p) - \frac52 p^2 = 1 - 2p - p^2 \pmod{p^3}$
   (`a361717_zmod`).

## A357511

Let $p \ge 7$ and work in `ZMod (p ^ 4)`.
1. **Terms** (`V_formula`, by induction on $k$ from the ratios of consecutive binomials). For
   $1 \le k \le p - 1$, $\binom{p-1}{k}^2 \binom{p-1+k}{k}^2 \equiv p^2 k^{-2}(1 - 2p/k)$. So
   $\sum_k k^{-1} \binom{p-1}{k}^2 \binom{p-1+k}{k}^2 \equiv p^2 H(3) - 2p^3 H(4)$ (`sum_V_zero`).
2. **Harmonic sums.** $H(4) \equiv 0 \pmod p$ by the power sums in $\mathbb{F}_p$ (`p_cube_H4`).
   Pairing $k$ with $p - k$ gives $2H(3) = p\sum_k (3k^2 - 3pk + p^2) k^{-3}(p-k)^{-3}$, and the sum is
   $\equiv -3H(4) \equiv 0 \pmod p$; so $H(3) \equiv 0 \pmod{p^2}$ (`p_sq_H3`).
3. **Numerator** (`a357511_congr`). $M = (p-1)!\,S(p-1)$ is an integer, and steps 1 and 2 give
   $M \equiv 0 \pmod{p^4}$. From $S = n/d$ in lowest terms, $n (p-1)! = M d$, and $p \nmid (p-1)!$,
   so $p^4 \mid n$.

Some helpers are adapted from `FCPalomar/MosN8`: `natCast_mul_inv`, `castHom_natCast_inv`,
`sum_range_natCast` and the argument of `exists_mul_of_castHom_eq_zero`. The rest is written for
this package.

*References:*
- Peter Bala, [A339946](https://oeis.org/A339946), Dec 23, 2020, and comment of Mar 10, 2022.
- Peter Bala, [A361717](https://oeis.org/A361717), Mar 26, 2023.
- Peter Bala, [A357511](https://oeis.org/A357511), Oct 1, 2022.
- O. Kutal, proof of the A357513 conjecture (2026), linked from
  [A357513](https://oeis.org/A357513).
- Z. Chen, Q. Wang, Y. Feng, *Mathematics* 14 (2026) 2832.
-/


namespace OeisA339946

open OMA.S_oeis_a339946

open Finset PowerSeries

/-- OEIS A339946: $a(n) = [x^n]\, 1/P_n\bigl(\frac{1-x}{1+x}\bigr)$. -/
noncomputable def a339946 (n : ℕ) : ℚ := coeff n (Polynomial.aeval mobius (legendreP n))⁻¹

/-- OEIS A361717: $a(n) = \sum_{k=0}^{n-1} \binom{n-1}{k}^2 \binom{n+k}{k}$. -/
def a361717 (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (n - 1).choose k ^ 2 * (n + k).choose k

/-- $S(n) = \sum_{k=1}^{n} \frac1k \binom{n}{k}^2 \binom{n+k}{k}^2$. -/
def s357511 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ) * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2

/-- OEIS A357511: $a(n)$ is the numerator of $S(n)$; the empty sum gives $a(0) = 0$. -/
def a357511 (n : ℕ) : ℤ := (s357511 n).num

/-! ## Part 1. Series supported on, or vanishing on, the multiples of `p` -/

section General

variable {R : Type*} [CommRing R]

/-- `B` vanishes off the multiples of `p`. -/
def PSupp (p : ℕ) (B : R⟦X⟧) : Prop := ∀ n, ¬ p ∣ n → coeff n B = 0

/-- `A` vanishes on the multiples of `p`. -/
def PAnn (p : ℕ) (A : R⟦X⟧) : Prop := ∀ t, coeff (p * t) A = 0

theorem PSupp.mul {p : ℕ} {A B : R⟦X⟧} (hA : PSupp p A) (hB : PSupp p B) :
    PSupp p (A * B) := by
  intro n hn
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : p ∣ ij.1
  · have : ¬ p ∣ ij.2 := fun h => hn (hij ▸ dvd_add hi h)
    rw [hB _ this, mul_zero]
  · rw [hA _ hi, zero_mul]

theorem PSupp.one (p : ℕ) : PSupp p (1 : R⟦X⟧) := fun n hn => by
  rw [coeff_one, if_neg (fun h : n = 0 => hn (h ▸ dvd_zero p))]

theorem PSupp.pow {p : ℕ} {B : R⟦X⟧} (hB : PSupp p B) (n : ℕ) : PSupp p (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact PSupp.one p
  | succ n ih => rw [pow_succ]; exact ih.mul hB

theorem coeff_mul_eq_zero {p : ℕ} {A B : R⟦X⟧} (hA : PAnn p A) (hB : PSupp p B) (m : ℕ) :
    coeff (p * m) (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hj : p ∣ ij.2
  · have hi : p ∣ ij.1 := by
      have h := dvd_mul_right p m
      rw [← hij] at h
      exact (Nat.dvd_add_left hj).1 h
    obtain ⟨t, ht⟩ := hi
    rw [ht, hA t, zero_mul]
  · rw [hB _ hj, mul_zero]

theorem PAnn.add {p : ℕ} {A B : R⟦X⟧} (hA : PAnn p A) (hB : PAnn p B) : PAnn p (A + B) :=
  fun t => by rw [map_add, hA t, hB t, add_zero]

theorem PAnn.X_pow_mul {p : ℕ} {A : R⟦X⟧} (hA : PAnn p A) : PAnn p (X ^ p * A) := fun t => by
  rw [coeff_X_pow_mul']
  split_ifs
  · rw [← Nat.mul_sub_one]; exact hA _
  · rfl

theorem PAnn.map {S : Type*} [CommRing S] (f : R →+* S) {p : ℕ} {A : R⟦X⟧} (hA : PAnn p A) :
    PAnn p (PowerSeries.map f A) := fun t => by rw [coeff_map, hA t, map_zero]

/-- Coefficients vanish above the sum of the degree bounds. -/
theorem coeff_mul_eq_zero_of_lt {A B : R⟦X⟧} {a b n : ℕ} (hA : ∀ i, a < i → coeff i A = 0)
    (hB : ∀ j, b < j → coeff j B = 0) (hn : a + b < n) : coeff n (A * B) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : a < ij.1
  · rw [hA _ hi, zero_mul]
  · rw [hB _ (by omega), mul_zero]

/-- `S p = 1 / (1 - X ^ p)`. -/
def S (p : ℕ) : R⟦X⟧ := mk fun n => if p ∣ n then 1 else 0

theorem S_supp (p : ℕ) : PSupp p (S p : R⟦X⟧) := fun n hn => by
  rw [S, coeff_mk, if_neg hn]

theorem one_sub_X_pow_mul_S {p : ℕ} (hp : 0 < p) : (1 - X ^ p) * (S p : R⟦X⟧) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one, S, coeff_mk, coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.2 hp]
  · rw [if_neg hn.ne']
    by_cases hpn : p ≤ n
    · have hd : p ∣ n - p ↔ p ∣ n := by
        rw [Nat.dvd_sub_self_right]
        exact ⟨fun h => h.elim id fun h => le_antisymm h hpn ▸ dvd_refl p, Or.inl⟩
      rw [if_pos hpn]
      simp only [hd]
      split_ifs <;> simp
    · rw [if_neg hpn, if_neg (Nat.not_dvd_of_pos_of_lt hn (Nat.lt_of_not_le hpn))]
      simp

theorem coeff_one_add_X_pow (n i : ℕ) : coeff i ((1 + X : R⟦X⟧) ^ n) = n.choose i := by
  have : ((1 + X : R⟦X⟧)) ^ n = (((1 + Polynomial.X) ^ n : Polynomial R) : R⟦X⟧) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem W_ann {p : ℕ} (hp : 0 < p) : PAnn p ((1 + X : R⟦X⟧) ^ p - 1 - X ^ p) := fun t => by
  rw [map_sub, map_sub, coeff_one_add_X_pow, coeff_one, coeff_X_pow]
  rcases t with _ | _ | t
  · have : (0 : ℕ) ≠ p := hp.ne
    simp [this]
  · simp [hp.ne']
  · have h1 : p < p * (t + 2) := by nlinarith
    rw [Nat.choose_eq_zero_of_lt h1, if_neg (by positivity), if_neg h1.ne']
    simp

theorem coeff_one_add_X_pow_mul_S {p m : ℕ} (hp : 0 < p) (hm : 1 ≤ m) :
    coeff (p * m) ((1 + X : R⟦X⟧) ^ p * S p) = 2 := by
  have e : (1 + X : R⟦X⟧) ^ p * S p = ((1 + X) ^ p - 1 - X ^ p) * S p + S p + X ^ p * S p := by
    ring
  rw [e, map_add, map_add, coeff_mul_eq_zero (W_ann hp) (S_supp p), coeff_X_pow_mul',
    if_pos (Nat.le_mul_of_pos_right p hm), ← Nat.mul_sub_one, S, coeff_mk, coeff_mk,
    if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _)]
  norm_num

theorem right_inv_unique {A B C : R} (h1 : A * B = 1) (h2 : A * C = 1) : B = C := by
  calc B = B * (A * C) := by rw [h2, mul_one]
    _ = (A * B) * C := by ring
    _ = C := by rw [h1, one_mul]

end General

/-! ### The series `Q_n(-x)` and its inverse -/

/-- `Q_n(-x) = ∑ (-1)^k C(n,k)^2 x^k`. -/
def Qz (n : ℕ) : ℤ⟦X⟧ := mk fun k => (-1) ^ k * (n.choose k : ℤ) ^ 2

theorem constantCoeff_Qz (n : ℕ) : constantCoeff (Qz n) = ((1 : ℤˣ) : ℤ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, Qz, coeff_mk]; simp

theorem Qz_mul_inv (n : ℕ) : Qz n * invOfUnit (Qz n) 1 = 1 :=
  mul_invOfUnit _ _ (constantCoeff_Qz n)

/-- $c_m(n) = [x^{mn}]\,(1+x)^n Q_n(-x)^{-1}$, the integer value of `am m n`. -/
noncomputable def cz (m n : ℕ) : ℤ := coeff (m * n) ((1 + X) ^ n * invOfUnit (Qz n) 1)

theorem Qz_one : Qz 1 = 1 - X ^ 1 := by
  ext k
  rw [Qz, coeff_mk, map_sub, coeff_one, coeff_X_pow]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]

theorem cz_one (m : ℕ) (hm : 1 ≤ m) : cz m 1 = 2 := by
  have h : invOfUnit (Qz 1) 1 = S 1 := by
    refine right_inv_unique (Qz_mul_inv 1) ?_
    rw [Qz_one]; exact one_sub_X_pow_mul_S one_pos
  rw [cz, h, mul_one, ← one_mul m, coeff_one_add_X_pow_mul_S one_pos hm]

/-! ### Arithmetic modulo `p` -/

theorem sum_range_natCast {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (H : ZMod n → M) :
    ∑ x ∈ range n, H (x : ZMod n) = ∑ z : ZMod n, H z := by
  refine Finset.sum_nbij' (fun x => (x : ZMod n)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro a _; exact mem_range.2 (ZMod.val_lt a)
  · intro a ha; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 ha)]
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl

section ModP

variable {p : ℕ} [hp : Fact p.Prime]

theorem sum_inv_pow {j : ℕ} (hj : j < p - 1) : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ j = 0 := by
  rw [sum_range_natCast (fun z : ZMod p => (z⁻¹) ^ j)]
  exact (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun w => w ^ j)).trans
    (FiniteField.sum_pow_lt_card_sub_one (ZMod p) j (by rwa [ZMod.card]))

theorem natCast_ne_zero {i : ℕ} (h0 : 0 < i) (hi : i < p) : (i : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hi

theorem choose_pred_cast {j : ℕ} (hj : j < p) : (((p - 1).choose j : ℕ) : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.choose_succ_right_eq (p - 1) j
    have hc : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p - 1 - j + (j + 1) = p by omega, ZMod.natCast_self]
      linear_combination this
    have h' := congrArg (fun n : ℕ => (n : ZMod p)) h
    simp only [Nat.cast_mul, hc, ih (by omega)] at h'
    refine mul_right_cancel₀ (natCast_ne_zero (i := j + 1) (by omega) hj) ?_
    rw [h']
    push_cast
    ring

/-- `i * (C(p,i)/p) = C(p-1,i-1)`. -/
theorem choose_div_mul {i : ℕ} (h0 : 0 < i) (hi : i < p) :
    p.choose i / p * i = (p - 1).choose (i - 1) := by
  obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out h0.ne' hi
  have h := Nat.add_one_mul_choose_eq (p - 1) (i - 1)
  rw [Nat.sub_add_cancel hp.out.one_lt.le, Nat.sub_add_cancel h0, hc, mul_assoc] at h
  rw [hc, Nat.mul_div_cancel_left c hp.out.pos]
  exact (Nat.eq_of_mul_eq_mul_left hp.out.pos h).symm

theorem choose_div_cast {i : ℕ} (h0 : 0 < i) (hi : i < p) :
    ((p.choose i / p : ℕ) : ZMod p) ^ 2 = ((i : ZMod p)⁻¹) ^ 2 := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (choose_div_mul (p := p) h0 hi)
  simp only [Nat.cast_mul, choose_pred_cast (show i - 1 < p by omega)] at h
  have hi0 := natCast_ne_zero (p := p) h0 hi
  have h2 : ((p.choose i / p : ℕ) : ZMod p) = (-1) ^ (i - 1) * (i : ZMod p)⁻¹ := by
    rw [← h, mul_assoc, mul_inv_cancel₀ hi0, mul_one]
  rw [h2, mul_pow, ← pow_mul, mul_comm (i - 1), pow_mul, neg_one_sq, one_pow, one_mul]

end ModP

/-! ### The case `n = p` -/

/-- `E = ∑_{0<k<p} (-1)^k (C(p,k)/p)^2 x^k`, so that `Q_p(-x) = 1 - x^p + p^2 E` for odd `p`. -/
def Ez (p : ℕ) : ℤ⟦X⟧ :=
  mk fun k => if 0 < k ∧ k < p then (-1) ^ k * ((p.choose k / p : ℕ) : ℤ) ^ 2 else 0

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

theorem coeff_Vz (k : ℕ) : coeff k (C ((p : ℤ) ^ 2) * Ez p) =
    if 0 < k ∧ k < p then (-1) ^ k * (p.choose k : ℤ) ^ 2 else 0 := by
  rw [coeff_C_mul, Ez, coeff_mk]
  split_ifs with h
  · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out h.1.ne' h.2
    rw [hc, Nat.mul_div_cancel_left c hp.out.pos]
    push_cast
    ring
  · rw [mul_zero]

theorem Qz_eq (hodd : Odd p) : Qz p = 1 - X ^ p + C ((p : ℤ) ^ 2) * Ez p := by
  ext k
  rw [map_add, map_sub, coeff_Vz, Qz, coeff_mk, coeff_one, coeff_X_pow]
  rcases Nat.lt_trichotomy k p with h | rfl | h
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hp.out.ne_zero.symm]
    · simp [hk.ne', h.ne, hk, h]
  · simp [hodd.neg_one_pow, hp.out.ne_zero]
  · simp [Nat.choose_eq_zero_of_lt h, h.ne', (Nat.zero_le p).trans_lt h |>.ne', Nat.not_lt.2 h.le]

end Prime

theorem sum_eq_zero_of_antisymm (g : ℕ → ℤ) (n : ℕ)
    (h : ∀ k ∈ range (n + 1), g (n - k) = -g k) : ∑ k ∈ range (n + 1), g k = 0 := by
  have h1 := Finset.sum_range_reflect g (n + 1)
  simp only [Nat.add_sub_cancel] at h1
  rw [sum_congr rfl h, sum_neg_distrib] at h1
  linarith

theorem sym_sum {p : ℕ} (hodd : Odd p) :
    ∑ k ∈ range (p + 1), ((p.choose k : ℕ) : ℤ) *
      (if 0 < p - k ∧ p - k < p then (-1) ^ (p - k) * ((p.choose (p - k) : ℕ) : ℤ) ^ 2 else 0)
      = 0 := by
  refine sum_eq_zero_of_antisymm _ p fun k hk => ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [Nat.sub_sub_self hkp, Nat.choose_symm hkp]
  have hc : (0 < p - k ∧ p - k < p) ↔ (0 < k ∧ k < p) := by omega
  by_cases h : 0 < k ∧ k < p
  · rw [if_pos h, if_pos (hc.2 h)]
    have h1 : (-1 : ℤ) ^ (p - k) * (-1) ^ k = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hkp, hodd.neg_one_pow]
    have h2 : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((p.choose k : ℕ) : ℤ) ^ 3 * ((-1) ^ k * h1 - (-1) ^ (p - k) * h2)
  · rw [if_neg h, if_neg (fun h' => h (hc.1 h'))]
    simp

section Prime2

variable {p : ℕ} [hp : Fact p.Prime]

theorem ann1 (hodd : Odd p) : PAnn p ((1 + X : ℤ⟦X⟧) ^ p * (C ((p : ℤ) ^ 2) * Ez p)) := by
  intro t
  rcases t with _ | _ | t
  · rw [mul_zero, coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply (C _ * _), coeff_Vz]
    simp
  · rw [zero_add, mul_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_one_add_X_pow, coeff_Vz]
    exact sym_sum hodd
  · apply coeff_mul_eq_zero_of_lt (a := p) (b := p - 1)
    · intro i hi; rw [coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]
    · intro j hj; rw [coeff_Vz, if_neg (by omega)]
    · have h2 := hp.out.two_le
      have : 2 * p ≤ p * (t + 1 + 1) := by nlinarith
      omega

end Prime2

section Prime3

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(1 + X)^p = 1 + X^p` over `ZMod p`. -/
theorem one_add_X_pow_char : (1 + X : (ZMod p)⟦X⟧) ^ p = 1 + X ^ p := by
  have h : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p) = 1 + Polynomial.X ^ p := by
    rw [add_pow_char, one_pow]
  have := congrArg (fun q : Polynomial (ZMod p) => (q : (ZMod p)⟦X⟧)) h
  simpa [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] using this

theorem coeff_Ebar (k : ℕ) : coeff k (map (Int.castRingHom (ZMod p)) (Ez p)) =
    if 0 < k ∧ k < p then (-1) ^ k * ((k : ZMod p)⁻¹) ^ 2 else 0 := by
  rw [coeff_map, Ez, coeff_mk]
  split_ifs with h
  · simp only [map_mul, map_pow, map_neg, map_one, eq_intCast, Int.cast_natCast]
    rw [choose_div_cast h.1 h.2]
  · simp

theorem Ebar_sq_coeff (hodd : Odd p) :
    coeff p (map (Int.castRingHom (ZMod p)) (Ez p) ^ 2) =
      -∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 4 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_Ebar]
  have key : ∀ k ∈ range (p + 1),
      ((if 0 < k ∧ k < p then (-1) ^ k * ((k : ZMod p)⁻¹) ^ 2 else 0) *
      (if 0 < p - k ∧ p - k < p then (-1) ^ (p - k) * (((p - k : ℕ) : ZMod p)⁻¹) ^ 2 else 0)) =
      -((k : ZMod p)⁻¹) ^ 4 := by
    intro k hk
    have hkp : k ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hk)
    by_cases h : 0 < k ∧ k < p
    · rw [if_pos h, if_pos (by omega)]
      have hc : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
        rw [Nat.cast_sub hkp, ZMod.natCast_self, zero_sub]
      have h1 : (-1 : ZMod p) ^ k * (-1) ^ (p - k) = -1 := by
        rw [← pow_add, Nat.add_sub_cancel' hkp, hodd.neg_one_pow]
      rw [hc, inv_neg, neg_sq]
      linear_combination ((k : ZMod p)⁻¹) ^ 4 * h1
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · have : k = p := by omega
        subst this
        simp
  rw [sum_congr rfl key, sum_neg_distrib, sum_range_succ, ZMod.natCast_self, inv_zero,
    zero_pow (by norm_num), add_zero]

theorem Ebar_sq_p (hodd : Odd p) (h7 : 7 ≤ p) :
    coeff p (map (Int.castRingHom (ZMod p)) (Ez p) ^ 2) = 0 := by
  rw [Ebar_sq_coeff hodd, sum_inv_pow (by omega), neg_zero]

theorem ann2 (hodd : Odd p) (h7 : 7 ≤ p) (t : ℕ) :
    (p : ℤ) ∣ coeff (p * t) ((1 + X : ℤ⟦X⟧) ^ p * Ez p ^ 2) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)), ← coeff_map,
    map_mul, map_pow, map_pow, map_add, map_one, map_X, one_add_X_pow_char]
  set E := map (Int.castRingHom (ZMod p)) (Ez p)
  have hE : PAnn p (E ^ 2) := by
    intro t
    rcases t with _ | _ | t
    · rw [mul_zero, coeff_zero_eq_constantCoeff_apply, map_pow,
        ← coeff_zero_eq_constantCoeff_apply, coeff_Ebar]
      simp
    · rw [zero_add, mul_one]; exact Ebar_sq_p hodd h7
    · rw [sq]
      apply coeff_mul_eq_zero_of_lt (a := p - 1) (b := p - 1)
      · intro i hi; rw [coeff_Ebar, if_neg (by omega)]
      · intro i hi; rw [coeff_Ebar, if_neg (by omega)]
      · have h2 := hp.out.two_le
        have : 2 * p ≤ p * (t + 1 + 1) := by nlinarith
        omega
  rw [add_mul, one_mul]
  exact (hE.add hE.X_pow_mul) t

/-- For every odd prime `p`, `c_m(p) ≡ 2 + [x^{pm}] (1+x)^p V^2 S^3 (mod p^5)`. -/
theorem cz_prime_gen (hodd : Odd p) {m : ℕ} (hm : 1 ≤ m) :
    ((cz m p : ℤ) : ZMod (p ^ 5)) = 2 + coeff (p * m)
      (((1 + X) ^ p * map (Int.castRingHom (ZMod (p ^ 5))) (C ((p : ℤ) ^ 2) * Ez p) ^ 2) *
        S p ^ 3) := by
  set f := Int.castRingHom (ZMod (p ^ 5))
  set VR : (ZMod (p ^ 5))⟦X⟧ := map f (C ((p : ℤ) ^ 2) * Ez p) with hVR
  set Zi := map f (invOfUnit (Qz p) 1) with hZi
  have hS : (1 - X ^ p) * (S p : (ZMod (p ^ 5))⟦X⟧) = 1 := one_sub_X_pow_mul_S hp.out.pos
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hVR' : VR = C ((p : ZMod (p ^ 5)) ^ 2) * map f (Ez p) := by
    rw [hVR, map_mul, map_C]; simp [f]
  have hV3 : VR ^ 3 = 0 := by
    rw [hVR', mul_pow, ← map_pow, ← pow_mul,
      show (p : ZMod (p ^ 5)) ^ (2 * 3) = (p : ZMod (p ^ 5)) ^ 5 * p by ring, hp5, zero_mul,
      map_zero, zero_mul]
  have hQ : map f (Qz p) = 1 - X ^ p + VR := by
    rw [Qz_eq hodd, map_add, map_sub, map_one, map_pow, map_X]
  have h1 : map f (Qz p) * Zi = 1 := by rw [hZi, ← map_mul, Qz_mul_inv, map_one]
  rw [hQ] at h1
  set G := S p - VR * S p ^ 2 + VR ^ 2 * S p ^ 3 with hG
  have hGinv : (1 - X ^ p + VR) * G = 1 := by
    rw [hG]
    linear_combination (1 - VR * S p + VR ^ 2 * S p ^ 2) * hS + S p ^ 3 * hV3
  have hZG : Zi = G := right_inv_unique h1 hGinv
  have hcast : ((cz m p : ℤ) : ZMod (p ^ 5)) = coeff (p * m) ((1 + X) ^ p * G) := by
    rw [cz, mul_comm m p, ← eq_intCast f, ← coeff_map, map_mul, map_pow, map_add, map_one, map_X,
      ← hZi, hZG]
  have hA1 : PAnn p ((1 + X : (ZMod (p ^ 5))⟦X⟧) ^ p * VR) := by
    have := (ann1 (p := p) hodd).map f
    rwa [map_mul, map_pow, map_add, map_one, map_X] at this
  rw [hcast, show (1 + X : (ZMod (p ^ 5))⟦X⟧) ^ p * G = (1 + X) ^ p * S p -
      ((1 + X) ^ p * VR) * S p ^ 2 + ((1 + X) ^ p * VR ^ 2) * S p ^ 3 by rw [hG]; ring,
    map_add, map_sub, coeff_one_add_X_pow_mul_S hp.out.pos hm,
    coeff_mul_eq_zero hA1 ((S_supp p).pow 2)]
  ring

theorem cz_prime (hodd : Odd p) (h7 : 7 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    ((cz m p : ℤ) : ZMod (p ^ 5)) = 2 := by
  set f := Int.castRingHom (ZMod (p ^ 5))
  have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hA2 : PAnn p ((1 + X : (ZMod (p ^ 5))⟦X⟧) ^ p * map f (C ((p : ℤ) ^ 2) * Ez p) ^ 2) := by
    intro t
    have e : (1 + X : (ZMod (p ^ 5))⟦X⟧) ^ p * map f (C ((p : ℤ) ^ 2) * Ez p) ^ 2 =
        map f (C ((p : ℤ) ^ 4) * ((1 + X) ^ p * Ez p ^ 2)) := by
      simp only [map_mul, map_pow, map_add, map_one, map_X, map_C]
      ring
    rw [e, coeff_map, coeff_C_mul]
    obtain ⟨z, hz⟩ := ann2 (p := p) hodd h7 t
    rw [hz, map_mul, map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_succ, hp5, zero_mul]
  rw [cz_prime_gen hodd hm, coeff_mul_eq_zero hA2 ((S_supp p).pow 3), add_zero]

end Prime3

/-! ### Legendre bridge -/

theorem shiftedLegendre_eq (n : ℕ) :
    Polynomial.shiftedLegendre n = ∑ k ∈ range (n + 1),
      Polynomial.C ((n.choose k : ℤ) ^ 2) * (-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - k) := by
  refine nat_mul_inj' ?_ (Nat.factorial_ne_zero n)
  rw [Polynomial.factorial_mul_shiftedLegendre_eq, Polynomial.iterate_derivative_mul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have h1 : (1 - Polynomial.X : Polynomial ℤ) ^ n = (Polynomial.X ^ n).comp (1 - Polynomial.X) := by
    rw [Polynomial.X_pow_comp]
  rw [h1, Polynomial.iterate_derivative_comp_one_sub_X, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_pow_comp, Nat.sub_sub_self hkn, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hkn, nsmul_eq_mul]
  have h2 : (n.choose k : ℤ) * ((n - k).factorial * n.choose k : ℕ) * ((k.factorial * n.choose k : ℕ))
      = (n.factorial : ℤ) * (n.choose k : ℤ) ^ 2 := by
    rw [← Nat.choose_mul_factorial_mul_factorial hkn]
    push_cast
    ring
  have h3 : ((n.choose k : ℕ) : Polynomial ℤ) * (Polynomial.C (((n - k).factorial * n.choose k : ℕ) : ℤ) *
      Polynomial.X ^ k * ((-1) ^ k * (Polynomial.C ((k.factorial * n.choose k : ℕ) : ℤ) *
      (1 - Polynomial.X) ^ (n - k)))) =
      Polynomial.C ((n.choose k : ℤ) * ((n - k).factorial * n.choose k : ℕ) *
        ((k.factorial * n.choose k : ℕ))) * ((-Polynomial.X) ^ k * (1 - Polynomial.X) ^ (n - k)) := by
    rw [neg_pow, Polynomial.C_mul, Polynomial.C_mul, ← Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    simp only [map_natCast]
    ring
  rw [h3, h2, Polynomial.C_mul, Polynomial.C_eq_natCast]
  ring

theorem aeval_shiftedLegendre {A : Type*} [CommRing A] [Algebra ℤ A] (n : ℕ) (y : A) :
    Polynomial.aeval y (Polynomial.shiftedLegendre n) =
      ∑ k ∈ range (n + 1), ((n.choose k : A) ^ 2) * (-y) ^ k * (1 - y) ^ (n - k) := by
  rw [shiftedLegendre_eq, map_sum]
  refine sum_congr rfl fun k _ => ?_
  simp

theorem Qz_eq_sum (n : ℕ) : map (Int.castRingHom ℚ) (Qz n) =
    ∑ k ∈ range (n + 1), ((n.choose k : ℚ⟦X⟧) ^ 2) * (-X) ^ k := by
  ext j
  rw [coeff_map, Qz, coeff_mk, map_sum]
  have e : ∀ k ∈ range (n + 1), coeff j (((n.choose k : ℚ⟦X⟧) ^ 2) * (-X) ^ k) =
      if j = k then (-1) ^ k * ((n.choose k : ℚ)) ^ 2 else 0 := by
    intro k _
    rw [neg_pow, show ((n.choose k : ℚ⟦X⟧) ^ 2) * ((-1) ^ k * X ^ k) =
      C ((-1) ^ k * ((n.choose k : ℚ)) ^ 2) * X ^ k by simp [map_natCast]; ring, coeff_C_mul_X_pow]
  rw [sum_congr rfl e, sum_ite_eq]
  split_ifs with h
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]
    simp

theorem half_mul_eq {u : ℚ⟦X⟧} (hu : (1 + X) * u = 1) :
    C (1 / 2 : ℚ) * (1 - (1 - X) * u) = X * u := by
  have h2 : C (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  linear_combination (-C (1 / 2 : ℚ)) * hu + X * u * h2

theorem aeval_legendreP_mobius (n : ℕ) :
    Polynomial.aeval mobius (legendreP n) =
      ((1 + X : ℚ⟦X⟧)⁻¹) ^ n * map (Int.castRingHom ℚ) (Qz n) := by
  set u := (1 + X : ℚ⟦X⟧)⁻¹ with hu_def
  have hu : (1 + X) * u = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hy : Polynomial.aeval mobius (Polynomial.C (1 / 2 : ℚ) * (1 - Polynomial.X)) = X * u := by
    rw [map_mul, Polynomial.aeval_C, map_sub, map_one, Polynomial.aeval_X, mobius,
      PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← hu_def]
    exact half_mul_eq hu
  have h1y : 1 - X * u = u := by linear_combination -hu
  rw [legendreP, Polynomial.aeval_comp, hy, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap, aeval_shiftedLegendre, h1y, algebraMap_int_eq, Qz_eq_sum,
    mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have e : u ^ k * u ^ (n - k) = u ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [show -(X * u) = -X * u by ring, mul_pow]
  linear_combination ((n.choose k : ℚ⟦X⟧) ^ 2 * (-X) ^ k) * e

theorem inv_aeval_legendreP_mobius (n : ℕ) :
    (Polynomial.aeval mobius (legendreP n))⁻¹ =
      map (Int.castRingHom ℚ) ((1 + X) ^ n * invOfUnit (Qz n) 1) := by
  have hu : (1 + X : ℚ⟦X⟧) * (1 + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hQ : map (Int.castRingHom ℚ) (Qz n) * map (Int.castRingHom ℚ) (invOfUnit (Qz n) 1) = 1 := by
    rw [← map_mul, Qz_mul_inv, map_one]
  have hprod : map (Int.castRingHom ℚ) ((1 + X) ^ n * invOfUnit (Qz n) 1) *
      Polynomial.aeval mobius (legendreP n) = 1 := by
    rw [aeval_legendreP_mobius, map_mul, map_pow, map_add, map_one, map_X]
    calc (1 + X) ^ n * map (Int.castRingHom ℚ) (invOfUnit (Qz n) 1) *
          ((1 + X)⁻¹ ^ n * map (Int.castRingHom ℚ) (Qz n))
        = ((1 + X) ^ n * (1 + X)⁻¹ ^ n) *
          (map (Int.castRingHom ℚ) (Qz n) * map (Int.castRingHom ℚ) (invOfUnit (Qz n) 1)) := by
          ring
      _ = 1 := by rw [← mul_pow, hu, hQ, one_pow, one_mul]
  have hc : constantCoeff (Polynomial.aeval mobius (legendreP n)) ≠ 0 := by
    intro h
    have := congrArg constantCoeff hprod
    rw [map_mul, h, mul_zero, map_one] at this
    exact zero_ne_one this
  exact (PowerSeries.inv_eq_iff_mul_eq_one hc).2 hprod

theorem am_eq_cz (m n : ℕ) : am m n = cz m n := by
  rw [am, inv_aeval_legendreP_mobius, coeff_map, cz, eq_intCast]

/-! ### Sharpness at `p = 5` -/

section Five

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

end Five

/-! ## Part 2. Harmonic sums and A361717 -/

/-- The harmonic number `H_j = ∑_{i < j} 1/(i+1)` in a ring with `Inv`. -/
def hsum {R : Type*} [AddCommMonoid R] [NatCast R] [Inv R] (j : ℕ) : R :=
  ∑ i ∈ range j, ((i + 1 : ℕ) : R)⁻¹

/-- `H^{(2)}_j = ∑_{i < j} 1/(i+1)^2`. -/
def hsum2 {R : Type*} [CommSemiring R] [Inv R] (j : ℕ) : R :=
  ∑ i ∈ range j, ((i + 1 : ℕ) : R)⁻¹ ^ 2

section Field

variable {F : Type*} [Field F]

variable {n : ℕ} (hF : ∀ i, i < n → ((i + 1 : ℕ) : F) ≠ 0)
include hF

end Field

/-! ### Arithmetic in `ZMod (p ^ K)` (adapted from `FCPalomar/MosN8`) -/

section ZModPow

variable {p : ℕ} [hp : Fact p.Prime] {K : ℕ}

end ZModPow

/-! ### Product expansions modulo `p ^ 3` -/

section Cube

variable {p : ℕ} [hp : Fact p.Prime]

end Cube

section Cube2

variable {p : ℕ} [hp : Fact p.Prime]

end Cube2

/-! ## Part 3. A357511 modulo `p ^ 4` -/

section Quart

variable {p : ℕ} [hp : Fact p.Prime]

end Quart

/-! ## Main theorems -/

/-- Bala (A339946, Mar 2022): for every $m \ge 1$ and every prime $p \ge 7$,
$a_m(p) \equiv a_m(1) \pmod{p^5}$. -/
theorem am_congr (m : ℕ) (hm : 1 ≤ m) (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ z : ℤ, am m p - am m 1 = (p : ℚ) ^ 5 * z := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h := cz_prime hodd h7 hm
  rw [show (2 : ZMod (p ^ 5)) = ((2 : ℤ) : ZMod (p ^ 5)) by simp,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨-z, ?_⟩
  rw [am_eq_cz, am_eq_cz, cz_one m hm]
  have hz' : cz m p = 2 - (p : ℤ) ^ 5 * z := by push_cast at hz; linarith
  rw [hz']
  push_cast
  ring

end OeisA339946

theorem OMA.solution : type_of% @OMA.S_oeis_a339946.main :=
  fun m hm p hp h7 => OeisA339946.am_congr m hm p hp h7
