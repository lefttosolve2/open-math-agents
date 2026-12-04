import OMAReductions.R_oeis_a347928_R1
import Mathlib

-- Step H1 of reduction oeis-a347928.R1 (A347928, content of the scaled Mandelbrot-Larsen polynomials).
-- Credit: @MK-Henry
-- Claim: if K = v2(m) + 1 is even and not divisible by 3, then 3 does not divide the content of
-- P(2m).
-- Proof. W R n x y is the value of a two-variable refinement of P(n) (cycles of length 2^j weighted
-- by x for even j, by y for odd j); W n x x is P(n)(x), W n (-2) (-2) = 0 for n >= 2, and for a cube
-- root of unity c one has W n (x c) (y c^2) = c^n W n x y. Taking c = w in ZMod 9 [w], w^2 = -1 - w,
-- compares the Taylor coefficients c_k of P(n) at -2 with the coefficients b_k of
-- W n (-2) (-2 + eta):  sum c_k (2 - 2w)^k = w^n sum b_k (2 - 2w^2)^k.  Here (2 - 2w)^4 = 0.
-- First order: b_1 = 0 and c_1 = 4^(n-1) (2^(-K) - 1) up to sign, which is 3 times a unit mod 9
-- because 3 does not divide K. Third order: 3 divides b_3; this is the core, proved with power
-- series over ZMod 3 (functional equations of the coefficient series, substitution w -> w^2, w^4,
-- and a support argument for series vanishing at all indices of even 2-adic valuation).
-- If 3 divided the content, then c_2 and c_3 would be multiples of 3, and the comparison would
-- force c_1 = 0 mod 9, a contradiction.

namespace OMA.ZA

open OMA.S_oeis_a347928

lemma P_zero : P 0 = 0 := by rw [P.eq_1]

lemma P_one : P 1 = Polynomial.X := by rw [P.eq_2]

lemma P_rec (n : ℕ) : P (n + 2) =
    (if Even (n + 2) then (2 : Polynomial ℤ) ^ (n + 1) * P ((n + 2) / 2) else 0)
      + ∑ k ∈ Finset.range (n + 1), P (k + 1) * P (n + 1 - k) := by
  rw [P.eq_3]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => P (k + 1) * P (n + 1 - k)) (n + 1)

/-- The two-variable value sequence: `W R n x y` is the value of the two-variable refinement of
`P n` (cycles of even level weighted by `x`, of odd level by `y`). -/
def W (R : Type) [CommRing R] : ℕ → R → R → R
  | 0 => fun _ _ => 0
  | 1 => fun x _ => x
  | (n+2) => fun x y =>
      (if Even (n+2) then (2 : R) ^ (n+1) * W R ((n+2)/2) y x else 0)
        + ∑ k : Fin (n+1), W R (k.1+1) x y * W R (n+1-k.1) x y
decreasing_by
  all_goals (try have := k.2)
  all_goals omega

section basics

variable {R : Type} [CommRing R]

lemma W_zero (x y : R) : W R 0 x y = 0 := by rw [W.eq_1]

lemma W_one (x y : R) : W R 1 x y = x := by rw [W.eq_2]

lemma W_rec (n : ℕ) (x y : R) : W R (n + 2) x y =
    (if Even (n + 2) then (2 : R) ^ (n + 1) * W R ((n + 2) / 2) y x else 0)
      + ∑ k ∈ Finset.range (n + 1), W R (k + 1) x y * W R (n + 1 - k) x y := by
  rw [W.eq_3]
  beta_reduce
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => W R (k + 1) x y * W R (n + 1 - k) x y) (n + 1)

lemma W_map {S : Type} [CommRing S] (f : R →+* S) (n : ℕ) : ∀ x y : R,
    f (W R n x y) = W S n (f x) (f y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y
    match n, ih with
    | 0, _ => simp [W_zero]
    | 1, _ => simp [W_one]
    | (n+2), ih =>
      rw [W_rec, W_rec, map_add, map_sum]
      congr 1
      · split_ifs with h
        · rw [map_mul, map_pow, map_ofNat, ih ((n+2)/2) (by omega)]
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]

lemma W_diag (n : ℕ) : ∀ x : R, W R n x x = Polynomial.aeval x (P n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x
    match n, ih with
    | 0, _ => simp [W_zero, P_zero]
    | 1, _ => simp [W_one, P_one]
    | (n+2), ih =>
      rw [W_rec, P_rec, map_add, map_sum]
      congr 1
      · split_ifs with h
        · rw [map_mul, map_pow, map_ofNat, ih ((n+2)/2) (by omega)]
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]

/-- The symmetry: for a cube root of unity `c`, scaling `(x, y)` to `(x c, y c^2)` multiplies the
`n`-th value by `c^n`. -/
lemma W_sym (n : ℕ) : ∀ (c x y : R), c ^ 3 = 1 →
    W R n (x * c) (y * c ^ 2) = c ^ n * W R n x y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c x y hc
    match n, ih with
    | 0, _ => simp [W_zero]
    | 1, _ => simp [W_one, mul_comm]
    | (n+2), ih =>
      rw [W_rec, W_rec, mul_add, Finset.mul_sum]
      congr 1
      · split_ifs with h
        · obtain ⟨r, hr⟩ := h
          have hhalf : (n + 2) / 2 = r := by omega
          have hc2 : (c ^ 2) ^ 3 = 1 := by
            calc (c ^ 2) ^ 3 = (c ^ 3) ^ 2 := by ring
              _ = 1 := by rw [hc]; ring
          have hxc : x * c = x * (c ^ 2) ^ 2 := by
            calc x * c = x * c * c ^ 3 := by rw [hc]; ring
              _ = x * (c ^ 2) ^ 2 := by ring
          rw [hhalf, hxc, ih r (by omega) (c ^ 2) y x hc2]
          have hpow : c ^ (n + 2) = (c ^ 2) ^ r := by
            rw [hr, ← pow_mul]; congr 1; omega
          rw [hpow]; ring
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega) c x y hc, ih (n+1-k) (by omega) c x y hc]
        have hpow : c ^ (n + 2) = c ^ (k + 1) * c ^ (n + 1 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring

end basics

lemma W_neg_two {R : Type} [CommRing R] (n : ℕ) :
    W R n (-2) (-2) = if n = 1 then -2 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [W_zero]
    | 1, _ => simp [W_one]
    | (n+2), ih =>
      rw [W_rec]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have h22 : (0 + 2) / 2 = 1 := rfl
        have hev : Even (0 + 2) := by decide
        rw [if_pos hev, h22, Finset.sum_range_one, W_one]
        have h3 : ¬ (0 + 2 = 1) := by decide
        rw [if_neg h3]
        ring
      · have hsum : ∑ k ∈ Finset.range (n+1),
            W R (k+1) (-2) (-2) * W R (n+1-k) (-2) (-2) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
          by_cases h1 : k + 1 = 1
          · have h2 : ¬ (n + 1 - k = 1) := by omega
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        have h2 : ¬ (n + 2 = 1) := by omega
        rw [hsum, if_neg h2, add_zero]
        by_cases hev : Even (n + 2)
        · obtain ⟨r, hr⟩ := hev
          have h1 : ¬ ((n+2)/2 = 1) := by omega
          rw [ih ((n+2)/2) (by omega), if_neg h1, mul_zero, ite_self]
        · rw [if_neg hev]

lemma sum_antidiag_shift {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ)
    (h0 : ∀ b, f 0 b = 0) (h0' : ∀ a, f a 0 = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2), f p.1 p.2 = ∑ j ∈ Finset.range (n+1), f (j+1) (n+1-j) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f (n+2), Finset.sum_range_succ',
    Finset.sum_range_succ, h0, add_zero]
  have hlast : f (n + 1 + 1) (n + 2 - (n + 1 + 1)) = 0 := by
    have : n + 2 - (n + 1 + 1) = 0 := by omega
    rw [this]; exact h0' _
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have : n + 2 - (j + 1) = n + 1 - j := by omega
  rw [this]

lemma poly_coeff_mul_range {A : Type} [CommRing A] (p q : Polynomial A) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k+1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

/-- Coefficient series: the series in `w` of the `k`-th coefficients of the values at `(x, y)`. -/
noncomputable def Gs (x y : Polynomial (ZMod 3)) (k : ℕ) : PowerSeries (ZMod 3) :=
  PowerSeries.mk (fun n => (W (Polynomial (ZMod 3)) n x y).coeff k)

lemma two_pow_odd_zmod3 (m : ℕ) (hm : Odd m) : (2 : ZMod 3) ^ m = -1 := by
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, hm.neg_one_pow]

lemma Gs_eq (x y : Polynomial (ZMod 3)) (k : ℕ) :
    Gs x y k = PowerSeries.C (x.coeff k) * PowerSeries.X
      - PowerSeries.expand 2 two_ne_zero (Gs y x k)
      + ∑ i ∈ Finset.range (k+1), Gs x y i * Gs x y (k - i) := by
  ext n
  rw [map_add, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_mul, Gs, PowerSeries.coeff_mk]
  match n with
  | 0 =>
    simp [W_zero]
  | 1 =>
    have hodd : ¬ (2 ∣ 1) := by decide
    rw [if_neg hodd, sub_zero, if_pos rfl, mul_one, W_one]
    have hz : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
        (W (Polynomial (ZMod 3)) p.1 x y).coeff i
          * (W (Polynomial (ZMod 3)) p.2 x y).coeff (k - i) = 0 := by
      intro i _
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (W (Polynomial (ZMod 3)) a x y).coeff i
          * (W (Polynomial (ZMod 3)) b x y).coeff (k - i)) 1]
      simp [Finset.sum_range_succ, W_zero]
    rw [Finset.sum_eq_zero hz, add_zero]
  | (n+2) =>
    have hne : ¬ (n + 2 = 1) := by omega
    rw [if_neg hne, mul_zero, zero_sub]
    rw [W_rec, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (W (Polynomial (ZMod 3)) (j + 1) x y * W (Polynomial (ZMod 3)) (n + 1 - j) x y).coeff k
        = ∑ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (W (Polynomial (ZMod 3)) p.1 x y).coeff i
            * (W (Polynomial (ZMod 3)) p.2 x y).coeff (k - i) := by
      have h1 : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (W (Polynomial (ZMod 3)) p.1 x y).coeff i
            * (W (Polynomial (ZMod 3)) p.2 x y).coeff (k - i)
          = ∑ j ∈ Finset.range (n+1), (W (Polynomial (ZMod 3)) (j+1) x y).coeff i
            * (W (Polynomial (ZMod 3)) (n+1-j) x y).coeff (k - i) := by
        intro i _
        exact sum_antidiag_shift (fun a b => (W (Polynomial (ZMod 3)) a x y).coeff i
            * (W (Polynomial (ZMod 3)) b x y).coeff (k - i)) n
          (fun b => by simp [W_zero]) (fun a => by simp [W_zero])
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact poly_coeff_mul_range _ _ k
    rw [hsum]
    congr 1
    by_cases hev : Even (n + 2)
    · have hdvd : 2 ∣ n + 2 := even_iff_two_dvd.mp hev
      have hoddn : Odd (n + 1) := by
        obtain ⟨r, hr⟩ := hev
        exact ⟨r - 1, by omega⟩
      rw [if_pos hev, if_pos hdvd]
      have hC : (2 : Polynomial (ZMod 3)) ^ (n + 1) = Polynomial.C ((2 : ZMod 3) ^ (n + 1)) := by
        rw [map_pow, map_ofNat]
      rw [hC, Polynomial.coeff_C_mul, two_pow_odd_zmod3 _ hoddn]
      ring
    · have hdvd : ¬ (2 ∣ n + 2) := fun h => hev (even_iff_two_dvd.mpr h)
      rw [if_neg hev, if_neg hdvd]
      simp

/-- Substitution `w ↦ w^2` on power series over `ZMod 3`. -/
noncomputable def e2 : PowerSeries (ZMod 3) →ₐ[ZMod 3] PowerSeries (ZMod 3) :=
  PowerSeries.expand 2 two_ne_zero

/-- Substitution `w ↦ w^4`. -/
noncomputable def e4 : PowerSeries (ZMod 3) →ₐ[ZMod 3] PowerSeries (ZMod 3) :=
  PowerSeries.expand 4 four_ne_zero

lemma e4_eq (φ : PowerSeries (ZMod 3)) : e4 φ = e2 (e2 φ) :=
  PowerSeries.expand_mul 2 two_ne_zero 2 two_ne_zero φ

lemma e2_X : e2 (PowerSeries.X : PowerSeries (ZMod 3)) = PowerSeries.X ^ 2 :=
  PowerSeries.expand_X 2 two_ne_zero

lemma e4_X : e4 (PowerSeries.X : PowerSeries (ZMod 3)) = PowerSeries.X ^ 4 :=
  PowerSeries.expand_X 4 four_ne_zero

lemma coeff_e2 (φ : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff n (e2 φ) = if 2 ∣ n then PowerSeries.coeff (n / 2) φ else 0 :=
  PowerSeries.coeff_expand 2 two_ne_zero φ

lemma coeff_e4 (φ : PowerSeries (ZMod 3)) (n : ℕ) :
    PowerSeries.coeff n (e4 φ) = if 4 ∣ n then PowerSeries.coeff (n / 4) φ else 0 :=
  PowerSeries.coeff_expand 4 four_ne_zero φ

lemma three_eq_zero : (3 : PowerSeries (ZMod 3)) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  calc (3 : PowerSeries (ZMod 3)) = PowerSeries.C (3 : ZMod 3) := (map_ofNat _ 3).symm
    _ = 0 := by rw [h, map_zero]

/-- The geometric series `1/(1-w)`. -/
noncomputable def Geo : PowerSeries (ZMod 3) := PowerSeries.mk 1

lemma hGeo : (1 - PowerSeries.X) * Geo = 1 := by
  rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one (ZMod 3)

lemma coeff_Geo (n : ℕ) : PowerSeries.coeff n Geo = 1 := by
  unfold Geo; rw [PowerSeries.coeff_mk]; rfl

/-- Indicator series of the positive integers with odd 2-adic valuation. -/
noncomputable def Sser : PowerSeries (ZMod 3) :=
  PowerSeries.mk (fun n => if Odd (padicValNat 2 n) then 1 else 0)

/-- Indicator series of the positive integers with even 2-adic valuation. -/
noncomputable def Eser : PowerSeries (ZMod 3) :=
  PowerSeries.mk (fun n => if n ≠ 0 ∧ Even (padicValNat 2 n) then 1 else 0)

lemma v2_double (j : ℕ) (hj : j ≠ 0) : padicValNat 2 (2 * j) = padicValNat 2 j + 1 := by
  rw [padicValNat.mul (by norm_num) hj, padicValNat_self]
  omega

lemma v2_odd (n : ℕ) (hn : ¬ 2 ∣ n) : padicValNat 2 n = 0 :=
  padicValNat.eq_zero_of_not_dvd hn

lemma hSE : e2 Eser = Sser := by
  ext n
  rw [coeff_e2]
  unfold Eser Sser
  simp only [PowerSeries.coeff_mk]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [if_pos (Dvd.intro m rfl), Nat.mul_div_cancel_left m (by norm_num)]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · have hm : m ≠ 0 := by omega
      rw [v2_double m hm]
      by_cases hev : Even (padicValNat 2 m)
      · have hodd : Odd (padicValNat 2 m + 1) := hev.add_one
        rw [if_pos ⟨hm, hev⟩, if_pos hodd]
      · have hodd : ¬ Odd (padicValNat 2 m + 1) := by
          intro h
          apply hev
          rcases h with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        rw [if_neg (fun h => hev h.2), if_neg hodd]
  · rw [if_neg h2, v2_odd n h2]
    simp

lemma hES : Eser = PowerSeries.X * e2 Geo + e2 Sser := by
  ext n
  rw [map_add, coeff_e2]
  unfold Eser Sser
  simp only [PowerSeries.coeff_mk]
  match n with
  | 0 => simp
  | (m+1) =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_e2, coeff_Geo]
    by_cases h2 : 2 ∣ m
    · have h2' : ¬ 2 ∣ m + 1 := by omega
      have hv : padicValNat 2 (m + 1) = 0 := v2_odd _ h2'
      rw [if_pos h2, if_neg h2', add_zero, hv]
      simp
    · have h2' : 2 ∣ m + 1 := by omega
      obtain ⟨j, hj⟩ := h2'
      have hj0 : j ≠ 0 := by omega
      rw [if_neg h2, if_pos (Dvd.intro j hj.symm), zero_add, hj,
        Nat.mul_div_cancel_left j (by norm_num), v2_double j hj0]
      by_cases hodd : Odd (padicValNat 2 j)
      · have hev : Even (padicValNat 2 j + 1) := hodd.add_one
        rw [if_pos hodd, if_pos ⟨by omega, hev⟩]
      · have hev : ¬ Even (padicValNat 2 j + 1) := by
          intro h
          apply hodd
          rcases h with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        rw [if_neg hodd, if_neg (fun h => hev h.2)]

/-- Coefficient series on the line `x = -2`, `y = -2 + η` (cycles of odd level perturbed). -/
noncomputable def Fb (k : ℕ) : PowerSeries (ZMod 3) := Gs (-2) (Polynomial.X - 2) k

/-- Coefficient series on the line `x = -2 + η`, `y = -2`. -/
noncomputable def Fa (k : ℕ) : PowerSeries (ZMod 3) := Gs (Polynomial.X - 2) (-2) k

lemma coeff_zero_W (n : ℕ) (x y : Polynomial (ZMod 3)) :
    (W (Polynomial (ZMod 3)) n x y).coeff 0 = W (ZMod 3) n (x.coeff 0) (y.coeff 0) := by
  have h := W_map (Polynomial.constantCoeff (R := ZMod 3)) n x y
  simpa [Polynomial.constantCoeff_apply] using h

lemma cneg2 (k : ℕ) (hk : k ≠ 0) : ((-2 : Polynomial (ZMod 3))).coeff k = 0 := by
  have h : (-2 : Polynomial (ZMod 3)) = Polynomial.C (-2) := by rw [map_neg, map_ofNat]
  rw [h, Polynomial.coeff_C, if_neg hk]

lemma cneg2_zero : ((-2 : Polynomial (ZMod 3))).coeff 0 = -2 := by
  have h : (-2 : Polynomial (ZMod 3)) = Polynomial.C (-2) := by rw [map_neg, map_ofNat]
  rw [h, Polynomial.coeff_C, if_pos rfl]

lemma cXm2 (k : ℕ) : ((Polynomial.X - 2 : Polynomial (ZMod 3))).coeff k
    = if k = 1 then 1 else if k = 0 then -2 else 0 := by
  have h : (Polynomial.X - 2 : Polynomial (ZMod 3)) = Polynomial.X + Polynomial.C (-2) := by
    rw [map_neg, map_ofNat, sub_eq_add_neg]
  rw [h, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases h0 : k = 0
    · subst h0; simp
    · have h1' : ¬ (1 = k) := fun h => h1 h.symm
      simp [h1, h0, h1']

lemma cXm2_zero : ((Polynomial.X - 2 : Polynomial (ZMod 3))).coeff 0 = -2 := by
  rw [cXm2]; simp

lemma Fb_zero : Fb 0 = PowerSeries.X := by
  ext n
  unfold Fb Gs
  rw [PowerSeries.coeff_mk, coeff_zero_W, PowerSeries.coeff_X, cneg2_zero, cXm2_zero, W_neg_two]
  have h : (-2 : ZMod 3) = 1 := by decide
  simp [h]

lemma Fa_zero : Fa 0 = PowerSeries.X := by
  ext n
  unfold Fa Gs
  rw [PowerSeries.coeff_mk, coeff_zero_W, PowerSeries.coeff_X, cneg2_zero, cXm2_zero, W_neg_two]
  have h : (-2 : ZMod 3) = 1 := by decide
  simp [h]

lemma Fb_rec (k : ℕ) (hk : k ≠ 0) : Fb k = - e2 (Fa k)
    + ∑ i ∈ Finset.range (k+1), Fb i * Fb (k - i) := by
  have h := Gs_eq (-2) (Polynomial.X - 2) k
  rw [cneg2 k hk, map_zero, zero_mul, zero_sub] at h
  exact h

lemma Fa_rec (k : ℕ) : Fa k = PowerSeries.C (if k = 1 then (1 : ZMod 3) else if k = 0 then -2 else 0)
      * PowerSeries.X - e2 (Fb k)
    + ∑ i ∈ Finset.range (k+1), Fa i * Fa (k - i) := by
  have h := Gs_eq (Polynomial.X - 2) (-2) k
  rw [cXm2 k] at h
  exact h

lemma E1b : (1 + PowerSeries.X) * Fb 1 + e2 (Fa 1) = 0 := by
  have h := Fb_rec 1 one_ne_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fb_zero, Nat.reduceSub] at h
  linear_combination h + (PowerSeries.X * Fb 1) * three_eq_zero

lemma E1a : (1 + PowerSeries.X) * Fa 1 + e2 (Fb 1) = PowerSeries.X := by
  have h := Fa_rec 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fa_zero, Nat.reduceSub, if_true,
    map_one, one_mul] at h
  linear_combination h + (PowerSeries.X * Fa 1) * three_eq_zero

lemma E2b : (1 + PowerSeries.X) * Fb 2 + e2 (Fa 2) = Fb 1 ^ 2 := by
  have h := Fb_rec 2 two_ne_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fb_zero, Nat.reduceSub] at h
  linear_combination h + (PowerSeries.X * Fb 2) * three_eq_zero

lemma E2a : (1 + PowerSeries.X) * Fa 2 + e2 (Fb 2) = Fa 1 ^ 2 := by
  have h := Fa_rec 2
  have h21 : ¬ (2 = 1) := by decide
  have h20 : ¬ (2 = 0) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fa_zero, Nat.reduceSub, h21, h20, if_false,
    map_zero, zero_mul, zero_sub] at h
  linear_combination h + (PowerSeries.X * Fa 2) * three_eq_zero

lemma E3b : (1 + PowerSeries.X) * Fb 3 + e2 (Fa 3) = 2 * Fb 1 * Fb 2 := by
  have h := Fb_rec 3 three_ne_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fb_zero, Nat.reduceSub] at h
  linear_combination h + (PowerSeries.X * Fb 3) * three_eq_zero

lemma E3a : (1 + PowerSeries.X) * Fa 3 + e2 (Fb 3) = 2 * Fa 1 * Fa 2 := by
  have h := Fa_rec 3
  have h31 : ¬ (3 = 1) := by decide
  have h30 : ¬ (3 = 0) := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fa_zero, Nat.reduceSub, h31, h30, if_false,
    map_zero, zero_mul, zero_sub] at h
  linear_combination h + (PowerSeries.X * Fa 3) * three_eq_zero

-- Abstract identities (certificates found by polynomial division)

lemma alg_star2 {R : Type} [CommRing R] (x s f2 e2f2p e4f2 : R) (h3 : (3 : R) = 0)
    (hc : (1 + x) * (f2 + e2f2p) = (1 - x) * s ^ 2)
    (he2c : (1 + x ^ 2) * (e2f2p + e4f2) = (1 - x ^ 2) * s ^ 2) :
    (1 - x ^ 4) * (f2 - e4f2) = x * (1 + x + x ^ 2) * s ^ 2 := by
  linear_combination (-x^3 + x^2 - x + 1) * hc + (x^2 - 1) * he2c
    + (-s^2*x^3 + s^2*x^2 - s^2*x) * h3

lemma alg_star3 {R : Type} [CommRing R] (x s f2 f3 e2f2p e2f3p e4f3 : R) (h3 : (3 : R) = 0)
    (hc : (1 + x) * (f2 + e2f2p) = (1 - x) * s ^ 2)
    (ha : (1 + x) * (f3 + e2f3p) = -2 * (1 - x) * s * f2)
    (he2b : (1 + x ^ 2) * (e2f3p + e4f3) = 2 * (1 - x ^ 2) * s * e2f2p) :
    (1 - x ^ 4) * (f3 - e4f3) = (1 + x + x ^ 2) * (x * s * f2 + (1 - x ^ 2) * s ^ 3) := by
  linear_combination (-x^3 + x^2 - x + 1) * ha + (x^2 - 1) * he2b
    + (-2*s*x^3 + 2*s*x^2 + 2*s*x - 2*s) * hc
    + (f2*s*x^3 - 3*f2*s*x^2 + f2*s*x + s^3*x^4 - s^3*x^3 + s^3*x - s^3) * h3

lemma alg_cl0 {R : Type} [CommRing R] (x g4 s e4s : R) (h3 : (3 : R) = 0)
    (hs4 : e4s = s - x ^ 2 * g4) :
    s ^ 3 - e4s ^ 3 = x ^ 2 * (x ^ 4 * g4 ^ 3) := by
  subst hs4
  linear_combination (-g4^2*s*x^4 + g4*s^2*x^2) * h3

lemma alg_cl1 {R : Type} [CommRing R] (x g4 geo s f2 e4s e4f2 : R) (h3 : (3 : R) = 0)
    (hgeo : geo = (1 + x) * (1 + x ^ 2) * g4) (hs4 : e4s = s - x ^ 2 * g4)
    (h2 : e4f2 = f2 - x * (1 + x + x ^ 2) * g4 * s ^ 2) :
    (s * f2 + (1 + x) * (geo * s ^ 3)) - (e4s * e4f2 + (1 + x ^ 4) * (g4 * e4s ^ 3))
      = x ^ 2 * (g4 * e4f2 + (1 + x ^ 4) * g4 * (x ^ 4 * g4 ^ 3)) := by
  subst hgeo hs4 h2
  linear_combination (-g4^3*s*x^8 - g4^3*s*x^4 + g4^2*s^2*x^6 + g4^2*s^2*x^2 + g4*s^3*x^3
    + g4*s^3*x^2 + g4*s^3*x) * h3

lemma alg_cl2 {R : Type} [CommRing R] (x g4 geo s f2 f3 e4s e4f2 e4f3 : R) (h3 : (3 : R) = 0)
    (hg4 : (1 - x ^ 4) * g4 = 1)
    (hgeo : geo = (1 + x) * (1 + x ^ 2) * g4) (hs4 : e4s = s - x ^ 2 * g4)
    (h2 : e4f2 = f2 - x * (1 + x + x ^ 2) * g4 * s ^ 2)
    (h3' : e4f3 = f3 - (1 + x + x ^ 2) * g4 * (x * s * f2 + (1 - x ^ 2) * s ^ 3)) :
    (f3 - x * (geo * (s * f2 + (1 + x) * (geo * s ^ 3))))
      - (e4f3 - x ^ 4 * (g4 * (e4s * e4f2 + (1 + x ^ 4) * (g4 * e4s ^ 3))))
      = s ^ 3 - x ^ 2 * (x ^ 4 * g4 * (g4 * e4f2 + (1 + x ^ 4) * g4 * (x ^ 4 * g4 ^ 3))) := by
  subst hgeo hs4 h2 h3'
  linear_combination (g4*s^3*x^3 - g4*s^3*x + s^3) * hg4
    + (g4^4*s*x^12 + g4^4*s*x^8 - g4^3*s^2*x^10 - g4^3*s^2*x^6 - g4^2*s^3*x^7 - 2*g4^2*s^3*x^6
      - 3*g4^2*s^3*x^5 - 2*g4^2*s^3*x^4 - 2*g4^2*s^3*x^3 - g4^2*s^3*x^2) * h3

-- Uniqueness for the first-order system

lemma uniq_first (D D' : PowerSeries (ZMod 3))
    (h0 : PowerSeries.coeff 0 D = 0) (h0' : PowerSeries.coeff 0 D' = 0)
    (h1 : (1 + PowerSeries.X) * D + e2 D' = 0) (h2 : (1 + PowerSeries.X) * D' + e2 D = 0) :
    D = 0 ∧ D' = 0 := by
  have key : ∀ n, PowerSeries.coeff n D = 0 ∧ PowerSeries.coeff n D' = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => exact ⟨h0, h0'⟩
      | (m+1), ih =>
        have c1 := congrArg (PowerSeries.coeff (m+1)) h1
        have c2 := congrArg (PowerSeries.coeff (m+1)) h2
        rw [map_add, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, coeff_e2,
          map_zero] at c1 c2
        have hm := ih m (by omega)
        have hhalf := ih ((m+1)/2) (by omega)
        rw [hm.1] at c1
        rw [hm.2] at c2
        constructor
        · by_cases hd : 2 ∣ m + 1
          · rw [if_pos hd, hhalf.2] at c1
            simpa using c1
          · rw [if_neg hd] at c1
            simpa using c1
        · by_cases hd : 2 ∣ m + 1
          · rw [if_pos hd, hhalf.1] at c2
            simpa using c2
          · rw [if_neg hd] at c2
            simpa using c2
  exact ⟨PowerSeries.ext (fun n => by rw [(key n).1, map_zero]),
    PowerSeries.ext (fun n => by rw [(key n).2, map_zero])⟩

lemma Sser_coeff_zero : PowerSeries.coeff 0 Sser = 0 := by
  unfold Sser
  rw [PowerSeries.coeff_mk]
  simp

lemma Eser_coeff_zero : PowerSeries.coeff 0 Eser = 0 := by
  unfold Eser
  rw [PowerSeries.coeff_mk]
  simp

lemma Fb_coeff_zero (k : ℕ) : PowerSeries.coeff 0 (Fb k) = 0 := by
  unfold Fb Gs
  rw [PowerSeries.coeff_mk, W_zero, Polynomial.coeff_zero]

lemma Fa_coeff_zero (k : ℕ) : PowerSeries.coeff 0 (Fa k) = 0 := by
  unfold Fa Gs
  rw [PowerSeries.coeff_mk, W_zero, Polynomial.coeff_zero]

lemma coeff_zero_mul' (φ ψ : PowerSeries (ZMod 3)) :
    PowerSeries.coeff 0 (φ * ψ) = PowerSeries.coeff 0 φ * PowerSeries.coeff 0 ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

lemma hg2 : (1 - PowerSeries.X ^ 2) * e2 Geo = 1 := by
  have h := congrArg e2 hGeo
  rw [map_mul, map_sub, map_one, e2_X] at h
  exact h

lemma hFb1 : Fb 1 = -((1 - PowerSeries.X) * Sser) := by
  have h := uniq_first (Fb 1 + (1 - PowerSeries.X) * Sser) (Fa 1 - (1 - PowerSeries.X) * Eser)
    (by rw [map_add, Fb_coeff_zero, coeff_zero_mul', Sser_coeff_zero]; ring)
    (by rw [map_sub, Fa_coeff_zero, coeff_zero_mul', Eser_coeff_zero]; ring)
    (by
      rw [map_sub, map_mul, map_sub, map_one, e2_X, hSE]
      linear_combination E1b)
    (by
      rw [map_add, map_mul, map_sub, map_one, e2_X]
      linear_combination E1a - (1 - PowerSeries.X ^ 2) * hES - PowerSeries.X * hg2)
  linear_combination h.1

lemma hFa1 : Fa 1 = (1 - PowerSeries.X) * Eser := by
  have h := uniq_first (Fb 1 + (1 - PowerSeries.X) * Sser) (Fa 1 - (1 - PowerSeries.X) * Eser)
    (by rw [map_add, Fb_coeff_zero, coeff_zero_mul', Sser_coeff_zero]; ring)
    (by rw [map_sub, Fa_coeff_zero, coeff_zero_mul', Eser_coeff_zero]; ring)
    (by
      rw [map_sub, map_mul, map_sub, map_one, e2_X, hSE]
      linear_combination E1b)
    (by
      rw [map_add, map_mul, map_sub, map_one, e2_X]
      linear_combination E1a - (1 - PowerSeries.X ^ 2) * hES - PowerSeries.X * hg2)
  linear_combination h.2

/-- Partial sums of the coefficient series (division by `1 - w`). -/
noncomputable def fb (k : ℕ) : PowerSeries (ZMod 3) := Geo * Fb k

noncomputable def fa (k : ℕ) : PowerSeries (ZMod 3) := Geo * Fa k

lemma hfb (k : ℕ) : (1 - PowerSeries.X) * fb k = Fb k := by
  unfold fb
  linear_combination (Fb k) * hGeo

lemma hfa (k : ℕ) : (1 - PowerSeries.X) * fa k = Fa k := by
  unfold fa
  linear_combination (Fa k) * hGeo

lemma e2Fa (k : ℕ) : e2 (Fa k) = (1 - PowerSeries.X ^ 2) * e2 (fa k) := by
  rw [← hfa k, map_mul, map_sub, map_one, e2_X]

lemma e2Fb (k : ℕ) : e2 (Fb k) = (1 - PowerSeries.X ^ 2) * e2 (fb k) := by
  rw [← hfb k, map_mul, map_sub, map_one, e2_X]

lemma one_sub_X_ne : (1 - PowerSeries.X : PowerSeries (ZMod 3)) ≠ 0 := by
  intro h
  have h0 := congrArg (PowerSeries.coeff 0) h
  simp at h0

lemma hc : (1 + PowerSeries.X) * (fb 2 + e2 (fa 2)) = (1 - PowerSeries.X) * Sser ^ 2 := by
  apply mul_left_cancel₀ one_sub_X_ne
  have h := E2b
  rw [hFb1] at h
  linear_combination h + (1 + PowerSeries.X) * hfb 2 - e2Fa 2

lemma hc' : (1 + PowerSeries.X) * (fa 2 + e2 (fb 2)) = (1 - PowerSeries.X) * Eser ^ 2 := by
  apply mul_left_cancel₀ one_sub_X_ne
  have h := E2a
  rw [hFa1] at h
  linear_combination h + (1 + PowerSeries.X) * hfa 2 - e2Fb 2

lemma he2c : (1 + PowerSeries.X ^ 2) * (e2 (fa 2) + e4 (fb 2))
    = (1 - PowerSeries.X ^ 2) * Sser ^ 2 := by
  have h := congrArg e2 hc'
  simp only [map_mul, map_add, map_sub, map_one, map_pow, e2_X, hSE, ← e4_eq] at h
  exact h

lemma star2 : (1 - PowerSeries.X ^ 4) * (fb 2 - e4 (fb 2))
    = PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) * Sser ^ 2 :=
  alg_star2 _ _ _ _ _ three_eq_zero hc he2c

lemma ha : (1 + PowerSeries.X) * (fb 3 + e2 (fa 3))
    = -2 * (1 - PowerSeries.X) * Sser * fb 2 := by
  apply mul_left_cancel₀ one_sub_X_ne
  have h := E3b
  rw [hFb1] at h
  linear_combination h + (1 + PowerSeries.X) * hfb 3 - e2Fa 3
    + 2 * (1 - PowerSeries.X) * Sser * hfb 2

lemma hb : (1 + PowerSeries.X) * (fa 3 + e2 (fb 3))
    = 2 * (1 - PowerSeries.X) * Eser * fa 2 := by
  apply mul_left_cancel₀ one_sub_X_ne
  have h := E3a
  rw [hFa1] at h
  linear_combination h + (1 + PowerSeries.X) * hfa 3 - e2Fb 3
    - 2 * (1 - PowerSeries.X) * Eser * hfa 2

lemma he2b : (1 + PowerSeries.X ^ 2) * (e2 (fa 3) + e4 (fb 3))
    = 2 * (1 - PowerSeries.X ^ 2) * Sser * e2 (fa 2) := by
  have h := congrArg e2 hb
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, e2_X, hSE, ← e4_eq] at h
  exact h

lemma star3 : (1 - PowerSeries.X ^ 4) * (fb 3 - e4 (fb 3))
    = (1 + PowerSeries.X + PowerSeries.X ^ 2)
      * (PowerSeries.X * Sser * fb 2 + (1 - PowerSeries.X ^ 2) * Sser ^ 3) :=
  alg_star3 _ _ _ _ _ _ _ three_eq_zero hc ha he2b

lemma hg4 : (1 - PowerSeries.X ^ 4) * e4 Geo = 1 := by
  have h := congrArg e4 hGeo
  rw [map_mul, map_sub, map_one, e4_X] at h
  exact h

lemma hGeo4 : Geo = (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * e4 Geo := by
  linear_combination (-Geo) * hg4 + (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * e4 Geo * hGeo

lemma hS4 : e4 Sser = Sser - PowerSeries.X ^ 2 * e4 Geo := by
  have h := congrArg e2 hES
  rw [hSE, map_add, map_mul, e2_X, ← e4_eq, ← e4_eq] at h
  linear_combination -h

lemma star2g : e4 (fb 2) = fb 2
    - PowerSeries.X * (1 + PowerSeries.X + PowerSeries.X ^ 2) * e4 Geo * Sser ^ 2 := by
  linear_combination (-(e4 Geo)) * star2 + (fb 2 - e4 (fb 2)) * hg4

lemma star3g : e4 (fb 3) = fb 3 - (1 + PowerSeries.X + PowerSeries.X ^ 2) * e4 Geo
    * (PowerSeries.X * Sser * fb 2 + (1 - PowerSeries.X ^ 2) * Sser ^ 3) := by
  linear_combination (-(e4 Geo)) * star3 + (fb 3 - e4 (fb 3)) * hg4

noncomputable def Aser : PowerSeries (ZMod 3) :=
  Sser * fb 2 + (1 + PowerSeries.X) * (Geo * Sser ^ 3)

noncomputable def Atil : PowerSeries (ZMod 3) :=
  Geo * fb 2 + (1 + PowerSeries.X) * Geo * (PowerSeries.X * Geo ^ 3)

noncomputable def Ecal : PowerSeries (ZMod 3) :=
  fb 3 - PowerSeries.X * (Geo * Aser)

lemma cl0 : Sser ^ 3 - e4 (Sser ^ 3) = PowerSeries.X ^ 2 * e4 (PowerSeries.X * Geo ^ 3) := by
  have h := alg_cl0 PowerSeries.X (e4 Geo) Sser (e4 Sser) three_eq_zero hS4
  simp only [map_mul, map_pow, e4_X]
  linear_combination h

lemma cl1 : Aser - e4 Aser = PowerSeries.X ^ 2 * e4 Atil := by
  have h := alg_cl1 PowerSeries.X (e4 Geo) Geo Sser (fb 2) (e4 Sser) (e4 (fb 2)) three_eq_zero
    hGeo4 hS4 star2g
  unfold Aser Atil
  simp only [map_mul, map_add, map_one, map_pow, e4_X]
  linear_combination h

lemma cl2 : Ecal - e4 Ecal
    = Sser ^ 3 - PowerSeries.X ^ 2 * e4 (PowerSeries.X * Geo * Atil) := by
  have h := alg_cl2 PowerSeries.X (e4 Geo) Geo Sser (fb 2) (fb 3) (e4 Sser) (e4 (fb 2))
    (e4 (fb 3)) three_eq_zero hg4 hGeo4 hS4 star2g star3g
  unfold Ecal Aser Atil
  simp only [map_mul, map_add, map_sub, map_one, map_pow, e4_X]
  linear_combination h

lemma Fb3_decomp : Fb 3 = (1 - PowerSeries.X) * Ecal + PowerSeries.X * Aser := by
  unfold Ecal
  linear_combination (-1 : PowerSeries (ZMod 3)) * hfb 3 + PowerSeries.X * Aser * hGeo

/-- Series whose coefficients vanish at all indices of even 2-adic valuation. -/
def InV (U : PowerSeries (ZMod 3)) : Prop :=
  ∀ n, Even (padicValNat 2 n) → PowerSeries.coeff n U = 0

lemma InV_sub {U V : PowerSeries (ZMod 3)} (hU : InV U) (hV : InV V) : InV (U - V) := by
  intro n hn
  rw [map_sub, hU n hn, hV n hn, sub_zero]

lemma InV_X2e4 (U : PowerSeries (ZMod 3)) : InV (PowerSeries.X ^ 2 * e4 U) := by
  intro n hn
  rw [PowerSeries.coeff_X_pow_mul', coeff_e4]
  by_cases h2 : 2 ≤ n
  · rw [if_pos h2]
    by_cases h4 : 4 ∣ n - 2
    · exfalso
      obtain ⟨j, hj⟩ := h4
      have hn' : n = 2 * (2 * j + 1) := by omega
      have hv : padicValNat 2 n = 1 := by
        rw [hn', v2_double (2 * j + 1) (by omega), v2_odd (2 * j + 1) (by omega)]
      rw [hv] at hn
      exact absurd hn (by decide)
    · rw [if_neg h4]
  · rw [if_neg h2]

lemma InV_of_e4 (U V : PowerSeries (ZMod 3)) (h0 : PowerSeries.coeff 0 U = 0)
    (h : U - e4 U = V) (hV : InV V) : InV U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hUn : PowerSeries.coeff n U = PowerSeries.coeff n V + PowerSeries.coeff n (e4 U) := by
      rw [← h, map_sub]; ring
    rw [hUn, hV n hn, coeff_e4, zero_add]
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4]
      obtain ⟨j, hj⟩ := h4
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · subst hj0
        have hn0 : n = 0 := by omega
        rw [hn0]
        exact h0
      · have hdiv : n / 4 = j := by omega
        rw [hdiv]
        apply ih j (by omega)
        have hn2 : n = 2 * (2 * j) := by omega
        have hv : padicValNat 2 n = padicValNat 2 j + 1 + 1 := by
          rw [hn2, v2_double (2 * j) (by omega), v2_double j (by omega)]
        rw [hv] at hn
        rcases hn with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
    · rw [if_neg h4]

lemma Geo_coeff_zero : PowerSeries.coeff 0 Geo = 1 := coeff_Geo 0

lemma InV_S3 : InV (Sser ^ 3) := by
  apply InV_of_e4 _ _ _ cl0 (InV_X2e4 _)
  rw [pow_succ, coeff_zero_mul', Sser_coeff_zero, mul_zero]

lemma InV_A : InV Aser := by
  apply InV_of_e4 _ _ _ cl1 (InV_X2e4 _)
  unfold Aser
  rw [map_add, coeff_zero_mul', coeff_zero_mul', coeff_zero_mul', pow_succ, coeff_zero_mul',
    Sser_coeff_zero]
  ring

lemma InV_Ecal : InV Ecal := by
  apply InV_of_e4 _ _ _ cl2 (InV_sub InV_S3 (InV_X2e4 _))
  unfold Ecal fb
  rw [map_sub, coeff_zero_mul', Fb_coeff_zero, PowerSeries.coeff_zero_X_mul]
  ring

theorem Fb3_coeff_eq_zero (n : ℕ) (hn : 2 ≤ n) (hK : Odd (padicValNat 2 (n / 2))) :
    PowerSeries.coeff n (Fb 3) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : Even (padicValNat 2 (m + 1)) ∧ Even (padicValNat 2 m) := by
    rcases Nat.even_or_odd (m + 1) with he | ho
    · obtain ⟨j, hj⟩ := he
      have hj2 : m + 1 = 2 * j := by omega
      have hhalf : (m + 1) / 2 = j := by omega
      rw [hhalf] at hK
      constructor
      · rw [hj2, v2_double j (by omega)]
        exact hK.add_one
      · rw [v2_odd m (by omega)]
        exact Even.zero
    · obtain ⟨j, hj⟩ := ho
      have hhalf : (m + 1) / 2 = j := by omega
      rw [hhalf] at hK
      have hm : m = 2 * j := by omega
      constructor
      · rw [v2_odd (m + 1) (by omega)]
        exact Even.zero
      · rw [hm, v2_double j (by omega)]
        exact hK.add_one
  rw [Fb3_decomp, map_add, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, InV_Ecal _ key.1, InV_Ecal _ key.2, InV_A _ key.2]
  ring

/-- Modulo 3 the third coefficient on the line `x = -2` vanishes whenever `K(n)` is even. -/
theorem W_coeff_three_eq_zero (n : ℕ) (hn : 2 ≤ n) (hK : Odd (padicValNat 2 (n / 2))) :
    (W (Polynomial (ZMod 3)) n (-2) (Polynomial.X - 2)).coeff 3 = 0 := by
  have h := Fb3_coeff_eq_zero n hn hK
  unfold Fb Gs at h
  rw [PowerSeries.coeff_mk] at h
  exact h

lemma W_coeff_zero_gen {A : Type} [CommRing A] (n : ℕ) (x y : Polynomial A) :
    (W (Polynomial A) n x y).coeff 0 = W A n (x.coeff 0) (y.coeff 0) := by
  have h := W_map (Polynomial.constantCoeff (R := A)) n x y
  simpa [Polynomial.constantCoeff_apply] using h

lemma W_coeff_one {A : Type} [CommRing A] (x y : Polynomial A) (hx : x.coeff 0 = -2)
    (hy : y.coeff 0 = -2) (n : ℕ) :
    (W (Polynomial A) (n+2) x y).coeff 1
      = (if Even (n+2) then (2 : A) ^ (n+1) * (W (Polynomial A) ((n+2)/2) y x).coeff 1 else 0)
        - 4 * (W (Polynomial A) (n+1) x y).coeff 1 := by
  rw [W_rec, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  have h0 : ∀ j, (W (Polynomial A) j x y).coeff 0 = if j = 1 then -2 else 0 := by
    intro j
    rw [W_coeff_zero_gen, hx, hy, W_neg_two]
  have s1 : ∑ k ∈ Finset.range (n+1), (W (Polynomial A) (k+1) x y).coeff 0
      * (W (Polynomial A) (n+1-k) x y).coeff 1 = -2 * (W (Polynomial A) (n+1) x y).coeff 1 := by
    rw [Finset.sum_eq_single 0]
    · rw [h0]; simp
    · intro k _ hk
      rw [h0, if_neg (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  have s2 : ∑ k ∈ Finset.range (n+1), (W (Polynomial A) (k+1) x y).coeff 1
      * (W (Polynomial A) (n+1-k) x y).coeff 0 = (W (Polynomial A) (n+1) x y).coeff 1 * (-2) := by
    rw [Finset.sum_eq_single n]
    · have hnn : n + 1 - n = 1 := by omega
      rw [h0, hnn, if_pos rfl]
    · intro k hk hkn
      have hk' := Finset.mem_range.mp hk
      rw [h0, if_neg (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  have hsum : ∑ k ∈ Finset.range (n+1),
      (W (Polynomial A) (k+1) x y * W (Polynomial A) (n+1-k) x y).coeff 1
      = -4 * (W (Polynomial A) (n+1) x y).coeff 1 := by
    have hterm : ∀ k ∈ Finset.range (n+1),
        (W (Polynomial A) (k+1) x y * W (Polynomial A) (n+1-k) x y).coeff 1
        = (W (Polynomial A) (k+1) x y).coeff 0 * (W (Polynomial A) (n+1-k) x y).coeff 1
          + (W (Polynomial A) (k+1) x y).coeff 1 * (W (Polynomial A) (n+1-k) x y).coeff 0 := by
      intro k _
      exact Polynomial.mul_coeff_one _ _
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, s1, s2]
    ring
  rw [hsum]
  have hfirst : (if Even (n + 2) then (2 : Polynomial A) ^ (n + 1)
        * W (Polynomial A) ((n + 2) / 2) y x else 0).coeff 1
      = (if Even (n+2) then (2 : A) ^ (n+1) * (W (Polynomial A) ((n+2)/2) y x).coeff 1 else 0) := by
    split_ifs with h
    · have hC : (2 : Polynomial A) ^ (n + 1) = Polynomial.C ((2 : A) ^ (n + 1)) := by
        rw [map_pow, map_ofNat]
      rw [hC, Polynomial.coeff_C_mul]
    · rw [Polynomial.coeff_zero]
  rw [hfirst]
  ring

/-- Values on the diagonal, on the line `x = -2`, and on the line `y = -2`, modulo 9. -/
noncomputable def D9 (n : ℕ) : Polynomial (ZMod 9) :=
  W (Polynomial (ZMod 9)) n (Polynomial.X - 2) (Polynomial.X - 2)

noncomputable def B9 (n : ℕ) : Polynomial (ZMod 9) :=
  W (Polynomial (ZMod 9)) n (-2) (Polynomial.X - 2)

noncomputable def A9 (n : ℕ) : Polynomial (ZMod 9) :=
  W (Polynomial (ZMod 9)) n (Polynomial.X - 2) (-2)

lemma c9neg2 (k : ℕ) : ((-2 : Polynomial (ZMod 9))).coeff k = if k = 0 then -2 else 0 := by
  have h : (-2 : Polynomial (ZMod 9)) = Polynomial.C (-2) := by rw [map_neg, map_ofNat]
  rw [h, Polynomial.coeff_C]

lemma c9Xm2 (k : ℕ) : ((Polynomial.X - 2 : Polynomial (ZMod 9))).coeff k
    = if k = 1 then 1 else if k = 0 then -2 else 0 := by
  have h : (Polynomial.X - 2 : Polynomial (ZMod 9)) = Polynomial.X + Polynomial.C (-2) := by
    rw [map_neg, map_ofNat, sub_eq_add_neg]
  rw [h, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases h0 : k = 0
    · subst h0; simp
    · have h1' : ¬ (1 = k) := fun h => h1 h.symm
      simp [h1, h0, h1']

lemma B9_rec (n : ℕ) : (B9 (n+2)).coeff 1
    = (if Even (n+2) then (2 : ZMod 9) ^ (n+1) * (A9 ((n+2)/2)).coeff 1 else 0)
      - 4 * (B9 (n+1)).coeff 1 :=
  W_coeff_one _ _ (by rw [c9neg2]; rfl) (by rw [c9Xm2]; rfl) n

lemma A9_rec (n : ℕ) : (A9 (n+2)).coeff 1
    = (if Even (n+2) then (2 : ZMod 9) ^ (n+1) * (B9 ((n+2)/2)).coeff 1 else 0)
      - 4 * (A9 (n+1)).coeff 1 :=
  W_coeff_one _ _ (by rw [c9Xm2]; rfl) (by rw [c9neg2]; rfl) n

lemma D9_rec (n : ℕ) : (D9 (n+2)).coeff 1
    = (if Even (n+2) then (2 : ZMod 9) ^ (n+1) * (D9 ((n+2)/2)).coeff 1 else 0)
      - 4 * (D9 (n+1)).coeff 1 :=
  W_coeff_one _ _ (by rw [c9Xm2]; rfl) (by rw [c9Xm2]; rfl) n

lemma D9_eq_add (n : ℕ) : (D9 n).coeff 1 = (A9 n).coeff 1 + (B9 n).coeff 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      unfold D9 A9 B9
      simp [W_zero]
    | 1, _ =>
      unfold D9 A9 B9
      rw [W_one, W_one, W_one, c9Xm2, c9neg2]
      simp
    | (n+2), ih =>
      rw [D9_rec, A9_rec, B9_rec, ih (n+1) (by omega), ih ((n+2)/2) (by omega)]
      split_ifs <;> ring

/-- `5 = 1/2` in `ZMod 9`; `sR n = 2^(-v2 n)` if `v2 n` is odd, else `0`. -/
noncomputable def sR (n : ℕ) : ZMod 9 :=
  if Odd (padicValNat 2 n) then 5 ^ (padicValNat 2 n) else 0

noncomputable def eR (n : ℕ) : ZMod 9 :=
  if n ≠ 0 ∧ Even (padicValNat 2 n) then 5 ^ (padicValNat 2 n) else 0

lemma sR_two_mul (j : ℕ) : sR (2 * j) = 5 * eR j := by
  unfold sR eR
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp
  · have hj : j ≠ 0 := by omega
    rw [v2_double j hj]
    by_cases hev : Even (padicValNat 2 j)
    · rw [if_pos hev.add_one, if_pos ⟨hj, hev⟩, pow_succ]; ring
    · have hodd : ¬ Odd (padicValNat 2 j + 1) := by
        intro h
        apply hev
        rcases h with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      rw [if_neg hodd, if_neg (fun h => hev h.2), mul_zero]

lemma sR_odd (j : ℕ) : sR (2 * j + 1) = 0 := by
  unfold sR
  rw [v2_odd (2 * j + 1) (by omega)]
  simp

lemma eR_two_mul (j : ℕ) : eR (2 * j) = 5 * sR j := by
  unfold sR eR
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp
  · have hj : j ≠ 0 := by omega
    have hj2 : 2 * j ≠ 0 := by omega
    rw [v2_double j hj]
    by_cases hodd : Odd (padicValNat 2 j)
    · rw [if_pos ⟨hj2, hodd.add_one⟩, if_pos hodd, pow_succ]; ring
    · have hev : ¬ Even (padicValNat 2 j + 1) := by
        intro h
        apply hodd
        rcases h with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      rw [if_neg (fun h => hev h.2), if_neg hodd, mul_zero]

lemma eR_odd (j : ℕ) : eR (2 * j + 1) = 1 := by
  unfold eR
  rw [v2_odd (2 * j + 1) (by omega)]
  simp

lemma nine_eq_zero : (9 : ZMod 9) = 0 := by decide

lemma two_pow_odd9 (k : ℕ) : (2 : ZMod 9) ^ (2 * k + 1) = 2 * 4 ^ k := by
  rw [pow_succ, pow_mul]; norm_num; ring

lemma four_pow_double9 (k : ℕ) : (4 : ZMod 9) ^ (2 * k) = (4 ^ k) ^ 2 := by
  rw [← pow_mul]; congr 1; ring

lemma first_closed (n : ℕ) : (B9 (n+1)).coeff 1 = 4 ^ n * (sR (n+1) - sR n)
    ∧ (A9 (n+1)).coeff 1 = 4 ^ n * (eR (n+1) - eR n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      constructor
      · unfold B9
        rw [W_one, c9neg2]
        have h1 : sR (0 + 1) = 0 := sR_odd 0
        have h0 : sR 0 = 0 := by unfold sR; simp
        rw [h1, h0]; simp
      · unfold A9
        rw [W_one, c9Xm2]
        have h1 : eR (0 + 1) = 1 := eR_odd 0
        have h0 : eR 0 = 0 := by unfold eR; simp
        rw [h1, h0]; simp
    | (n+1), ih =>
      rcases Nat.even_or_odd n with hev | hodd
      · -- n = 2k, index n + 2 = 2 (k + 1)
        obtain ⟨k, hk⟩ := hev
        have hn : n = 2 * k := by omega
        subst hn
        have hE : Even (2 * k + 2) := ⟨k + 1, by ring⟩
        have hhalf : (2 * k + 2) / 2 = k + 1 := by omega
        have ihk := ih k (by omega)
        have ih2k := ih (2 * k) (by omega)
        have e1 : sR (2 * k + 1) = 0 := sR_odd k
        have e2' : sR (2 * k) = 5 * eR k := sR_two_mul k
        have e3 : eR (2 * k + 1) = 1 := eR_odd k
        have e4' : eR (2 * k) = 5 * sR k := eR_two_mul k
        have e5 : sR (2 * k + 1 + 1) = 5 * eR (k + 1) := by
          have h := sR_two_mul (k + 1)
          have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
          rw [hidx] at h; exact h
        have e6 : eR (2 * k + 1 + 1) = 5 * sR (k + 1) := by
          have h := eR_two_mul (k + 1)
          have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
          rw [hidx] at h; exact h
        have hp1 : (4 : ZMod 9) ^ (2 * k + 1) = 4 * (4 ^ k) ^ 2 := by
          rw [pow_succ, four_pow_double9]; ring
        rw [e1, e2'] at ih2k
        rw [e3, e4'] at ih2k
        constructor
        · rw [B9_rec (2 * k), if_pos hE, hhalf, ihk.2, ih2k.1, e5, e1, two_pow_odd9, hp1,
            four_pow_double9]
          linear_combination (2 * (4 ^ k) ^ 2 * (eR k - eR (k + 1))) * nine_eq_zero
        · rw [A9_rec (2 * k), if_pos hE, hhalf, ihk.1, ih2k.2, e6, e3, two_pow_odd9, hp1,
            four_pow_double9]
          linear_combination (2 * (4 ^ k) ^ 2 * (sR k - sR (k + 1))) * nine_eq_zero
      · -- n = 2k+1, index n + 2 = 2k + 3
        obtain ⟨k, hk⟩ := hodd
        subst hk
        have hE : ¬ Even (2 * k + 1 + 2) := by
          intro h
          rcases h with ⟨r, hr⟩
          omega
        have ihn := ih (2 * k + 1) (by omega)
        have e1 : sR (2 * k + 1 + 1 + 1) = 0 := by
          have h := sR_odd (k + 1)
          have hidx : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
          rw [hidx] at h; exact h
        have e3 : eR (2 * k + 1 + 1 + 1) = 1 := by
          have h := eR_odd (k + 1)
          have hidx : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
          rw [hidx] at h; exact h
        have e2' : sR (2 * k + 1) = 0 := sR_odd k
        have e4' : eR (2 * k + 1) = 1 := eR_odd k
        rw [e2'] at ihn
        rw [e4'] at ihn
        constructor
        · rw [B9_rec (2 * k + 1), if_neg hE, ihn.1, e1, pow_succ]; ring
        · rw [A9_rec (2 * k + 1), if_neg hE, ihn.2, e3, pow_succ]; ring

lemma K_key (m : ℕ) (hm : 1 ≤ m) :
    (padicValNat 2 (m+1) = padicValNat 2 ((m+1)/2) + 1 ∧ padicValNat 2 m = 0) ∨
    (padicValNat 2 (m+1) = 0 ∧ padicValNat 2 m = padicValNat 2 ((m+1)/2) + 1) := by
  rcases Nat.even_or_odd (m + 1) with he | ho
  · left
    obtain ⟨j, hj⟩ := he
    have hj2 : m + 1 = 2 * j := by omega
    have hhalf : (m + 1) / 2 = j := by omega
    rw [hhalf]
    constructor
    · rw [hj2, v2_double j (by omega)]
    · exact v2_odd m (by omega)
  · right
    obtain ⟨j, hj⟩ := ho
    have hhalf : (m + 1) / 2 = j := by omega
    have hm2 : m = 2 * j := by omega
    rw [hhalf]
    constructor
    · exact v2_odd (m + 1) (by omega)
    · rw [hm2, v2_double j (by omega)]

lemma first_B (n : ℕ) (hn : 2 ≤ n) (hK : Odd (padicValNat 2 (n / 2))) :
    (B9 n).coeff 1 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hKe : Even (padicValNat 2 ((m + 1) / 2) + 1) := hK.add_one
  have h1 : sR (m + 1) = 0 ∧ sR m = 0 := by
    unfold sR
    rcases K_key m (by omega) with h | h
    · rw [h.1, h.2]
      exact ⟨if_neg (Nat.not_odd_iff_even.mpr hKe), if_neg (by decide)⟩
    · rw [h.1, h.2]
      exact ⟨if_neg (by decide), if_neg (Nat.not_odd_iff_even.mpr hKe)⟩
  rw [(first_closed m).1, h1.1, h1.2]
  ring

lemma first_D (n : ℕ) (hn : 2 ≤ n) (hK : Odd (padicValNat 2 (n / 2)))
    (h0 : (D9 n).coeff 1 = 0) : (5 : ZMod 9) ^ (padicValNat 2 (n / 2) + 1) = 1 := by
  have hB := first_B n hn hK
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hKe : Even (padicValNat 2 ((m + 1) / 2) + 1) := hK.add_one
  have hm0 : m ≠ 0 := by omega
  rw [D9_eq_add, hB, add_zero, (first_closed m).2] at h0
  have h28 : (7 : ZMod 9) ^ m * 4 ^ m = 1 := by
    rw [← mul_pow]
    have : (7 : ZMod 9) * 4 = 1 := by decide
    rw [this, one_pow]
  have hdiff : eR (m + 1) - eR m = 0 := by
    calc eR (m + 1) - eR m = (7 ^ m * 4 ^ m) * (eR (m + 1) - eR m) := by rw [h28, one_mul]
      _ = 7 ^ m * (4 ^ m * (eR (m + 1) - eR m)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  unfold eR at hdiff
  rcases K_key m (by omega) with h | h
  · rw [h.1, h.2, if_pos ⟨by omega, hKe⟩, if_pos ⟨hm0, by decide⟩, pow_zero] at hdiff
    linear_combination hdiff
  · rw [h.1, h.2, if_pos ⟨by omega, by decide⟩, if_pos ⟨hm0, hKe⟩, pow_zero] at hdiff
    linear_combination -hdiff

lemma five_pow_ne (K : ℕ) (hK : Even K) (h3 : ¬ 3 ∣ K) : (5 : ZMod 9) ^ K ≠ 1 := by
  intro h
  have h6 : (5 : ZMod 9) ^ 6 = 1 := by decide
  have hdecomp : K = 6 * (K / 6) + K % 6 := (Nat.div_add_mod K 6).symm
  rw [hdecomp, pow_add, pow_mul, h6, one_pow, one_mul] at h
  obtain ⟨r, hr⟩ := hK
  have hcases : K % 6 = 2 ∨ K % 6 = 4 := by omega
  rcases hcases with h2 | h4
  · rw [h2] at h
    exact absurd h (by decide)
  · rw [h4] at h
    exact absurd h (by decide)

/-- `ZMod 9` with a primitive cube root of unity adjoined (`ω^2 = -1 - ω`). -/
abbrev A9r := QuadraticAlgebra (ZMod 9) (-1) (-1)

/-- The cube root of unity `ω`. -/
def om : A9r := ⟨0, 1⟩

/-- `2 - 2ω`. -/
def uu : A9r := ⟨2, -2⟩

/-- `2 - 2ω^2`. -/
def vv : A9r := ⟨4, 2⟩

lemma om_cube : om ^ 3 = 1 := by decide

lemma uu_pow4 : uu ^ 4 = 0 := by decide

lemma vv_pow4 : vv ^ 4 = 0 := by decide

lemma uu_sub : uu - 2 = -2 * om := by decide

lemma vv_sub : vv - 2 = -2 * om ^ 2 := by decide

lemma uu_sub' : uu - 2 = (-2 * om ^ 2) * om ^ 2 := by decide

lemma h3u2 : ∀ q : ZMod 9, (3 * q) • uu ^ 2 = 0 := by decide

lemma h3u3 : ∀ q : ZMod 9, (3 * q) • uu ^ 3 = 0 := by decide

lemma h3v3 : ∀ q : ZMod 9, (3 * q) • vv ^ 3 = 0 := by decide

lemma final_fin : ∀ (r : Fin 3) (c b : ZMod 9),
    c • uu = om ^ (r : ℕ) * (b • vv ^ 2) → c = 0 := by decide

lemma cast_zero_imp : ∀ z : ZMod 9,
    (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)) z = 0 → ∃ t : ZMod 9, z = 3 * t := by
  decide

lemma aeval_trunc (f : Polynomial (ZMod 9)) (z : A9r) (hz : z ^ 4 = 0) :
    Polynomial.aeval z f
      = f.coeff 0 • (1 : A9r) + f.coeff 1 • z + f.coeff 2 • z ^ 2 + f.coeff 3 • z ^ 3 := by
  rw [Polynomial.aeval_eq_sum_range' (n := 4 + (f.natDegree + 1)) (by omega) z,
    Finset.sum_range_add]
  have hz' : ∀ x ∈ Finset.range (f.natDegree + 1), f.coeff (4 + x) • z ^ (4 + x) = 0 := by
    intro x _
    rw [pow_add, hz, zero_mul, smul_zero]
  rw [Finset.sum_eq_zero hz', add_zero]
  simp [Finset.sum_range_succ]

lemma om_pow_mod (n : ℕ) : om ^ n = om ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, om_cube, one_pow, one_mul]

lemma aeval_D9 (n : ℕ) : Polynomial.aeval uu (D9 n) = W A9r n (-2 * om) (-2 * om) := by
  unfold D9
  have h := W_map ((Polynomial.aeval uu : Polynomial (ZMod 9) →ₐ[ZMod 9] A9r) :
    Polynomial (ZMod 9) →+* A9r) n (Polynomial.X - 2) (Polynomial.X - 2)
  simp only [RingHom.coe_coe, map_sub, Polynomial.aeval_X, map_ofNat] at h
  rw [h, uu_sub]

lemma aeval_B9 (n : ℕ) : Polynomial.aeval vv (B9 n) = W A9r n (-2) (-2 * om ^ 2) := by
  unfold B9
  have h := W_map ((Polynomial.aeval vv : Polynomial (ZMod 9) →ₐ[ZMod 9] A9r) :
    Polynomial (ZMod 9) →+* A9r) n (-2) (Polynomial.X - 2)
  simp only [RingHom.coe_coe, map_sub, map_neg, Polynomial.aeval_X, map_ofNat] at h
  rw [h, vv_sub]

lemma sym9 (n : ℕ) : Polynomial.aeval uu (D9 n) = om ^ n * Polynomial.aeval vv (B9 n) := by
  rw [aeval_D9, aeval_B9]
  have h := W_sym n om (-2 : A9r) (-2 * om ^ 2) om_cube
  have hx : (-2 * om ^ 2) * om ^ 2 = -2 * om := by rw [← uu_sub', uu_sub]
  rw [hx] at h
  exact h

/-- Theorem A: if `K = v2(n/2) + 1` is even and not divisible by 3, then 3 does not divide the
content of `P n`. -/
theorem thmA (n : ℕ) (hn : 2 ≤ n) (hK : Odd (padicValNat 2 (n / 2)))
    (h3 : ¬ 3 ∣ padicValNat 2 (n / 2) + 1) : ¬ (3 : ℤ) ∣ (P n).content := by
  intro hdiv
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_content_iff_C_dvd.1 hdiv
  have hD : D9 n = 3 * Polynomial.aeval (Polynomial.X - 2 : Polynomial (ZMod 9)) Q := by
    unfold D9
    rw [W_diag n (Polynomial.X - 2 : Polynomial (ZMod 9)), hQ, map_mul, Polynomial.aeval_C]
    congr 1
  have hc : ∀ k, (D9 n).coeff k
      = 3 * (Polynomial.aeval (Polynomial.X - 2 : Polynomial (ZMod 9)) Q).coeff k := by
    intro k
    have h3C : (3 : Polynomial (ZMod 9)) = Polynomial.C 3 := (map_ofNat _ 3).symm
    rw [hD, h3C, Polynomial.coeff_C_mul]
  have hn1 : ¬ (n = 1) := by omega
  have hX0 : ((Polynomial.X - 2 : Polynomial (ZMod 9))).coeff 0 = -2 := by rw [c9Xm2]; rfl
  have hN0 : ((-2 : Polynomial (ZMod 9))).coeff 0 = -2 := by rw [c9neg2]; rfl
  have hD0 : (D9 n).coeff 0 = 0 := by
    unfold D9
    rw [W_coeff_zero_gen, hX0, W_neg_two, if_neg hn1]
  have hB0 : (B9 n).coeff 0 = 0 := by
    unfold B9
    rw [W_coeff_zero_gen, hX0, hN0, W_neg_two, if_neg hn1]
  have hB1 : (B9 n).coeff 1 = 0 := first_B n hn hK
  have hB3 : ∃ t : ZMod 9, (B9 n).coeff 3 = 3 * t := by
    have hmap := W_map (Polynomial.mapRingHom (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)))
      n (-2 : Polynomial (ZMod 9)) (Polynomial.X - 2)
    simp only [map_sub, map_neg, map_ofNat, Polynomial.coe_mapRingHom, Polynomial.map_X] at hmap
    have h3z := W_coeff_three_eq_zero n hn hK
    rw [← hmap, Polynomial.coeff_map] at h3z
    exact cast_zero_imp _ h3z
  obtain ⟨t, ht⟩ := hB3
  have hid := sym9 n
  rw [aeval_trunc _ _ uu_pow4, aeval_trunc _ _ vv_pow4, hD0, hB0, hB1, hc 2, hc 3, ht,
    om_pow_mod] at hid
  simp only [zero_smul, zero_add, add_zero, h3u2, h3u3, h3v3] at hid
  have hc1 := final_fin ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩ _ _ hid
  exact five_pow_ne _ hK.add_one h3 (first_D n hn hK hc1)

end OMA.ZA

theorem OMA.solution : OMA.R_oeis_a347928_R1.H1 := by
  intro m hm hK h3
  have hodd : Odd (padicValNat 2 m) := by
    rcases hK with ⟨r, hr⟩
    exact ⟨r - 1, by omega⟩
  have hhalf : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
  exact OMA.ZA.thmA (2 * m) (by omega) (by rw [hhalf]; exact hodd) (by rw [hhalf]; exact h3)
