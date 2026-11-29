import OMAStatements.S_oeis_a395836
import Mathlib

/-!
# OEIS A395836: first negative coefficient of F(n,x) = 1 + x*F^2 - x^n*F^(2n)

Source: https://oeis.org/A395836
Credit: @max-otc

We prove that for every n ≥ 2, the formal power series F over ℤ with constant coefficient 1
satisfying F = 1 + X*F^2 - X^n*F^(2n) must have a negative coefficient.

Proof overview (Pringsheim / Cauchy majorant contradiction):
1. Assuming all coefficients of F are nonnegative, they are bounded above by Catalan numbers,
   so the radius of convergence R of f(x) = ∑ c_k x^k satisfies R ≥ 1/4.
2. Evaluating the functional equation at any x in the convergence set S gives
   f(x) = 1 + y - y^n with y = x f(x)^2, forcing y ≤ 1, f(x) ≤ 2, and x ≤ 1, so R ≤ 1.
3. For any r ∈ (0, R), the shifted Taylor series G_r(t) = f(r + t) satisfies
   G_r + (r + t)^n G_r^(2n) = 1 + (r + t) G_r^2, with linear coefficient
   A_r = 1 - 2 r f(r) + 2 n r^n f(r)^(2n-1) uniformly bounded below by c₀ = (1/2)^(n+1).
4. Dropping nonnegative higher-order terms on the left gives a uniform Catalan majorant
   a_m(r) ≤ B * (4 L)^m for all m ≥ 1, independent of r ∈ (0, R).
5. Picking r close enough to R and h = 1 / (8 L) yields convergence at r + h > R, contradiction.
-/

namespace OMA.A395836Proof

open PowerSeries Finset Finset.HasAntidiagonal

private noncomputable abbrev rcoeff (k : ℕ) (A : PowerSeries ℤ) : ℝ := ((coeff k A : ℤ) : ℝ)

private lemma rcoeff_nonneg {k : ℕ} {A : PowerSeries ℤ} (h : 0 ≤ coeff k A) : 0 ≤ rcoeff k A := by
  unfold rcoeff
  exact_mod_cast h

private lemma coeff_nonneg_mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A B : PowerSeries R} (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) :
    ∀ k, 0 ≤ coeff k (A * B) := by
  intro k
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)

private lemma coeff_nonneg_pow {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A : PowerSeries R} (hA : ∀ k, 0 ≤ coeff k A) :
    ∀ d k, 0 ≤ coeff k (A ^ d)
  | 0, k => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | d + 1, k => by
    rw [pow_succ]
    exact coeff_nonneg_mul (coeff_nonneg_pow hA d) hA k

private lemma coeff_nonneg_X {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] :
    ∀ k, 0 ≤ coeff k (X : PowerSeries R) := by
  intro k
  rw [PowerSeries.coeff_X]
  split_ifs <;> norm_num

private lemma coeff_nonneg_C {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {a : R} (ha : 0 ≤ a) : ∀ k, 0 ≤ coeff k (C a : PowerSeries R) := by
  intro k
  rw [PowerSeries.coeff_C]
  split_ifs <;> [exact ha; exact le_refl 0]

private lemma coeff_nonneg_add {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {A B : PowerSeries R} (hA : ∀ k, 0 ≤ coeff k A) (hB : ∀ k, 0 ≤ coeff k B) :
    ∀ k, 0 ≤ coeff k (A + B) := by
  intro k
  rw [map_add]
  exact add_nonneg (hA k) (hB k)

private lemma catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h1 : catalan k ≤ Nat.centralBinom k := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_le_self _ _
  have h2 : Nat.centralBinom k ≤ 4 ^ k := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    calc (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
      _ = (2 ^ 2) ^ k := by rw [pow_mul]
      _ = 4 ^ k := by norm_num
  exact_mod_cast le_trans h1 h2

private lemma catalan_le_succ (k : ℕ) : catalan k ≤ catalan (k + 1) := by
  rw [catalan_succ']
  have hle : catalan 0 * catalan k ≤ ∑ p ∈ antidiagonal k, catalan p.1 * catalan p.2 :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => catalan p.1 * catalan p.2)
      (fun _ _ => Nat.zero_le _) (show (0, k) ∈ antidiagonal k by simp)
  simpa using hle

private lemma cauchy_prod_nonneg {a b : ℕ → ℝ} (_ha0 : ∀ k, 0 ≤ a k) (_hb0 : ∀ k, 0 ≤ b k)
    (ha : Summable a) (hb : Summable b) :
    Summable (fun k => ∑ p ∈ antidiagonal k, a p.1 * b p.2) ∧
      (∑' k, ∑ p ∈ antidiagonal k, a p.1 * b p.2) = (∑' k, a k) * (∑' k, b k) := by
  have han : Summable (fun k => ‖a k‖) := ha.norm
  have hbn : Summable (fun k => ‖b k‖) := hb.norm
  refine ⟨?_, ?_⟩
  · exact summable_sum_mul_antidiagonal_of_summable_norm' han ha hbn hb
  · exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm han hbn).symm

private lemma eval_mul {A B : PowerSeries ℤ} {x : ℝ} (hx : 0 ≤ x)
    (hA0 : ∀ k, 0 ≤ coeff k A) (hB0 : ∀ k, 0 ≤ coeff k B)
    (hA : Summable (fun k => rcoeff k A * x ^ k))
    (hB : Summable (fun k => rcoeff k B * x ^ k)) :
    Summable (fun k => rcoeff k (A * B) * x ^ k) ∧
      (∑' k, rcoeff k (A * B) * x ^ k) =
        (∑' k, rcoeff k A * x ^ k) * (∑' k, rcoeff k B * x ^ k) := by
  have hcp := cauchy_prod_nonneg
    (fun k => mul_nonneg (rcoeff_nonneg (hA0 k)) (pow_nonneg hx k))
    (fun k => mul_nonneg (rcoeff_nonneg (hB0 k)) (pow_nonneg hx k))
    hA hB
  have hfun : (fun k => rcoeff k (A * B) * x ^ k) =
      (fun k => ∑ p ∈ antidiagonal k,
        (rcoeff p.1 A * x ^ p.1) * (rcoeff p.2 B * x ^ p.2)) := by
    ext k
    simp only [rcoeff]
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    push_cast
    rw [← hp, pow_add]
    ring
  rw [hfun]
  exact hcp

private lemma eval_pow {A : PowerSeries ℤ} {x : ℝ} (hx : 0 ≤ x)
    (hA0 : ∀ k, 0 ≤ coeff k A)
    (hA : Summable (fun k => rcoeff k A * x ^ k)) :
    ∀ d : ℕ, Summable (fun k => rcoeff k (A ^ d) * x ^ k) ∧
      (∑' k, rcoeff k (A ^ d) * x ^ k) = (∑' k, rcoeff k A * x ^ k) ^ d
  | 0 => by
    have hfun : (fun k => rcoeff k (A ^ 0) * x ^ k) = fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      simp only [rcoeff]
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with hk <;> simp [hk]
    rw [hfun, pow_zero]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (by simp), by simp⟩
  | d + 1 => by
    obtain ⟨hs, ht⟩ := eval_pow hx hA0 hA d
    have hm := eval_mul hx (coeff_nonneg_pow hA0 d) hA0 hs hA
    rw [pow_succ, pow_succ, ← ht]
    exact hm

private lemma eval_X_pow_mul {A : PowerSeries ℤ} {x : ℝ} (_hx : 0 ≤ x)
    (hA : Summable (fun k => rcoeff k A * x ^ k)) (m : ℕ) :
    Summable (fun k => rcoeff k (X ^ m * A) * x ^ k) ∧
      (∑' k, rcoeff k (X ^ m * A) * x ^ k) = x ^ m * (∑' k, rcoeff k A * x ^ k) := by
  have hfun : ∀ k, rcoeff k (X ^ m * A) * x ^ k =
      if m ≤ k then x ^ m * (rcoeff (k - m) A * x ^ (k - m)) else 0 := by
    intro k
    simp only [rcoeff]
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · have : m + (k - m) = k := Nat.add_sub_of_le hk
      rw [← mul_assoc, mul_comm (x ^ m), mul_assoc, ← pow_add, this]
    · simp
  have hs : Summable (fun k => rcoeff k (X ^ m * A) * x ^ k) := by
    rw [← summable_nat_add_iff m]
    have hshift : (fun k => rcoeff (k + m) (X ^ m * A) * x ^ (k + m)) =
        fun k => x ^ m * (rcoeff k A * x ^ k) := by
      ext k
      rw [hfun (k + m), if_pos (Nat.le_add_left m k), Nat.add_sub_cancel]
    rw [hshift]
    exact hA.mul_left (x ^ m)
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add m]
  have hzero : ∑ k ∈ Finset.range m, rcoeff k (X ^ m * A) * x ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hfun k, if_neg (not_le.mpr hk)]
  rw [hzero, zero_add]
  have hshift : (fun k => rcoeff (k + m) (X ^ m * A) * x ^ (k + m)) =
      fun k => x ^ m * (rcoeff k A * x ^ k) := by
    ext k
    rw [hfun (k + m), if_pos (Nat.le_add_left m k), Nat.add_sub_cancel]
  rw [hshift, tsum_mul_left]

private lemma choose_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m k : ℕ) :
    ((k + m).choose m : ℝ) * q ^ k ≤ (1 / (1 - q)) ^ m := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hbinom : ((k + m).choose m : ℝ) * (1 - q) ^ m * q ^ k ≤ ((1 - q) + q) ^ (k + m) := by
    rw [add_pow]
    have hm : m ∈ Finset.range (k + m + 1) := by
      rw [Finset.mem_range]; omega
    have hle := Finset.single_le_sum
      (f := fun j => (1 - q) ^ j * q ^ (k + m - j) * ((k + m).choose j : ℝ))
      (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg h1q.le j) (pow_nonneg hq0 _)) (Nat.cast_nonneg _))
      hm
    have hsub : k + m - m = k := Nat.add_sub_cancel k m
    rw [hsub] at hle
    linarith
  have hone : ((1 - q) + q) ^ (k + m) = 1 := by ring_nf
  rw [hone] at hbinom
  have hpos : 0 < (1 - q) ^ m := pow_pos h1q m
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ hpos]
  linarith

private def Good (r : ℝ) (A : PowerSeries ℤ) : Prop :=
  (∀ k, 0 ≤ coeff k A) ∧ ∃ r' > r, Summable (fun k => rcoeff k A * r' ^ k)

private lemma Good.summable_shift {r : ℝ} (hr : 0 ≤ r) {A : PowerSeries ℤ} (hA : Good r A)
    (m : ℕ) :
    Summable (fun k => ((k + m).choose m : ℝ) * rcoeff (k + m) A * r ^ k) := by
  obtain ⟨hA0, r', hr', hs⟩ := hA
  have hr'pos : 0 < r' := lt_of_le_of_lt hr hr'
  have hq0 : 0 ≤ r / r' := div_nonneg hr hr'pos.le
  have hq1 : r / r' < 1 := (div_lt_one hr'pos).mpr hr'
  have hs_shift : Summable (fun k => rcoeff (k + m) A * r' ^ (k + m)) :=
    (summable_nat_add_iff m).mpr hs
  have hdom : Summable (fun k => ((1 / (1 - r / r')) ^ m / r' ^ m) *
      (rcoeff (k + m) A * r' ^ (k + m))) :=
    hs_shift.mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hdom
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rcoeff_nonneg (hA0 _))) (pow_nonneg hr k)
  · have hbound := choose_mul_pow_le hq0 hq1 m k
    have hc : 0 ≤ rcoeff (k + m) A := rcoeff_nonneg (hA0 _)
    have hr'm : 0 < r' ^ m := pow_pos hr'pos m
    have hr'k : 0 < r' ^ k := pow_pos hr'pos k
    have h1 : ((k + m).choose m : ℝ) * r ^ k =
        (((k + m).choose m : ℝ) * (r / r') ^ k) * r' ^ k := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hr'k)]
    have h2 : ((k + m).choose m : ℝ) * rcoeff (k + m) A * r ^ k =
        rcoeff (k + m) A * ((((k + m).choose m : ℝ) * (r / r') ^ k) * r' ^ k) := by
      rw [← h1]; ring
    have h3 : ((1 / (1 - r / r')) ^ m / r' ^ m) * (rcoeff (k + m) A * r' ^ (k + m)) =
        rcoeff (k + m) A * ((1 / (1 - r / r')) ^ m * r' ^ k) := by
      rw [pow_add]
      field_simp [ne_of_gt hr'm]
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hr'k.le) hc

private noncomputable def shiftCoeff (r : ℝ) (A : PowerSeries ℤ) (m : ℕ) : ℝ :=
  ∑' k, ((k + m).choose m : ℝ) * rcoeff (k + m) A * r ^ k

private noncomputable def shift (r : ℝ) (A : PowerSeries ℤ) : PowerSeries ℝ :=
  PowerSeries.mk (shiftCoeff r A)

private lemma coeff_shift (r : ℝ) (A : PowerSeries ℤ) (m : ℕ) :
    coeff m (shift r A) = shiftCoeff r A m :=
  PowerSeries.coeff_mk m _

private lemma Good.one (r : ℝ) : Good r 1 := by
  refine ⟨fun k => by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num, r + 1, by linarith, ?_⟩
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp only [rcoeff, PowerSeries.coeff_one, if_neg hk, Int.cast_zero, zero_mul]

private lemma Good.X (r : ℝ) : Good r X := by
  refine ⟨coeff_nonneg_X, r + 1, by linarith, ?_⟩
  refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp only [rcoeff, PowerSeries.coeff_X, if_neg hk, Int.cast_zero, zero_mul]

private lemma Good.add {r : ℝ} (hr : 0 ≤ r) {A B : PowerSeries ℤ}
    (hA : Good r A) (hB : Good r B) : Good r (A + B) := by
  obtain ⟨hA0, r1, hr1, hs1⟩ := hA
  obtain ⟨hB0, r2, hr2, hs2⟩ := hB
  refine ⟨coeff_nonneg_add hA0 hB0, min r1 r2, lt_min hr1 hr2, ?_⟩
  have hmin_nonneg : 0 ≤ min r1 r2 := le_trans hr (le_of_lt (lt_min hr1 hr2))
  have hs1' : Summable (fun k => rcoeff k A * (min r1 r2) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (rcoeff_nonneg (hA0 k)) (pow_nonneg hmin_nonneg k))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hmin_nonneg (min_le_left _ _) k) (rcoeff_nonneg (hA0 k)))
      hs1
  have hs2' : Summable (fun k => rcoeff k B * (min r1 r2) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (rcoeff_nonneg (hB0 k)) (pow_nonneg hmin_nonneg k))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hmin_nonneg (min_le_right _ _) k) (rcoeff_nonneg (hB0 k)))
      hs2
  have hfun : (fun k => rcoeff k (A + B) * (min r1 r2) ^ k) =
      fun k => rcoeff k A * (min r1 r2) ^ k + rcoeff k B * (min r1 r2) ^ k := by
    ext k; simp only [rcoeff, map_add, Int.cast_add, add_mul]
  rw [hfun]
  exact hs1'.add hs2'

private lemma Good.mul {r : ℝ} (hr : 0 ≤ r) {A B : PowerSeries ℤ}
    (hA : Good r A) (hB : Good r B) : Good r (A * B) := by
  obtain ⟨hA0, r1, hr1, hs1⟩ := hA
  obtain ⟨hB0, r2, hr2, hs2⟩ := hB
  refine ⟨coeff_nonneg_mul hA0 hB0, min r1 r2, lt_min hr1 hr2, ?_⟩
  have hmin_nonneg : 0 ≤ min r1 r2 := le_trans hr (le_of_lt (lt_min hr1 hr2))
  have hs1' : Summable (fun k => rcoeff k A * (min r1 r2) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (rcoeff_nonneg (hA0 k)) (pow_nonneg hmin_nonneg k))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hmin_nonneg (min_le_left _ _) k) (rcoeff_nonneg (hA0 k)))
      hs1
  have hs2' : Summable (fun k => rcoeff k B * (min r1 r2) ^ k) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (rcoeff_nonneg (hB0 k)) (pow_nonneg hmin_nonneg k))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hmin_nonneg (min_le_right _ _) k) (rcoeff_nonneg (hB0 k)))
      hs2
  exact (eval_mul hmin_nonneg hA0 hB0 hs1' hs2').1

private lemma Good.pow {r : ℝ} (hr : 0 ≤ r) {A : PowerSeries ℤ} (hA : Good r A) :
    ∀ d : ℕ, Good r (A ^ d)
  | 0 => by rw [pow_zero]; exact Good.one r
  | d + 1 => by rw [pow_succ]; exact (Good.pow hr hA d).mul hr hA

private lemma shift_one (r : ℝ) : shift r 1 = 1 := by
  ext m
  rw [coeff_shift, PowerSeries.coeff_one, shiftCoeff]
  by_cases hm : m = 0
  · subst hm
    have hfun : (fun k : ℕ => ((k + 0).choose 0 : ℝ) * rcoeff (k + 0) 1 * r ^ k) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      simp only [rcoeff, Nat.add_zero, PowerSeries.coeff_one]
      split_ifs with hk <;> simp [hk]
    rw [hfun, if_pos rfl]
    simp
  · rw [if_neg hm]
    have hzero : (fun k : ℕ => ((k + m).choose m : ℝ) * rcoeff (k + m) 1 * r ^ k) = fun _ => 0 := by
      ext k
      have hkm : k + m ≠ 0 := by omega
      simp only [rcoeff, PowerSeries.coeff_one, if_neg hkm, Int.cast_zero, mul_zero, zero_mul]
    rw [hzero, tsum_zero]

private lemma shift_X (r : ℝ) : shift r X = C r + X := by
  ext m
  rw [coeff_shift, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, shiftCoeff]
  rcases m with _ | _ | m
  · simp only [↓reduceIte, zero_ne_one, add_zero]
    have hfun : (fun k : ℕ => ((k + 0).choose 0 : ℝ) * rcoeff (k + 0) X * r ^ k) =
        fun k => if k = 1 then r else 0 := by
      ext k
      simp only [rcoeff, Nat.add_zero, PowerSeries.coeff_X]
      split_ifs with hk <;> simp [hk]
    simp only [Nat.add_zero] at hfun ⊢
    rw [hfun]
    simp
  · simp only [one_ne_zero, ↓reduceIte, zero_add]
    have hfun : (fun k : ℕ => ((k + 1).choose 1 : ℝ) * rcoeff (k + 1) X * r ^ k) =
        fun k => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rcases k with _ | k <;> simp [rcoeff, PowerSeries.coeff_X]
    rw [hfun]
    simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have hne_m : m + 1 + 1 ≠ 1 := by omega
    rw [if_neg hne_m]
    have hzero : (fun k : ℕ => ((k + (m + 1 + 1)).choose (m + 1 + 1) : ℝ) *
        rcoeff (k + (m + 1 + 1)) X * r ^ k) = fun _ => 0 := by
      ext k
      have hne : k + (m + 1 + 1) ≠ 1 := by omega
      simp only [rcoeff, PowerSeries.coeff_X, if_neg hne, Int.cast_zero, mul_zero, zero_mul]
    rw [hzero, tsum_zero]

private lemma shift_add {r : ℝ} (hr : 0 ≤ r) {A B : PowerSeries ℤ}
    (hA : Good r A) (hB : Good r B) : shift r (A + B) = shift r A + shift r B := by
  ext m
  rw [coeff_shift, map_add, coeff_shift, coeff_shift, shiftCoeff, shiftCoeff, shiftCoeff]
  have hfun : (fun k => ((k + m).choose m : ℝ) * rcoeff (k + m) (A + B) * r ^ k) =
      fun k => ((k + m).choose m : ℝ) * rcoeff (k + m) A * r ^ k +
        ((k + m).choose m : ℝ) * rcoeff (k + m) B * r ^ k := by
    ext k; simp only [rcoeff, map_add, Int.cast_add]; ring
  rw [hfun, (hA.summable_shift hr m).tsum_add (hB.summable_shift hr m)]

private lemma vandermonde_antidiagonal (a b : ℕ → ℝ) (k m : ℕ) :
    ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal k,
        ((q.1 + p.1).choose p.1 : ℝ) * ((q.2 + p.2).choose p.2 : ℝ) *
          a (q.1 + p.1) * b (q.2 + p.2) =
      ((k + m).choose m : ℝ) * ∑ u ∈ antidiagonal (k + m), a u.1 * b u.2 := by
  rw [Finset.mul_sum]
  have h_inner : ∀ u ∈ antidiagonal (k + m),
      ((k + m).choose m : ℝ) * (a u.1 * b u.2) =
        ∑ p ∈ antidiagonal m,
          ((u.1.choose p.1 : ℝ) * (u.2.choose p.2 : ℝ)) * (a u.1 * b u.2) := by
    intro u hu
    rw [HasAntidiagonal.mem_antidiagonal] at hu
    rw [← Finset.sum_mul]
    congr 1
    rw [← hu]
    exact_mod_cast Nat.add_choose_eq u.1 u.2 m
  conv_rhs => rw [Finset.sum_congr rfl h_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have hfilter : ∑ u ∈ antidiagonal (k + m),
        ((u.1.choose p.1 : ℝ) * (u.2.choose p.2 : ℝ)) * (a u.1 * b u.2) =
      ∑ u ∈ (antidiagonal (k + m)).filter (fun u => p.1 ≤ u.1 ∧ p.2 ≤ u.2),
        ((u.1.choose p.1 : ℝ) * (u.2.choose p.2 : ℝ)) * (a u.1 * b u.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      by_cases h1 : p.1 ≤ u.1
      · have h2 : u.2 < p.2 := h h1
        rw [Nat.choose_eq_zero_of_lt h2]; simp
      · have h1' : u.1 < p.1 := not_le.mp h1
        rw [Nat.choose_eq_zero_of_lt h1']; simp
  rw [hfilter]
  refine Finset.sum_nbij (fun q => (q.1 + p.1, q.2 + p.2)) ?_ ?_ ?_ ?_
  · intro q hq
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
    refine ⟨by omega, Nat.le_add_left _ _, Nat.le_add_left _ _⟩
  · intro q1 _ q2 _ heq
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hu
    refine ⟨(u.1 - p.1, u.2 - p.2), ?_, ?_⟩
    · simp only [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal]; omega
    · ext <;> simp [Nat.sub_add_cancel hu.2.1, Nat.sub_add_cancel hu.2.2]
  · intro q _
    ring

private lemma shift_mul {r : ℝ} (hr : 0 ≤ r) {A B : PowerSeries ℤ}
    (hA : Good r A) (hB : Good r B) : shift r (A * B) = shift r A * shift r B := by
  ext m
  rw [coeff_shift, PowerSeries.coeff_mul, shiftCoeff]
  have hterm : ∀ p ∈ antidiagonal m,
      coeff p.1 (shift r A) * coeff p.2 (shift r B) =
        ∑' k, (∑ q ∈ antidiagonal k,
          ((q.1 + p.1).choose p.1 : ℝ) * ((q.2 + p.2).choose p.2 : ℝ) *
            rcoeff (q.1 + p.1) A * rcoeff (q.2 + p.2) B) * r ^ k := by
    intro p _
    rw [coeff_shift, coeff_shift, shiftCoeff, shiftCoeff]
    have hcp := cauchy_prod_nonneg
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rcoeff_nonneg (hA.1 _)))
        (pow_nonneg hr k))
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rcoeff_nonneg (hB.1 _)))
        (pow_nonneg hr k))
      (hA.summable_shift hr p.1) (hB.summable_shift hr p.2)
    rw [← hcp.2]
    refine tsum_congr fun k => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [← hq, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hs_p : ∀ p ∈ antidiagonal m,
      Summable (fun k => (∑ q ∈ antidiagonal k,
          ((q.1 + p.1).choose p.1 : ℝ) * ((q.2 + p.2).choose p.2 : ℝ) *
            rcoeff (q.1 + p.1) A * rcoeff (q.2 + p.2) B) * r ^ k) := by
    intro p _
    have hcp := cauchy_prod_nonneg
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rcoeff_nonneg (hA.1 _)))
        (pow_nonneg hr k))
      (fun k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rcoeff_nonneg (hB.1 _)))
        (pow_nonneg hr k))
      (hA.summable_shift hr p.1) (hB.summable_shift hr p.2)
    convert hcp.1 using 1
    ext k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [← hq, pow_add]
    ring
  rw [← Summable.tsum_finsetSum hs_p]
  refine tsum_congr fun k => ?_
  rw [← Finset.sum_mul, vandermonde_antidiagonal (fun i => rcoeff i A) (fun i => rcoeff i B) k m]
  simp only [rcoeff]
  rw [PowerSeries.coeff_mul, Int.cast_sum]
  push_cast
  rfl

private lemma shift_pow {r : ℝ} (hr : 0 ≤ r) {A : PowerSeries ℤ} (hA : Good r A) :
    ∀ d : ℕ, shift r (A ^ d) = (shift r A) ^ d
  | 0 => by rw [pow_zero, pow_zero, shift_one]
  | d + 1 => by
    rw [pow_succ, pow_succ, shift_mul hr (hA.pow hr d) hA, shift_pow hr hA d]

private lemma coeff_sub_C_nonneg {H : PowerSeries ℝ} (hH : ∀ k, 0 ≤ coeff k H) :
    ∀ k, 0 ≤ coeff k (H - C (constantCoeff H)) := by
  intro k
  rw [map_sub, PowerSeries.coeff_C]
  rcases k with _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [hH (k + 1)]

private lemma coeff_C_add_pow_ge {u : ℝ} (hu : 0 ≤ u) {Δ : PowerSeries ℝ}
    (hΔ : ∀ k, 0 ≤ coeff k Δ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ k, 0 ≤ coeff k ((C u + Δ) ^ d - C (u ^ d) - C ((d : ℝ) * u ^ (d - 1)) * Δ) := by
  have hexp : (C u + Δ) ^ d =
      ∑ j ∈ Finset.range (d + 1), C (((d.choose j : ℝ) * u ^ (d - j))) * Δ ^ j := by
    rw [add_comm (C u) Δ, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← map_pow]
    simp only [map_natCast]
    ring
  have hsplit : (C u + Δ) ^ d - C (u ^ d) - C ((d : ℝ) * u ^ (d - 1)) * Δ =
      ∑ j ∈ Finset.Icc 2 d, C (((d.choose j : ℝ) * u ^ (d - j))) * Δ ^ j := by
    rw [hexp]
    have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := by simp
    have h1 : (1 : ℕ) ∈ (Finset.range (d + 1)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have hsum := Finset.sum_erase_add (Finset.range (d + 1))
      (fun j => C (((d.choose j : ℝ) * u ^ (d - j))) * Δ ^ j) h0
    have hsum2 := Finset.sum_erase_add ((Finset.range (d + 1)).erase 0)
      (fun j => C (((d.choose j : ℝ) * u ^ (d - j))) * Δ ^ j) h1
    have hset : ((Finset.range (d + 1)).erase 0).erase 1 = Finset.Icc 2 d := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset] at hsum2
    have ht0 : C (((d.choose 0 : ℝ) * u ^ (d - 0))) * Δ ^ 0 = C (u ^ d) := by
      simp
    have ht1 : C (((d.choose 1 : ℝ) * u ^ (d - 1))) * Δ ^ 1 = C ((d : ℝ) * u ^ (d - 1)) * Δ := by
      simp [Nat.choose_one_right]
    rw [ht0] at hsum
    rw [ht1] at hsum2
    rw [← hsum, ← hsum2]
    ring
  intro k
  rw [hsplit, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  refine coeff_nonneg_mul (coeff_nonneg_C (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)))
    (coeff_nonneg_pow hΔ j) k

/-- For every n ≥ 2, the power series F with constant coefficient 1 satisfying
F = 1 + X*F^2 - X^n*F^(2n) has a negative coefficient. -/
theorem main_proof : ∀ n : ℕ, 2 ≤ n → ∀ F : PowerSeries ℤ, constantCoeff F = 1 →
    F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n) → ∃ M : ℕ, coeff M F < 0 := by
  intro n hn F h0 hF
  by_contra hneg
  push Not at hneg
  have hFeq : F + X ^ n * F ^ (2 * n) = 1 + X * F ^ 2 :=
    add_eq_of_eq_sub hF
  let c : ℕ → ℝ := fun k => rcoeff k F
  have hc0_nonneg : ∀ k, 0 ≤ c k := fun k => rcoeff_nonneg (hneg k)
  have hc0 : c 0 = 1 := by
    simp [c, rcoeff, PowerSeries.coeff_zero_eq_constantCoeff, h0]
  -- Step 1: Catalan upper bound c k ≤ catalan k ≤ 4 ^ k
  have hc_cat : ∀ k, c k ≤ (catalan k : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · simp [hc0]
      · have hnonneg_term : 0 ≤ coeff (k + 1) (X ^ n * F ^ (2 * n)) :=
          coeff_nonneg_mul (coeff_nonneg_pow coeff_nonneg_X n) (coeff_nonneg_pow hneg (2 * n)) (k + 1)
        have hle_int : coeff (k + 1) F ≤ coeff (k + 1) (1 + X * F ^ 2) := by
          have := congr_arg (coeff (k + 1)) hFeq
          rw [map_add] at this
          linarith
        have hle_real : c (k + 1) ≤ rcoeff (k + 1) (1 + X * F ^ 2) := by
          show ((coeff (k + 1) F : ℤ) : ℝ) ≤ ((coeff (k + 1) (1 + X * F ^ 2) : ℤ) : ℝ)
          exact_mod_cast hle_int
        have hrhs : rcoeff (k + 1) (1 + X * F ^ 2) =
            ∑ p ∈ antidiagonal k, c p.1 * c p.2 := by
          simp only [rcoeff]
          rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
            PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul, Int.cast_sum]
          refine Finset.sum_congr rfl fun p _ => by simp [c, rcoeff]
        rw [hrhs] at hle_real
        calc c (k + 1) ≤ ∑ p ∈ antidiagonal k, c p.1 * c p.2 := hle_real
          _ ≤ ∑ p ∈ antidiagonal k, (catalan p.1 : ℝ) * (catalan p.2 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            exact mul_le_mul (ih p.1 (by omega)) (ih p.2 (by omega)) (hc0_nonneg p.2) (Nat.cast_nonneg _)
          _ = (catalan (k + 1) : ℝ) := by
            rw [catalan_succ', Nat.cast_sum]
            refine Finset.sum_congr rfl fun p _ => by simp
  have hc_four : ∀ k, c k ≤ (4 : ℝ) ^ k := fun k => le_trans (hc_cat k) (catalan_le_four_pow k)
  -- Step 2: Radius of convergence R satisfies 1/8 ≤ R ≤ 1
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ Summable (fun k => c k * x ^ k)}
  have h18_mem : (1 / 8 : ℝ) ∈ S := by
    refine ⟨by norm_num, Summable.of_nonneg_of_le (fun k => mul_nonneg (hc0_nonneg k) (by positivity))
      (fun k => ?_) (summable_geometric_of_lt_one (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))⟩
    calc c k * (1 / 8 : ℝ) ^ k ≤ (4 : ℝ) ^ k * (1 / 8 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hc_four k) (by positivity)
      _ = (4 * (1 / 8 : ℝ)) ^ k := by rw [← mul_pow]
      _ = (1 / 2 : ℝ) ^ k := by norm_num
  let f : ℝ → ℝ := fun x => ∑' k, c k * x ^ k
  have hf_eq : ∀ x ∈ S, f x + x ^ n * (f x) ^ (2 * n) = 1 + x * (f x) ^ 2 := by
    intro x hx
    obtain ⟨hx0, hxs⟩ := hx
    have hpow2 := eval_pow hx0 hneg hxs 2
    have hpow2n := eval_pow hx0 hneg hxs (2 * n)
    have hX2 := eval_X_pow_mul hx0 hpow2.1 1
    have hXn := eval_X_pow_mul hx0 hpow2n.1 n
    have h1s : Summable (fun k => rcoeff k 1 * x ^ k) :=
      (eval_pow hx0 hneg hxs 0).1
    have h1t : (∑' k, rcoeff k 1 * x ^ k) = 1 := by
      simpa using (eval_pow hx0 hneg hxs 0).2
    have hlhs : (∑' k, rcoeff k (F + X ^ n * F ^ (2 * n)) * x ^ k) =
        f x + x ^ n * (f x) ^ (2 * n) := by
      have hfun : (fun k => rcoeff k (F + X ^ n * F ^ (2 * n)) * x ^ k) =
          fun k => c k * x ^ k + rcoeff k (X ^ n * F ^ (2 * n)) * x ^ k := by
        ext k; simp only [c, rcoeff, map_add, Int.cast_add, add_mul]
      rw [hfun, hxs.tsum_add hXn.1, hXn.2, hpow2n.2]
    have hrhs : (∑' k, rcoeff k (1 + X * F ^ 2) * x ^ k) =
        1 + x * (f x) ^ 2 := by
      have hfun : (fun k => rcoeff k (1 + X * F ^ 2) * x ^ k) =
          fun k => rcoeff k 1 * x ^ k + rcoeff k (X ^ 1 * F ^ 2) * x ^ k := by
        ext k; simp only [rcoeff, pow_one, map_add, Int.cast_add, add_mul]
      rw [hfun, h1s.tsum_add hX2.1, h1t, hX2.2, hpow2.2, pow_one]
    rw [← hlhs, hFeq, hrhs]
  have hf_bounds : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ 2 ∧ x * (f x) ^ 2 ≤ 1 ∧ x ≤ 1 := by
    intro x hx
    have hfe := hf_eq x hx
    have hf1 : 1 ≤ f x := by
      have h0le := Summable.le_tsum hx.2 0 (fun k _ => mul_nonneg (hc0_nonneg k) (pow_nonneg hx.1 k))
      simpa [hc0] using h0le
    set y := x * (f x) ^ 2
    have hy0 : 0 ≤ y := mul_nonneg hx.1 (sq_nonneg _)
    have hyn : x ^ n * (f x) ^ (2 * n) = y ^ n := by
      simp only [y, mul_pow, ← pow_mul]
    have hfy : f x = 1 + y - y ^ n := by linarith
    have hy1 : y ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hpow : y ^ 2 ≤ y ^ n := pow_le_pow_right₀ (le_of_lt hgt) hn
      have hsq : y < y ^ 2 := by nlinarith
      linarith
    have hf2 : f x ≤ 2 := by
      have : 0 ≤ y ^ n := pow_nonneg hy0 n
      linarith
    have hx1 : x ≤ 1 := by
      have hf2ge1 : 1 ≤ (f x) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hf1, hf2, hy1, hx1⟩
  have hS_ne : S.Nonempty := ⟨1 / 8, h18_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun x hx => (hf_bounds x hx).2.2.2⟩
  let R : ℝ := sSup S
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_csSup hS_bdd h18_mem)
  have hR_le : R ≤ 1 := csSup_le hS_ne (fun x hx => (hf_bounds x hx).2.2.2)
  -- Step 3 & 4: Uniform Cauchy majorant for all r ∈ (0, R)
  let c₀ : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 / 8 := by
    calc c₀ = (1 / 2 : ℝ) ^ (n + 1) := rfl
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 8 := by norm_num
  let B : ℝ := c₀ / 4
  let L : ℝ := 16 / c₀ ^ 2
  have hB_pos : 0 < B := by positivity
  have hL_pos : 0 < L := by positivity
  have h_majorant : ∀ r, 0 < r → r < R →
      (∀ m, Summable (fun k => ((k + m).choose m : ℝ) * c (k + m) * r ^ k)) ∧
      shiftCoeff r F 0 ≤ 2 ∧
      ∀ m ≥ 1, shiftCoeff r F m ≤ B * (catalan (m - 1) : ℝ) * L ^ m := by
    intro r hr0 hrR
    obtain ⟨r', hr'S, hrr'⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hrR
    have hrS : r ∈ S := by
      refine ⟨hr0.le, Summable.of_nonneg_of_le
        (fun k => mul_nonneg (hc0_nonneg k) (pow_nonneg hr0.le k))
        (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hrr'.le k) (hc0_nonneg k))
        hr'S.2⟩
    have hGoodF : Good r F := ⟨hneg, r', hrr', hr'S.2⟩
    have hsumm : ∀ m, Summable (fun k => ((k + m).choose m : ℝ) * c (k + m) * r ^ k) :=
      fun m => hGoodF.summable_shift hr0.le m
    let G : PowerSeries ℝ := shift r F
    have hG_eq : G + (C r + X) ^ n * G ^ (2 * n) = 1 + (C r + X) * G ^ 2 := by
      have h1 := congr_arg (shift r) hFeq
      rw [shift_add hr0.le hGoodF ((Good.X r).pow hr0.le n |>.mul hr0.le (hGoodF.pow hr0.le (2 * n))),
        shift_add hr0.le (Good.one r) ((Good.X r).mul hr0.le (hGoodF.pow hr0.le 2)),
        shift_one,
        shift_mul hr0.le ((Good.X r).pow hr0.le n) (hGoodF.pow hr0.le (2 * n)),
        shift_mul hr0.le (Good.X r) (hGoodF.pow hr0.le 2),
        shift_pow hr0.le (Good.X r) n,
        shift_pow hr0.le hGoodF (2 * n),
        shift_pow hr0.le hGoodF 2,
        shift_X] at h1
      exact h1
    have hG0 : constantCoeff G = f r := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shift, shiftCoeff]
      simp [f, c]
    have hfr_bounds := hf_bounds r hrS
    obtain ⟨hfr1, hfr2, hyr1, hr1⟩ := hfr_bounds
    have hG_nonneg : ∀ m, 0 ≤ coeff m G := by
      intro m
      rw [coeff_shift, shiftCoeff]
      exact tsum_nonneg fun k =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc0_nonneg _)) (pow_nonneg hr0.le k)
    -- Uniform lower bound on A_r
    let f_r := f r
    let y_r := r * f_r ^ 2
    let A_r := 1 - 2 * r * f_r + 2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1)
    have hAr_ge : c₀ ≤ A_r := by
      have hfr_pos : 0 < f_r := by linarith
      have hyr0 : 0 ≤ y_r := mul_nonneg hr0.le (sq_nonneg _)
      have hyn : r ^ n * f_r ^ (2 * n) = y_r ^ n := by
        simp only [y_r, mul_pow, ← pow_mul]
      have hfe := hf_eq r hrS
      have hmul : f_r * A_r = 1 - y_r + (2 * (n : ℝ) - 1) * y_r ^ n := by
        have hpow : f_r * f_r ^ (2 * n - 1) = f_r ^ (2 * n) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have h1 : f_r * (2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1)) = 2 * (n : ℝ) * y_r ^ n := by
          calc f_r * (2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1))
              = 2 * (n : ℝ) * (r ^ n * (f_r * f_r ^ (2 * n - 1))) := by ring
            _ = 2 * (n : ℝ) * (r ^ n * f_r ^ (2 * n)) := by rw [hpow]
            _ = 2 * (n : ℝ) * y_r ^ n := by rw [hyn]
        have h2 : f_r * (2 * r * f_r) = 2 * y_r := by simp only [y_r]; ring
        have h3 : f_r = 1 + y_r - y_r ^ n := by linarith
        calc f_r * A_r = f_r - f_r * (2 * r * f_r) + f_r * (2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1)) := by
              simp only [A_r]; ring
          _ = f_r - 2 * y_r + 2 * (n : ℝ) * y_r ^ n := by rw [h2, h1]
          _ = 1 - y_r + (2 * (n : ℝ) - 1) * y_r ^ n := by linarith
      have hlb : (1 / 2 : ℝ) ^ n ≤ f_r * A_r := by
        rw [hmul]
        by_cases hy : y_r ≤ 1 / 2
        · have h1 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
            calc (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              _ = 1 / 2 := pow_one _
          have h2 : 0 ≤ (2 * (n : ℝ) - 1) * y_r ^ n := by
            have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            exact mul_nonneg (by linarith) (pow_nonneg hyr0 n)
          linarith
        · push Not at hy
          have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hpow : (1 / 2 : ℝ) ^ n ≤ y_r ^ n := pow_le_pow_left₀ (by norm_num) hy.le n
          have h2 : (1 / 2 : ℝ) ^ n ≤ (2 * (n : ℝ) - 1) * y_r ^ n :=
            calc (1 / 2 : ℝ) ^ n = 1 * (1 / 2 : ℝ) ^ n := (one_mul _).symm
              _ ≤ (2 * (n : ℝ) - 1) * y_r ^ n :=
                mul_le_mul hn1 hpow (by positivity) (by linarith)
          linarith
      have hAr_nonneg : 0 ≤ A_r := by
        by_contra hlt
        push Not at hlt
        have : f_r * A_r < 0 := mul_neg_of_pos_of_neg hfr_pos hlt
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith
      have : 2 * A_r ≥ f_r * A_r := mul_le_mul_of_nonneg_right hfr2 hAr_nonneg
      have hc0_eq : c₀ = (1 / 2 : ℝ) ^ n / 2 := by
        simp only [c₀, pow_succ]; ring
      rw [hc0_eq]
      linarith
    -- Decompose G = C f_r + Δ and extract coefficient recurrence
    let Δ : PowerSeries ℝ := G - C f_r
    have hΔ_eq : G = C f_r + Δ := by simp [Δ]
    have hΔ0 : coeff 0 Δ = 0 := by
      simp [Δ, PowerSeries.coeff_zero_eq_constantCoeff, hG0, f_r]
    have hΔ_nonneg : ∀ m, 0 ≤ coeff m Δ := by
      simpa [Δ, hG0, f_r] using coeff_sub_C_nonneg hG_nonneg
    have hΔ_pos : ∀ m ≥ 1, coeff m Δ = coeff m G := by
      intro m hm
      simp [Δ, PowerSeries.coeff_C, Nat.ne_of_gt hm]
    -- Lower bound on coeff m ((C r + X)^n * G^(2n)) for m ≥ 1
    have h_lhs_lb : ∀ m ≥ 1,
        2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1) * coeff m G ≤
          coeff m ((C r + X) ^ n * G ^ (2 * n)) := by
      intro m hm
      let P : PowerSeries ℝ := (C r + X) ^ n - C (r ^ n)
      have hCrX_nonneg : ∀ k, 0 ≤ coeff k ((C r + X) ^ n) :=
        coeff_nonneg_pow (coeff_nonneg_add (coeff_nonneg_C hr0.le) coeff_nonneg_X) n
      have hP_nonneg : ∀ k, 0 ≤ coeff k P := by
        have hcc : constantCoeff ((C r + X) ^ n) = r ^ n := by simp
        simpa [P, hcc] using coeff_sub_C_nonneg hCrX_nonneg
      let Q : PowerSeries ℝ :=
        G ^ (2 * n) - C (f_r ^ (2 * n)) - C (2 * (n : ℝ) * f_r ^ (2 * n - 1)) * Δ
      have hQ_nonneg : ∀ k, 0 ≤ coeff k Q := by
        have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
        have htmp := coeff_C_add_pow_ge (u := f_r) (by linarith) hΔ_nonneg (d := 2 * n) (by omega)
        simpa [Q, ← hΔ_eq, h2n_cast] using htmp
      have hG2n_nonneg : ∀ k, 0 ≤ coeff k (G ^ (2 * n)) := coeff_nonneg_pow hG_nonneg (2 * n)
      have hident : (C r + X) ^ n * G ^ (2 * n) =
          C (r ^ n * f_r ^ (2 * n)) + C (2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1)) * Δ +
            (C (r ^ n) * Q + P * G ^ (2 * n)) := by
        have h1 : (C r + X) ^ n = C (r ^ n) + P := by simp [P]
        have h2 : G ^ (2 * n) = C (f_r ^ (2 * n)) + C (2 * (n : ℝ) * f_r ^ (2 * n - 1)) * Δ + Q := by
          simp [Q]
        calc (C r + X) ^ n * G ^ (2 * n)
            = (C (r ^ n) + P) * G ^ (2 * n) := by rw [h1]
          _ = C (r ^ n) * G ^ (2 * n) + P * G ^ (2 * n) := add_mul _ _ _
          _ = C (r ^ n) * (C (f_r ^ (2 * n)) + C (2 * (n : ℝ) * f_r ^ (2 * n - 1)) * Δ + Q) +
                P * G ^ (2 * n) := by rw [h2]
          _ = C (r ^ n * f_r ^ (2 * n)) + C (2 * (n : ℝ) * r ^ n * f_r ^ (2 * n - 1)) * Δ +
                (C (r ^ n) * Q + P * G ^ (2 * n)) := by
              simp only [map_mul]
              ring
      have hrem : 0 ≤ coeff m (C (r ^ n) * Q + P * G ^ (2 * n)) :=
        coeff_nonneg_add (coeff_nonneg_mul (coeff_nonneg_C (pow_nonneg hr0.le n)) hQ_nonneg)
          (coeff_nonneg_mul hP_nonneg hG2n_nonneg) m
      rw [hident, map_add, map_add, PowerSeries.coeff_C, if_neg (Nat.ne_of_gt hm), zero_add,
        PowerSeries.coeff_C_mul, hΔ_pos m hm]
      linarith
    -- Recurrence inequality A_r * coeff m G ≤ r * coeff m (Δ^2) + coeff (m - 1) (G^2)
    have h_rec : ∀ m ≥ 1,
        c₀ * coeff m G ≤ r * coeff m (Δ ^ 2) + coeff (m - 1) (G ^ 2) := by
      intro m hm
      have hcm := congr_arg (coeff m) hG_eq
      have hrhs_eq : coeff m (1 + (C r + X) * G ^ 2) =
          2 * r * f_r * coeff m G + r * coeff m (Δ ^ 2) + coeff (m - 1) (G ^ 2) := by
        have hdecomp : 1 + (C r + X) * G ^ 2 =
            (1 + C (r * f_r ^ 2)) + C (2 * r * f_r) * Δ + C r * Δ ^ 2 + X * G ^ 2 := by
          rw [hΔ_eq]
          simp only [map_mul, map_pow, map_ofNat]
          ring
        rw [hdecomp]
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C, if_neg (Nat.ne_of_gt hm),
          PowerSeries.coeff_C_mul, hΔ_pos m hm]
        have hX : coeff m (X * G ^ 2) = coeff (m - 1) (G ^ 2) := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
          rw [PowerSeries.coeff_succ_X_mul]
          simp
        rw [hX]
        ring
      rw [map_add, hrhs_eq] at hcm
      have hlb := h_lhs_lb m hm
      have hAr_le : A_r * coeff m G ≤ r * coeff m (Δ ^ 2) + coeff (m - 1) (G ^ 2) := by
        simp only [A_r]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hAr_ge (hG_nonneg m)) hAr_le
    -- Strong induction for the uniform majorant
    have h_ind : ∀ m ≥ 1, coeff m G ≤ B * (catalan (m - 1) : ℝ) * L ^ m := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        rcases m with _ | k
        · omega
        rcases k with _ | k
        · -- m = 1
          have hΔ2 : coeff 1 (Δ ^ 2) = 0 := by
            rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i Δ * coeff j Δ) 1]
            simp [Finset.sum_range_succ, hΔ0]
          have hG2 : coeff 0 (G ^ 2) ≤ 4 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hG0]
            nlinarith
          have h1 := h_rec 1 (le_refl 1)
          rw [hΔ2, mul_zero, zero_add] at h1
          have hBL : B * L = 4 / c₀ := by
            simp only [B, L]
            field_simp [ne_of_gt hc₀_pos]
            norm_num
          simp only [zero_add, Nat.sub_self, catalan_zero, Nat.cast_one, mul_one, pow_one]
          rw [hBL, le_div_iff₀ hc₀_pos]
          linarith
        · -- m = k + 2
          have hrec := h_rec (k + 2) (by omega)
          -- Term 1: r * coeff (k + 2) (Δ^2) ≤ B^2 * catalan (k + 1) * L ^ (k + 2)
          have hterm1 : r * coeff (k + 2) (Δ ^ 2) ≤ B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) := by
            have hΔ2_eq : coeff (k + 2) (Δ ^ 2) =
                ∑ p ∈ antidiagonal k, coeff (p.1 + 1) G * coeff (p.2 + 1) G := by
              rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff i Δ * coeff j Δ) (k + 2)]
              rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, hΔ0, mul_zero,
                zero_mul, add_zero, add_zero]
              rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => coeff (i + 1) G * coeff (j + 1) G) k]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              have hsub : k + 2 - (j + 1) = (k - j) + 1 := by omega
              rw [hsub, hΔ_pos (j + 1) (by omega), hΔ_pos ((k - j) + 1) (by omega)]
            have hΔ2_le : coeff (k + 2) (Δ ^ 2) ≤ B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) := by
              rw [hΔ2_eq]
              calc ∑ p ∈ antidiagonal k, coeff (p.1 + 1) G * coeff (p.2 + 1) G
                  ≤ ∑ p ∈ antidiagonal k,
                      (B * (catalan p.1 : ℝ) * L ^ (p.1 + 1)) * (B * (catalan p.2 : ℝ) * L ^ (p.2 + 1)) := by
                    refine Finset.sum_le_sum fun p hp => ?_
                    rw [HasAntidiagonal.mem_antidiagonal] at hp
                    exact mul_le_mul (ih (p.1 + 1) (by omega) (by omega))
                      (ih (p.2 + 1) (by omega) (by omega)) (hG_nonneg _) (by positivity)
                _ = B ^ 2 * L ^ (k + 2) * ∑ p ∈ antidiagonal k, (catalan p.1 : ℝ) * (catalan p.2 : ℝ) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun p hp => ?_
                    rw [HasAntidiagonal.mem_antidiagonal] at hp
                    have hexp : L ^ (p.1 + 1) * L ^ (p.2 + 1) = L ^ (k + 2) := by
                      rw [← pow_add]; congr 1; omega
                    calc (B * (catalan p.1 : ℝ) * L ^ (p.1 + 1)) * (B * (catalan p.2 : ℝ) * L ^ (p.2 + 1))
                        = B ^ 2 * (L ^ (p.1 + 1) * L ^ (p.2 + 1)) * ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) := by ring
                      _ = B ^ 2 * L ^ (k + 2) * ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) := by rw [hexp]
                _ = B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) := by
                    rw [catalan_succ', Nat.cast_sum]
                    simp only [Nat.cast_mul]; ring
            calc r * coeff (k + 2) (Δ ^ 2) ≤ 1 * coeff (k + 2) (Δ ^ 2) :=
                  mul_le_mul_of_nonneg_right hr1 (coeff_nonneg_pow hΔ_nonneg 2 _)
              _ = coeff (k + 2) (Δ ^ 2) := one_mul _
              _ ≤ B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) := hΔ2_le
          -- Term 2: coeff (k + 1) (G^2) ≤ (4 * B + B^2) * catalan (k + 1) * L ^ (k + 1)
          have hterm2 : coeff (k + 1) (G ^ 2) ≤ (4 * B + B ^ 2) * (catalan (k + 1) : ℝ) * L ^ (k + 1) := by
            rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i G * coeff j G) (k + 1)]
            rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero]
            have h0G : coeff 0 G = f_r := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
            have hcat_le : (catalan k : ℝ) ≤ (catalan (k + 1) : ℝ) := by
              exact_mod_cast catalan_le_succ k
            have hfirst : coeff 0 G * coeff (k + 1) G ≤ 2 * B * (catalan (k + 1) : ℝ) * L ^ (k + 1) := by
              rw [h0G]
              have hih := ih (k + 1) (by omega) (by omega)
              simp only [Nat.add_sub_cancel] at hih
              calc f_r * coeff (k + 1) G ≤ 2 * (B * (catalan k : ℝ) * L ^ (k + 1)) :=
                    mul_le_mul hfr2 hih (hG_nonneg _) (by norm_num)
                _ ≤ 2 * (B * (catalan (k + 1) : ℝ) * L ^ (k + 1)) := by
                    gcongr
                _ = 2 * B * (catalan (k + 1) : ℝ) * L ^ (k + 1) := by ring
            have hlast : coeff (k + 1) G * coeff 0 G ≤ 2 * B * (catalan (k + 1) : ℝ) * L ^ (k + 1) := by
              rw [mul_comm]; exact hfirst
            have hmid : ∑ x ∈ Finset.range k, coeff (x + 1) G * coeff (k + 1 - (x + 1)) G ≤
                B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 1) := by
              rcases k with _ | k'
              · simp; positivity
              · have hmid_eq : ∑ x ∈ Finset.range (k' + 1), coeff (x + 1) G * coeff (k' + 1 + 1 - (x + 1)) G =
                    ∑ p ∈ antidiagonal k', coeff (p.1 + 1) G * coeff (p.2 + 1) G := by
                  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun i j => coeff (i + 1) G * coeff (j + 1) G) k']
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rw [Finset.mem_range] at hx
                  have hsub : k' + 1 + 1 - (x + 1) = k' - x + 1 := by omega
                  rw [hsub]
                rw [hmid_eq]
                calc ∑ p ∈ antidiagonal k', coeff (p.1 + 1) G * coeff (p.2 + 1) G
                    ≤ ∑ p ∈ antidiagonal k',
                        (B * (catalan p.1 : ℝ) * L ^ (p.1 + 1)) * (B * (catalan p.2 : ℝ) * L ^ (p.2 + 1)) := by
                      refine Finset.sum_le_sum fun p hp => ?_
                      rw [HasAntidiagonal.mem_antidiagonal] at hp
                      exact mul_le_mul (ih (p.1 + 1) (by omega) (by omega))
                        (ih (p.2 + 1) (by omega) (by omega)) (hG_nonneg _) (by positivity)
                  _ = B ^ 2 * L ^ (k' + 2) * ∑ p ∈ antidiagonal k', (catalan p.1 : ℝ) * (catalan p.2 : ℝ) := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun p hp => ?_
                      rw [HasAntidiagonal.mem_antidiagonal] at hp
                      have hexp : L ^ (p.1 + 1) * L ^ (p.2 + 1) = L ^ (k' + 2) := by
                        rw [← pow_add]; congr 1; omega
                      calc (B * (catalan p.1 : ℝ) * L ^ (p.1 + 1)) * (B * (catalan p.2 : ℝ) * L ^ (p.2 + 1))
                          = B ^ 2 * (L ^ (p.1 + 1) * L ^ (p.2 + 1)) * ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) := by ring
                        _ = B ^ 2 * L ^ (k' + 2) * ((catalan p.1 : ℝ) * (catalan p.2 : ℝ)) := by rw [hexp]
                  _ = B ^ 2 * (catalan (k' + 1) : ℝ) * L ^ (k' + 2) := by
                      rw [catalan_succ', Nat.cast_sum]
                      simp only [Nat.cast_mul]; ring
                  _ ≤ B ^ 2 * (catalan (k' + 2) : ℝ) * L ^ (k' + 2) := by
                      have hcl : (catalan (k' + 1) : ℝ) ≤ (catalan (k' + 2) : ℝ) := by
                        exact_mod_cast catalan_le_succ (k' + 1)
                      gcongr
            linarith
          -- Combine Term 1 and Term 2
          have hcoef : B + (4 + B) / L ≤ c₀ := by
            have h1 : (4 + B) / L = (4 + c₀ / 4) * c₀ ^ 2 / 16 := by
              simp only [B, L]
              field_simp [ne_of_gt hc₀_pos]
            rw [h1]
            have : (4 + c₀ / 4) * c₀ ^ 2 / 16 ≤ c₀ / 4 := by nlinarith
            simp only [B]; linarith
          have hpowL : L ^ (k + 2) = L * L ^ (k + 1) := by rw [pow_succ']
          have hcomb : B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) +
              (4 * B + B ^ 2) * (catalan (k + 1) : ℝ) * L ^ (k + 1) =
              (B + (4 + B) / L) * (B * (catalan (k + 1) : ℝ) * L ^ (k + 2)) := by
            rw [hpowL]
            field_simp [ne_of_gt hL_pos]
          have hfinal : c₀ * coeff (k + 2) G ≤ c₀ * (B * (catalan (k + 1) : ℝ) * L ^ (k + 2)) := by
            calc c₀ * coeff (k + 2) G
                ≤ r * coeff (k + 2) (Δ ^ 2) + coeff (k + 1) (G ^ 2) := hrec
              _ ≤ B ^ 2 * (catalan (k + 1) : ℝ) * L ^ (k + 2) +
                    (4 * B + B ^ 2) * (catalan (k + 1) : ℝ) * L ^ (k + 1) := add_le_add hterm1 hterm2
              _ = (B + (4 + B) / L) * (B * (catalan (k + 1) : ℝ) * L ^ (k + 2)) := hcomb
              _ ≤ c₀ * (B * (catalan (k + 1) : ℝ) * L ^ (k + 2)) :=
                    mul_le_mul_of_nonneg_right hcoef (by positivity)
          have hle := le_of_mul_le_mul_left hfinal hc₀_pos
          simpa only [Nat.add_sub_cancel] using hle
    refine ⟨hsumm, ?_, ?_⟩
    · have : shiftCoeff r F 0 = f r := by
        rw [← coeff_shift, PowerSeries.coeff_zero_eq_constantCoeff, hG0]
      rw [this]; exact hfr2
    · intro m hm
      rw [← coeff_shift]
      exact h_ind m hm
  -- Step 5: Contradiction at r + h > R
  let M : ℝ := 4 * L
  have hM_pos : 0 < M := by positivity
  let r : ℝ := max (R / 2) (R - 1 / (8 * M))
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt : r < R := max_lt (by linarith) (by
    have : (0 : ℝ) < 1 / (8 * M) := by positivity
    linarith)
  let h : ℝ := 1 / (2 * M)
  have hh_pos : 0 < h := by positivity
  have hrh_gt : R < r + h := by
    have h1 : R - 1 / (8 * M) ≤ r := le_max_right _ _
    have h2 : (1 : ℝ) / (8 * M) < 1 / (2 * M) := by
      have : 2 * M < 8 * M := by linarith
      exact one_div_lt_one_div_of_lt (by positivity) this
    linarith
  obtain ⟨hsumm_r, ha0_le, ham_le⟩ := h_majorant r hr_pos hr_lt
  have hrh_summ : Summable (fun k => c k * (r + h) ^ k) := by
    refine summable_of_sum_range_le (c := 2 + 2 * B)
      (fun k => mul_nonneg (hc0_nonneg k) (pow_nonneg (by linarith) k)) fun N => ?_
    rcases N with _ | N
    · simp; linarith
    have hexpand : ∑ k ∈ Finset.range (N + 1), c k * (r + h) ^ k =
        ∑ m ∈ Finset.range (N + 1), h ^ m *
          ∑ k ∈ Finset.Icc m N, (k.choose m : ℝ) * c k * r ^ (k - m) := by
      have h1 : ∀ k ∈ Finset.range (N + 1),
          c k * (r + h) ^ k =
            ∑ m ∈ Finset.range (N + 1),
              if m ≤ k then h ^ m * ((k.choose m : ℝ) * c k * r ^ (k - m)) else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [add_comm r h, add_pow, Finset.mul_sum]
        have hsub : Finset.range (k + 1) ⊆ Finset.range (N + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (N + 1)).filter (fun m => m ≤ k) = Finset.range (k + 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.range (N + 1)).filter (fun k => m ≤ k) = Finset.Icc m N := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]
    rw [hexpand]
    have hinner_le : ∀ m ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.Icc m N, (k.choose m : ℝ) * c k * r ^ (k - m) ≤ shiftCoeff r F m := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hreindex : ∑ k ∈ Finset.Icc m N, (k.choose m : ℝ) * c k * r ^ (k - m) =
          ∑ j ∈ Finset.range (N + 1 - m), ((j + m).choose m : ℝ) * c (j + m) * r ^ j := by
        refine Finset.sum_nbij (fun k => k - m) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
          dsimp only at heq
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          refine ⟨j + m, ?_, Nat.add_sub_cancel j m⟩
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          rw [Nat.sub_add_cancel hk.1]
      rw [hreindex, shiftCoeff]
      exact (hsumm_r m).sum_le_tsum (Finset.range (N + 1 - m))
        (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc0_nonneg _)) (pow_nonneg hr_pos.le j))
    have hstep1 : ∑ m ∈ Finset.range (N + 1), h ^ m *
          ∑ k ∈ Finset.Icc m N, (k.choose m : ℝ) * c k * r ^ (k - m) ≤
        ∑ m ∈ Finset.range (N + 1), h ^ m * shiftCoeff r F m :=
      Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hinner_le m hm) (pow_nonneg hh_pos.le m)
    have hstep2 : ∑ m ∈ Finset.range (N + 1), h ^ m * shiftCoeff r F m ≤ 2 + 2 * B := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
      have htail : ∑ m ∈ Finset.range N, h ^ (m + 1) * shiftCoeff r F (m + 1) ≤
          B * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 := ham_le (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h1
        have hcat : (catalan m : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
          calc (catalan m : ℝ) ≤ (4 : ℝ) ^ m := catalan_le_four_pow m
            _ ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
        have h2 : shiftCoeff r F (m + 1) ≤ B * M ^ (m + 1) := by
          calc shiftCoeff r F (m + 1) ≤ B * (catalan m : ℝ) * L ^ (m + 1) := h1
            _ ≤ B * (4 : ℝ) ^ (m + 1) * L ^ (m + 1) := by gcongr
            _ = B * M ^ (m + 1) := by simp only [M, mul_pow]; ring
        have hMh : h * M = 1 / 2 := by
          simp only [h]
          field_simp [ne_of_gt hM_pos]
        calc h ^ (m + 1) * shiftCoeff r F (m + 1)
            ≤ h ^ (m + 1) * (B * M ^ (m + 1)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hh_pos.le _)
          _ = B * (h ^ (m + 1) * M ^ (m + 1)) := by ring
          _ = B * (h * M) ^ (m + 1) := by rw [← mul_pow]
          _ = B * (1 / 2 : ℝ) ^ (m + 1) := by rw [hMh]
      have hgeom : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 2 := by
        have hsum := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
        have hshift : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) =
            (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
        have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hcalc : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ N := by
          ring
        rw [hshift, hsum, hcalc]
        linarith
      linarith [mul_le_mul_of_nonneg_left hgeom hB_pos.le]
    exact le_trans hstep1 hstep2
  have hrh_mem : r + h ∈ S := ⟨by linarith, hrh_summ⟩
  have hrh_le : r + h ≤ R := le_csSup hS_bdd hrh_mem
  linarith

end OMA.A395836Proof

open OMA.A395836Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a395836.main :=
  main_proof
