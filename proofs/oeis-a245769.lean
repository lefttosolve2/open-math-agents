import OMAStatements.S_oeis_a245769
import Mathlib

namespace OMA.S_oeis_a245769.Proof

open Filter Finset Topology

/-!
We prove Zhi-Wei Sun's conjecture for OEIS A245769:
`a(n) = ∑_{k=0}^n C(n, k) * C(n + k, k) / (2k - 1)`.

1. Order-3 Zeilberger creative telescoping proves the exact recurrence
   `(n + 1) * a(n) - (7n + 15) * a(n + 1) + (7n + 13) * a(n + 2) - (n + 3) * a(n + 3) = 0`,
   with certificate `G(n, k) = (4n + 8) * k^2 * (2k - 1) / ((n+3+k)(n+2+k)(n+1+k)) * F(n + 3, k)`.
2. Induction from `n = 4` proves the invariant sandwich `lo n < ratio n < hi n` for all `n ≥ 4`,
   where `L = 3 + 2 * √2`, `lo n = L * (2n - 3) / (2n)`, and `hi n = L * (4n - 3) / (4n + 3)`.
   Since `hi n < lo (n + 1)` for all `n ≥ 3`, this immediately gives `ratio n < ratio (n + 1)`
   for `n ≥ 3` and `Tendsto ratio atTop (𝓝 L)`.
3. For `rootRatio`: `n = 5` is verified by exact integer power comparison; for `n ≥ 6`,
   `D(n) := (n + 1) * log(ratio n) - log(a(n + 1))` is strictly increasing with `D(6) > 8/5`,
   while `n(n + 1)/2 * log(ratio(n + 1)/ratio n) ≤ n(n + 1)/2 * (hi(n + 1)/lo n - 1) < 8/5 < D(n)`.
4. Telescoping `L * (k - 2) / k < lo k < ratio k < L` gives `c₁ * L^n / n^2 ≤ a(n) ≤ c₂ * L^n`,
   hence `a(n)^(1/n) → L` and `rootRatio n → 1`.
-/

/-! ### Part 1: Zeilberger Creative Telescoping and Order-3 Recurrence -/

private def F (n k : ℕ) : ℚ :=
  (n.choose k : ℚ) * ((n + k).choose k : ℚ) / (2 * (k : ℚ) - 1)

private lemma a_eq_sum_F (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), F n k := rfl

private lemma F_eq_zero_of_lt {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

private lemma a_eq_sum_F_extend (n M : ℕ) (hM : n + 1 ≤ M) :
    a n = ∑ k ∈ Finset.range M, F n k := by
  rw [a_eq_sum_F]
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro k _ hkn
  rw [Finset.mem_range] at hkn
  exact F_eq_zero_of_lt (by omega)

private lemma choose_step_nat (m k : ℕ) (h : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h1 : (m + 1).choose k = (m + 1).choose (m + 1 - k) :=
    (Nat.choose_symm (by omega)).symm
  have h2 : m.choose k = m.choose (m - k) := (Nat.choose_symm h).symm
  have h3 : m + 1 - k = (m - k) + 1 := by omega
  rw [h1, h2, h3]
  have h4 := Nat.add_one_mul_choose_eq m (m - k)
  linarith

private lemma choose_step_q (m k : ℕ) :
    ((m : ℚ) + 1) * (m.choose k : ℚ) = ((m : ℚ) + 1 - (k : ℚ)) * ((m + 1).choose k : ℚ) := by
  by_cases h : k ≤ m
  · have hnat := choose_step_nat m k h
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    have hle : k ≤ m + 1 := by omega
    push_cast [Nat.cast_sub hle] at hq
    linarith
  · by_cases h2 : k = m + 1
    · subst h2
      rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1)]
      push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
          Nat.choose_eq_zero_of_lt (by omega : m + 1 < k)]
      simp

private lemma choose_succ_k_q (m k : ℕ) :
    ((k : ℚ) + 1) * (m.choose (k + 1) : ℚ) = ((m : ℚ) - (k : ℚ)) * (m.choose k : ℚ) := by
  by_cases h : k ≤ m
  · have hnat := Nat.choose_succ_right_eq m k
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast [Nat.cast_sub h] at hq
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
        Nat.choose_eq_zero_of_lt (by omega : m < k + 1)]
    simp

private lemma two_k_sub_one_ne_zero (k : ℕ) : (2 * (k : ℚ) - 1) ≠ 0 := by
  intro h
  have : (2 * k : ℤ) = 1 := by exact_mod_cast (show 2 * (k : ℚ) = 1 by linarith)
  omega

private lemma two_k_add_one_ne_zero (k : ℕ) : (2 * (k : ℚ) + 1) ≠ 0 := by
  positivity

private lemma F_shift_n (m k : ℕ) :
    ((m : ℚ) + 1 + (k : ℚ)) * F m k = ((m : ℚ) + 1 - (k : ℚ)) * F (m + 1) k := by
  unfold F
  have h1 := choose_step_q m k
  have h2 := choose_step_q (m + k) k
  push_cast at h2
  have h2' : ((m : ℚ) + (k : ℚ) + 1) * ((m + k).choose k : ℚ) =
      ((m : ℚ) + 1) * ((m + 1 + k).choose k : ℚ) := by
    have heq : m + k + 1 = m + 1 + k := by omega
    rw [← heq]
    linear_combination h2
  have hne_m : (m : ℚ) + 1 ≠ 0 := by positivity
  have hne_2k := two_k_sub_one_ne_zero k
  have hprod : ((m : ℚ) + 1) * (((m : ℚ) + 1 + (k : ℚ)) * (m.choose k : ℚ) * ((m + k).choose k : ℚ)) =
      ((m : ℚ) + 1) * (((m : ℚ) + 1 - (k : ℚ)) * ((m + 1).choose k : ℚ) * ((m + 1 + k).choose k : ℚ)) := by
    linear_combination ((m : ℚ) + 1) * ((m + 1 + k).choose k : ℚ) * h1 +
      ((m : ℚ) + 1) * (m.choose k : ℚ) * h2'
  have hcore := mul_left_cancel₀ hne_m hprod
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, hcore]

private lemma F_shift_k (m k : ℕ) :
    ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) * F m (k + 1) =
      ((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) * (2 * (k : ℚ) - 1) * F m k := by
  have h1 := choose_succ_k_q m k
  have h2 := choose_succ_k_q (m + k + 1) k
  push_cast at h2
  have h3 := choose_step_q (m + k) k
  push_cast at h3
  have h23 : ((k : ℚ) + 1) * ((m + (k + 1)).choose (k + 1) : ℚ) =
      ((m : ℚ) + (k : ℚ) + 1) * ((m + k).choose k : ℚ) := by
    have heq : m + (k + 1) = m + k + 1 := by omega
    rw [heq]
    linear_combination h2 - h3
  have h2k1 : (2 * ((k + 1 : ℕ) : ℚ) - 1) = 2 * (k : ℚ) + 1 := by push_cast; ring
  have hne1 := two_k_sub_one_ne_zero k
  have hne2 := two_k_add_one_ne_zero k
  unfold F
  rw [h2k1]
  have hL : ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) *
      ((m.choose (k + 1) : ℚ) * ((m + (k + 1)).choose (k + 1) : ℚ) / (2 * (k : ℚ) + 1)) =
      ((k : ℚ) + 1) ^ 2 * (m.choose (k + 1) : ℚ) * ((m + (k + 1)).choose (k + 1) : ℚ) := by
    rw [mul_div_assoc', mul_comm (((k : ℚ) + 1) ^ 2), mul_assoc, mul_div_cancel_left₀ _ hne2]; ring
  have hR : ((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) * (2 * (k : ℚ) - 1) *
      ((m.choose k : ℚ) * ((m + k).choose k : ℚ) / (2 * (k : ℚ) - 1)) =
      ((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1) * (m.choose k : ℚ) * ((m + k).choose k : ℚ) := by
    rw [mul_div_assoc', mul_comm (((m : ℚ) - (k : ℚ)) * ((m : ℚ) + (k : ℚ) + 1)), mul_assoc,
        mul_div_cancel_left₀ _ hne1]; ring
  rw [hL, hR]
  linear_combination ((k : ℚ) + 1) * ((m + (k + 1)).choose (k + 1) : ℚ) * h1 +
    ((m : ℚ) - (k : ℚ)) * (m.choose k : ℚ) * h23

private def Gcert (n k : ℕ) : ℚ :=
  (4 * (n : ℚ) + 8) * (k : ℚ) ^ 2 * (2 * (k : ℚ) - 1) /
    (((n : ℚ) + 3 + (k : ℚ)) * ((n : ℚ) + 2 + (k : ℚ)) * ((n : ℚ) + 1 + (k : ℚ))) * F (n + 3) k

private lemma Gcert_zero (n : ℕ) : Gcert n 0 = 0 := by
  simp [Gcert]

private lemma Gcert_top (n : ℕ) : Gcert n (n + 4) = 0 := by
  simp [Gcert, F_eq_zero_of_lt (by omega : n + 3 < n + 4)]

private lemma zeilberger_step (n k : ℕ) :
    ((n : ℚ) + 1) * F n k - (7 * (n : ℚ) + 15) * F (n + 1) k +
      (7 * (n : ℚ) + 13) * F (n + 2) k - ((n : ℚ) + 3) * F (n + 3) k =
    Gcert n (k + 1) - Gcert n k := by
  have hd1 : (n : ℚ) + 1 + (k : ℚ) ≠ 0 := by positivity
  have hd2 : (n : ℚ) + 2 + (k : ℚ) ≠ 0 := by positivity
  have hd3 : (n : ℚ) + 3 + (k : ℚ) ≠ 0 := by positivity
  have hd4 : (n : ℚ) + 4 + (k : ℚ) ≠ 0 := by positivity
  have hF2 : F (n + 2) k = ((n : ℚ) + 3 - k) / ((n : ℚ) + 3 + k) * F (n + 3) k := by
    have h := F_shift_n (n + 2) k
    push_cast at h
    have h' : ((n : ℚ) + 3 + k) * F (n + 2) k = ((n : ℚ) + 3 - k) * F (n + 3) k := by linarith
    field_simp [hd3]; linarith
  have hF1 : F (n + 1) k =
      ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) / (((n : ℚ) + 3 + k) * ((n : ℚ) + 2 + k)) * F (n + 3) k := by
    have h := F_shift_n (n + 1) k
    push_cast at h
    have h' : ((n : ℚ) + 2 + k) * F (n + 1) k = ((n : ℚ) + 2 - k) * F (n + 2) k := by linarith
    rw [hF2] at h'
    field_simp [hd2, hd3] at h' ⊢
    linarith
  have hF0 : F n k =
      ((n : ℚ) + 3 - k) * ((n : ℚ) + 2 - k) * ((n : ℚ) + 1 - k) /
        (((n : ℚ) + 3 + k) * ((n : ℚ) + 2 + k) * ((n : ℚ) + 1 + k)) * F (n + 3) k := by
    have h := F_shift_n n k
    rw [hF1] at h
    field_simp [hd1, hd2, hd3] at h ⊢
    linarith
  have hGk1 : Gcert n (k + 1) =
      (4 * (n : ℚ) + 8) * ((n : ℚ) + 3 - k) * (2 * (k : ℚ) - 1) /
        (((n : ℚ) + 3 + k) * ((n : ℚ) + 2 + k)) * F (n + 3) k := by
    unfold Gcert
    have hfk := F_shift_k (n + 3) k
    push_cast at hfk ⊢
    have hfk' : ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) * F (n + 3) (k + 1) =
        ((n : ℚ) + 3 - k) * ((n : ℚ) + 4 + k) * (2 * (k : ℚ) - 1) * F (n + 3) k := by
      linarith
    have hden4 : (n : ℚ) + 3 + ((k : ℚ) + 1) = (n : ℚ) + 4 + (k : ℚ) := by ring
    have hden3 : (n : ℚ) + 2 + ((k : ℚ) + 1) = (n : ℚ) + 3 + (k : ℚ) := by ring
    have hden2 : (n : ℚ) + 1 + ((k : ℚ) + 1) = (n : ℚ) + 2 + (k : ℚ) := by ring
    have h2k1 : 2 * ((k : ℚ) + 1) - 1 = 2 * (k : ℚ) + 1 := by ring
    rw [hden4, hden3, hden2, h2k1]
    have hnum : (4 * (n : ℚ) + 8) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) * F (n + 3) (k + 1) =
        (4 * (n : ℚ) + 8) * ((n : ℚ) + 3 - k) * ((n : ℚ) + 4 + k) * (2 * (k : ℚ) - 1) * F (n + 3) k := by
      linear_combination (4 * (n : ℚ) + 8) * hfk'
    rw [div_mul_eq_mul_div, hnum]
    field_simp [hd2, hd3, hd4]
  rw [hF2, hF1, hF0, hGk1]
  unfold Gcert
  field_simp [hd1, hd2, hd3]
  ring

private lemma a_rec3 (n : ℕ) :
    ((n : ℚ) + 1) * a n - (7 * (n : ℚ) + 15) * a (n + 1) +
      (7 * (n : ℚ) + 13) * a (n + 2) - ((n : ℚ) + 3) * a (n + 3) = 0 := by
  rw [a_eq_sum_F_extend (n + 3) (n + 4) (by omega),
      a_eq_sum_F_extend (n + 2) (n + 4) (by omega),
      a_eq_sum_F_extend (n + 1) (n + 4) (by omega),
      a_eq_sum_F_extend n (n + 4) (by omega)]
  have hsum :
      ((n : ℚ) + 1) * (∑ k ∈ Finset.range (n + 4), F n k) -
        (7 * (n : ℚ) + 15) * (∑ k ∈ Finset.range (n + 4), F (n + 1) k) +
        (7 * (n : ℚ) + 13) * (∑ k ∈ Finset.range (n + 4), F (n + 2) k) -
        ((n : ℚ) + 3) * (∑ k ∈ Finset.range (n + 4), F (n + 3) k) =
      ∑ k ∈ Finset.range (n + 4), (Gcert n (k + 1) - Gcert n k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact zeilberger_step n k
  rw [hsum, Finset.sum_range_sub (Gcert n) (n + 4), Gcert_top, Gcert_zero, sub_self]

/-! ### Part 2: Exact Initial Values, Sandwich Bounds, and `ratio` Monotonicity -/

private lemma a_0 : a 0 = -1 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_1 : a 1 = 1 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_2 : a 2 = 7 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_3 : a 3 = 25 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_4 : a 4 = 87 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_5 : a 5 = 329 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_6 : a 6 = 1359 := by norm_num [a, Finset.sum_range_succ, Nat.choose]
private lemma a_7 : a 7 = 6001 := by norm_num [a, Finset.sum_range_succ, Nat.choose]

private noncomputable def aR (n : ℕ) : ℝ := ((a n : ℚ) : ℝ)

private lemma ratio_eq_div (n : ℕ) : ratio n = aR (n + 1) / aR n := rfl

private lemma aR_rec3 (n : ℕ) :
    ((n : ℝ) + 3) * aR (n + 3) =
      (7 * (n : ℝ) + 13) * aR (n + 2) - (7 * (n : ℝ) + 15) * aR (n + 1) +
        ((n : ℝ) + 1) * aR n := by
  have h := congrArg (Rat.cast (K := ℝ)) (a_rec3 n)
  push_cast at h
  dsimp only [aR]
  linarith

private lemma ratio_rec {n : ℕ} (ha0 : aR n ≠ 0) (ha1 : aR (n + 1) ≠ 0) (ha2 : aR (n + 2) ≠ 0) :
    ratio (n + 2) =
      ((7 * (n : ℝ) + 13) - (7 * (n : ℝ) + 15) / ratio (n + 1) +
        ((n : ℝ) + 1) / (ratio (n + 1) * ratio n)) / ((n : ℝ) + 3) := by
  have hrec := aR_rec3 n
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  simp only [ratio_eq_div]
  have _ := ha0
  field_simp [ha1, ha2, hn3]
  linarith

private noncomputable def L : ℝ := 3 + 2 * Real.sqrt 2

private lemma sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma sqrt2_gt : (1.414 : ℝ) < Real.sqrt 2 := by
  have h : (1.414 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [sqrt2_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma sqrt2_lt : Real.sqrt 2 < (1.4143 : ℝ) := by
  have h : (Real.sqrt 2) ^ 2 < (1.4143 : ℝ) ^ 2 := by rw [sqrt2_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma L_pos : 0 < L := by dsimp [L]; positivity

private lemma L_inv : L⁻¹ = 3 - 2 * Real.sqrt 2 := by
  have h : L * (3 - 2 * Real.sqrt 2) = 1 := by
    dsimp [L]; nlinarith [sqrt2_sq]
  exact inv_eq_of_mul_eq_one_right h

private noncomputable def lo (n : ℕ) : ℝ :=
  L * (2 * (n : ℝ) - 3) / (2 * (n : ℝ))

private noncomputable def hi (n : ℕ) : ℝ :=
  L * (4 * (n : ℝ) - 3) / (4 * (n : ℝ) + 3)

private lemma lo_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lo n := by
  dsimp [lo]
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (0 : ℝ) < 2 * (n : ℝ) - 3 := by linarith
  have hL := L_pos
  positivity

private lemma hi_pos {n : ℕ} (hn : 1 ≤ n) : 0 < hi n := by
  dsimp [hi]
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2 : (0 : ℝ) < 4 * (n : ℝ) - 3 := by linarith
  have hL := L_pos
  positivity

private lemma lo_lt_hi {n : ℕ} (hn : 2 ≤ n) : lo n < hi n := by
  dsimp [lo, hi]
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL := L_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma hi_lt_lo_succ {n : ℕ} (hn : 3 ≤ n) : hi n < lo (n + 1) := by
  dsimp [lo, hi]
  have h1 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL := L_pos
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma step_lo_ineq (n : ℕ) (hn : 4 ≤ n) :
    lo (n + 2) <
      ((7 * (n : ℝ) + 13) - (7 * (n : ℝ) + 15) / lo (n + 1) +
        ((n : ℝ) + 1) / (lo (n + 1) * hi n)) / ((n : ℝ) + 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := sqrt2_sq
  have hs_lo : (1.414 : ℝ) < s := sqrt2_gt
  have hs_hi : s < (1.4143 : ℝ) := sqrt2_lt
  have hLinv : L⁻¹ = 3 - 2 * s := L_inv
  have hcast : ((4 + m : ℕ) : ℝ) = 4 + (m : ℝ) := by push_cast; ring
  have hd1 : (0 : ℝ) < 2 * (4 + (m : ℝ)) + 4 := by positivity
  have hd2 : (0 : ℝ) < 2 * (4 + (m : ℝ)) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd3 : (0 : ℝ) < 4 * (4 + (m : ℝ)) - 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd4 : (0 : ℝ) < (4 + (m : ℝ)) + 3 := by positivity
  have hlo1 : (lo (4 + m + 1))⁻¹ = (3 - 2 * s) * (10 + 2 * (m : ℝ)) / (7 + 2 * (m : ℝ)) := by
    dsimp [lo]; push_cast
    rw [inv_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ L, hLinv]
    have h1 : (2 * (4 + (m : ℝ) + 1) - 3) = 7 + 2 * (m : ℝ) := by ring
    rw [h1]; ring
  have hhi0 : (hi (4 + m))⁻¹ = (3 - 2 * s) * (19 + 4 * (m : ℝ)) / (13 + 4 * (m : ℝ)) := by
    dsimp [hi]; push_cast
    rw [inv_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ L, hLinv]
    have h1 : (4 * (4 + (m : ℝ)) - 3) = 13 + 4 * (m : ℝ) := by ring
    rw [h1]; ring
  have hlo2 : lo (4 + m + 2) = (3 + 2 * s) * (9 + 2 * (m : ℝ)) / (12 + 2 * (m : ℝ)) := by
    dsimp [lo, L, s]; push_cast
    have h1 : (2 * (4 + (m : ℝ) + 2)) = 12 + 2 * (m : ℝ) := by ring
    rw [h1]; ring
  rw [div_eq_mul_inv (7 * ((4 + m : ℕ) : ℝ) + 15), hlo1,
      div_eq_mul_inv (((4 + m : ℕ) : ℝ) + 1), mul_inv, hlo1, hhi0, hlo2]
  simp_rw [hcast]
  rw [lt_div_iff₀ hd4, ← sub_pos]
  have hpoly :
      (7 * (4 + (m : ℝ)) + 13) -
        (7 * (4 + (m : ℝ)) + 15) * ((3 - 2 * s) * (10 + 2 * (m : ℝ)) / (7 + 2 * (m : ℝ))) +
        ((4 + (m : ℝ)) + 1) * (((3 - 2 * s) * (10 + 2 * (m : ℝ)) / (7 + 2 * (m : ℝ))) *
          ((3 - 2 * s) * (19 + 4 * (m : ℝ)) / (13 + 4 * (m : ℝ)))) -
        (3 + 2 * s) * (9 + 2 * (m : ℝ)) / (12 + 2 * (m : ℝ)) * ((4 + (m : ℝ)) + 3) =
      ((20133 - 14106 * s) + (7341 - 4998 * s) * (m : ℝ) + (678 - 432 * s) * (m : ℝ) ^ 2) /
        ((12 + 2 * (m : ℝ)) * (7 + 2 * (m : ℝ)) * (13 + 4 * (m : ℝ))) := by
    field_simp
    linear_combination ((4 + (m : ℝ)) + 1) * (12 + 2 * (m : ℝ)) *
      (10 + 2 * (m : ℝ)) * (19 + 4 * (m : ℝ)) * 4 * hs2
  rw [hpoly]
  have hnum : 0 < (20133 - 14106 * s) + (7341 - 4998 * s) * (m : ℝ) + (678 - 432 * s) * (m : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc0 : 0 < 20133 - 14106 * s := by nlinarith
    have hc1 : 0 < 7341 - 4998 * s := by nlinarith
    have hc2 : 0 < 678 - 432 * s := by nlinarith
    nlinarith [sq_nonneg (m : ℝ)]
  positivity

private lemma step_hi_ineq (n : ℕ) (hn : 4 ≤ n) :
    ((7 * (n : ℝ) + 13) - (7 * (n : ℝ) + 15) / hi (n + 1) +
      ((n : ℝ) + 1) / (hi (n + 1) * lo n)) / ((n : ℝ) + 3) < hi (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  set s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := sqrt2_sq
  have hs_lo : (1.414 : ℝ) < s := sqrt2_gt
  have hs_hi : s < (1.4143 : ℝ) := sqrt2_lt
  have hLinv : L⁻¹ = 3 - 2 * s := L_inv
  have hcast : ((4 + m : ℕ) : ℝ) = 4 + (m : ℝ) := by push_cast; ring
  have hd4 : (0 : ℝ) < (4 + (m : ℝ)) + 3 := by positivity
  have hhi1 : (hi (4 + m + 1))⁻¹ = (3 - 2 * s) * (23 + 4 * (m : ℝ)) / (17 + 4 * (m : ℝ)) := by
    dsimp [hi]; push_cast
    rw [inv_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ L, hLinv]
    have h1 : (4 * (4 + (m : ℝ) + 1) - 3) = 17 + 4 * (m : ℝ) := by ring
    rw [h1]; ring
  have hlo0 : (lo (4 + m))⁻¹ = (3 - 2 * s) * (8 + 2 * (m : ℝ)) / (5 + 2 * (m : ℝ)) := by
    dsimp [lo]; push_cast
    rw [inv_div, div_mul_eq_div_div_swap, div_eq_mul_inv _ L, hLinv]
    have h1 : (2 * (4 + (m : ℝ)) - 3) = 5 + 2 * (m : ℝ) := by ring
    rw [h1]; ring
  have hhi2 : hi (4 + m + 2) = (3 + 2 * s) * (21 + 4 * (m : ℝ)) / (27 + 4 * (m : ℝ)) := by
    dsimp [hi, L, s]; push_cast
    have h1 : (4 * (4 + (m : ℝ) + 2) + 3) = 27 + 4 * (m : ℝ) := by ring
    rw [h1]; ring
  rw [div_eq_mul_inv (7 * ((4 + m : ℕ) : ℝ) + 15), hhi1,
      div_eq_mul_inv (((4 + m : ℕ) : ℝ) + 1), mul_inv, hhi1, hlo0, hhi2]
  simp_rw [hcast]
  rw [div_lt_iff₀ hd4, ← sub_pos]
  have hpoly :
      (3 + 2 * s) * (21 + 4 * (m : ℝ)) / (27 + 4 * (m : ℝ)) * ((4 + (m : ℝ)) + 3) -
        ((7 * (4 + (m : ℝ)) + 13) -
          (7 * (4 + (m : ℝ)) + 15) * ((3 - 2 * s) * (23 + 4 * (m : ℝ)) / (17 + 4 * (m : ℝ))) +
          ((4 + (m : ℝ)) + 1) * (((3 - 2 * s) * (23 + 4 * (m : ℝ)) / (17 + 4 * (m : ℝ))) *
            ((3 - 2 * s) * (8 + 2 * (m : ℝ)) / (5 + 2 * (m : ℝ))))) =
      ((56040 * s - 78345) + (18060 * s - 25077) * (m : ℝ) + (1440 * s - 2004) * (m : ℝ) ^ 2) /
        ((27 + 4 * (m : ℝ)) * (17 + 4 * (m : ℝ)) * (5 + 2 * (m : ℝ))) := by
    field_simp
    linear_combination -(((4 + (m : ℝ)) + 1) * (27 + 4 * (m : ℝ)) *
      (23 + 4 * (m : ℝ)) * (8 + 2 * (m : ℝ)) * 4 * hs2)
  rw [hpoly]
  have hnum : 0 < (56040 * s - 78345) + (18060 * s - 25077) * (m : ℝ) + (1440 * s - 2004) * (m : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hc0 : 0 < 56040 * s - 78345 := by nlinarith
    have hc1 : 0 < 18060 * s - 25077 := by nlinarith
    have hc2 : 0 < 1440 * s - 2004 := by nlinarith
    nlinarith [sq_nonneg (m : ℝ)]
  positivity

private lemma sandwich_and_pos (n : ℕ) (hn : 4 ≤ n) :
    0 < aR n ∧ 0 < aR (n + 1) ∧ 0 < aR (n + 2) ∧
      lo n < ratio n ∧ ratio n < hi n ∧
      lo (n + 1) < ratio (n + 1) ∧ ratio (n + 1) < hi (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    have ha4 : aR 4 = 87 := by simp [aR, a_4]
    have ha5 : aR 5 = 329 := by simp [aR, a_5]
    have ha6 : aR 6 = 1359 := by simp [aR, a_6]
    have hs_lo := sqrt2_gt
    have hs_hi := sqrt2_lt
    simp only [Nat.add_zero]
    refine ⟨by rw [ha4]; norm_num, by rw [ha5]; norm_num, by rw [ha6]; norm_num, ?_, ?_, ?_, ?_⟩
    · rw [ratio_eq_div, ha4, ha5]; dsimp [lo, L]; norm_num; linarith
    · rw [ratio_eq_div, ha4, ha5]; dsimp [hi, L]; norm_num; linarith
    · rw [ratio_eq_div, ha5, ha6]; dsimp [lo, L]; norm_num; linarith
    · rw [ratio_eq_div, ha5, ha6]; dsimp [hi, L]; norm_num; linarith
  | succ m ih =>
    rcases ih with ⟨ha0, ha1, ha2, hlo0, hhi0, hlo1, hhi1⟩
    set k : ℕ := 4 + m
    have hk4 : 4 ≤ k := by omega
    have hr0_pos : 0 < ratio k := lt_trans (lo_pos (by omega)) hlo0
    have hr1_pos : 0 < ratio (k + 1) := lt_trans (lo_pos (by omega)) hlo1
    have hrec := ratio_rec (ne_of_gt ha0) (ne_of_gt ha1) (ne_of_gt ha2)
    have hlo0_ge : (3 : ℝ) < lo k := by
      dsimp [lo, L]
      have hk : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hs := sqrt2_gt
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hlo1_pos : 0 < lo (k + 1) := lo_pos (by omega)
    have hhi0_pos : 0 < hi k := hi_pos (by omega)
    have hhi1_pos : 0 < hi (k + 1) := hi_pos (by omega)
    -- Lower bound: ratio (k+2) > lo (k+2)
    have hlo2 : lo (k + 2) < ratio (k + 2) := by
      have hstep := step_lo_ineq k hk4
      have hsub_pos : 0 < (7 * (k : ℝ) + 15) - ((k : ℝ) + 1) / hi k := by
        have h1 : ((k : ℝ) + 1) / hi k < (k : ℝ) + 1 := by
          rw [div_lt_iff₀ hhi0_pos]
          have hhi_gt : (1 : ℝ) < hi k := lt_trans (by norm_num) (lt_trans hlo0_ge (lo_lt_hi (by omega)))
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmono1 : ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / lo (k + 1) +
            ((k : ℝ) + 1) / (lo (k + 1) * hi k)) / ((k : ℝ) + 3) <
          ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
            ((k : ℝ) + 1) / (ratio (k + 1) * hi k)) / ((k : ℝ) + 3) := by
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have hdiff : ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
              ((k : ℝ) + 1) / (ratio (k + 1) * hi k)) -
            ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / lo (k + 1) +
              ((k : ℝ) + 1) / (lo (k + 1) * hi k)) =
            ((7 * (k : ℝ) + 15) - ((k : ℝ) + 1) / hi k) * (1 / lo (k + 1) - 1 / ratio (k + 1)) := by
          field_simp [ne_of_gt hr1_pos, ne_of_gt hlo1_pos, ne_of_gt hhi0_pos]; ring
        have hinv_lt : 1 / ratio (k + 1) < 1 / lo (k + 1) :=
          one_div_lt_one_div_of_lt hlo1_pos hlo1
        linarith [mul_pos hsub_pos (sub_pos.mpr hinv_lt)]
      have hmono2 : ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
            ((k : ℝ) + 1) / (ratio (k + 1) * hi k)) / ((k : ℝ) + 3) <
          ratio (k + 2) := by
        rw [hrec]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have h1 : ((k : ℝ) + 1) / (ratio (k + 1) * hi k) <
            ((k : ℝ) + 1) / (ratio (k + 1) * ratio k) :=
          div_lt_div_of_pos_left (by positivity) (mul_pos hr1_pos hr0_pos)
            (mul_lt_mul_of_pos_left hhi0 hr1_pos)
        linarith
      exact lt_trans hstep (lt_trans hmono1 hmono2)
    -- Upper bound: ratio (k+2) < hi (k+2)
    have hhi2 : ratio (k + 2) < hi (k + 2) := by
      have hstep := step_hi_ineq k hk4
      have hsub_pos : 0 < (7 * (k : ℝ) + 15) - ((k : ℝ) + 1) / lo k := by
        have h1 : ((k : ℝ) + 1) / lo k < (k : ℝ) + 1 := by
          rw [div_lt_iff₀ (lo_pos (by omega))]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmono1 : ratio (k + 2) <
          ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
            ((k : ℝ) + 1) / (ratio (k + 1) * lo k)) / ((k : ℝ) + 3) := by
        rw [hrec]
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have h1 : ((k : ℝ) + 1) / (ratio (k + 1) * ratio k) <
            ((k : ℝ) + 1) / (ratio (k + 1) * lo k) :=
          div_lt_div_of_pos_left (by positivity) (mul_pos hr1_pos (lo_pos (by omega)))
            (mul_lt_mul_of_pos_left hlo0 hr1_pos)
        linarith
      have hmono2 : ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
            ((k : ℝ) + 1) / (ratio (k + 1) * lo k)) / ((k : ℝ) + 3) <
          ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / hi (k + 1) +
            ((k : ℝ) + 1) / (hi (k + 1) * lo k)) / ((k : ℝ) + 3) := by
        refine div_lt_div_of_pos_right ?_ (by positivity)
        have hdiff : ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / hi (k + 1) +
              ((k : ℝ) + 1) / (hi (k + 1) * lo k)) -
            ((7 * (k : ℝ) + 13) - (7 * (k : ℝ) + 15) / ratio (k + 1) +
              ((k : ℝ) + 1) / (ratio (k + 1) * lo k)) =
            ((7 * (k : ℝ) + 15) - ((k : ℝ) + 1) / lo k) * (1 / ratio (k + 1) - 1 / hi (k + 1)) := by
          have hlo0_pos : 0 < lo k := lo_pos (by omega)
          field_simp [ne_of_gt hr1_pos, ne_of_gt hhi1_pos, ne_of_gt hlo0_pos]; ring
        have hinv_lt : 1 / hi (k + 1) < 1 / ratio (k + 1) :=
          one_div_lt_one_div_of_lt hr1_pos hhi1
        linarith [mul_pos hsub_pos (sub_pos.mpr hinv_lt)]
      exact lt_trans (lt_trans hmono1 hmono2) hstep
    have ha3 : 0 < aR (k + 3) := by
      have hr2_pos : 0 < ratio (k + 2) := lt_trans (lo_pos (by omega)) hlo2
      have hmul : aR (k + 3) = ratio (k + 2) * aR (k + 2) := by
        rw [ratio_eq_div, div_mul_cancel₀ _ (ne_of_gt ha2)]
      rw [hmul]; exact mul_pos hr2_pos ha2
    have h1 : 4 + (m + 1) = k + 1 := by omega
    rw [h1]
    exact ⟨ha1, ha2, ha3, hlo1, hhi1, hlo2, hhi2⟩

private lemma aR_pos (n : ℕ) (hn : 1 ≤ n) : 0 < aR n := by
  by_cases h4 : 4 ≤ n
  · exact (sandwich_and_pos n h4).1
  · interval_cases n
    · simp [aR, a_1]
    · simp [aR, a_2]
    · simp [aR, a_3]

private lemma ratio_strict_inc (n : ℕ) (hn : 3 ≤ n) : ratio n < ratio (n + 1) := by
  by_cases h4 : 4 ≤ n
  · rcases sandwich_and_pos n h4 with ⟨_, _, _, _, hhi0, hlo1, _⟩
    exact lt_trans (lt_trans hhi0 (hi_lt_lo_succ (by omega))) hlo1
  · have hn3 : n = 3 := by omega
    subst hn3
    norm_num [ratio_eq_div, aR, a_3, a_4, a_5]

private lemma tendsto_ratio : Tendsto ratio atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
  have hlo_lim : Tendsto lo atTop (𝓝 L) := by
    have h0 : Tendsto (fun n : ℕ => (3 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h1 : Tendsto (fun n : ℕ => L * (1 - 3 / (2 * (n : ℝ)))) atTop (𝓝 L) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul L
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp [lo]; field_simp [hn0]
  have hhi_lim : Tendsto hi atTop (𝓝 L) := by
    have h0 : Tendsto (fun n : ℕ => (6 : ℝ) / (4 * (n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => L * (1 - 6 / (4 * (n : ℝ) + 3))) atTop (𝓝 L) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul L
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hden : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
    dsimp [hi]; field_simp [hden]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact le_of_lt (sandwich_and_pos n hn).2.2.2.1
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact le_of_lt (sandwich_and_pos n hn).2.2.2.2.1

/-! ### Part 3: Strict Decrease of `rootRatio` for `n ≥ 5` -/

private lemma rootRatio_lt_iff {n : ℕ} (hn : 1 ≤ n) :
    rootRatio (n + 1) < rootRatio n ↔
      (n : ℝ) * ((n : ℝ) + 1) / 2 * Real.log (ratio (n + 1) / ratio n) <
        ((n : ℝ) + 1) * Real.log (ratio n) - Real.log (aR (n + 1)) := by
  have ha0 := aR_pos n hn
  have ha1 := aR_pos (n + 1) (by omega)
  have ha2 := aR_pos (n + 2) (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hrr0 : 0 < rootRatio n := by
    dsimp [rootRatio]; exact div_pos (Real.rpow_pos_of_pos ha1 _) (Real.rpow_pos_of_pos ha0 _)
  have hrr1 : 0 < rootRatio (n + 1) := by
    dsimp [rootRatio]; exact div_pos (Real.rpow_pos_of_pos ha2 _) (Real.rpow_pos_of_pos ha1 _)
  rw [← Real.log_lt_log_iff hrr1 hrr0]
  have hlog_rr : ∀ k : ℕ, 1 ≤ k →
      Real.log (rootRatio k) =
        Real.log (aR (k + 1)) / ((k : ℝ) + 1) - Real.log (aR k) / (k : ℝ) := by
    intro k hk
    have hka := aR_pos k hk
    have hka1 := aR_pos (k + 1) (by omega)
    change Real.log (aR (k + 1) ^ ((1 : ℝ) / ((k : ℝ) + 1)) / aR k ^ ((1 : ℝ) / (k : ℝ))) = _
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hka1 _))
          (ne_of_gt (Real.rpow_pos_of_pos hka _)),
        Real.log_rpow hka1, Real.log_rpow hka]
    ring
  rw [hlog_rr (n + 1) (by omega), hlog_rr n hn]
  have hlog_r0 : Real.log (ratio n) = Real.log (aR (n + 1)) - Real.log (aR n) := by
    rw [ratio_eq_div, Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  have hlog_r1 : Real.log (ratio (n + 1)) = Real.log (aR (n + 2)) - Real.log (aR (n + 1)) := by
    rw [ratio_eq_div, Real.log_div (ne_of_gt ha2) (ne_of_gt ha1)]
  have hr0_pos : 0 < ratio n := div_pos ha1 ha0
  have hr1_pos : 0 < ratio (n + 1) := div_pos ha2 ha1
  rw [Real.log_div (ne_of_gt hr1_pos) (ne_of_gt hr0_pos), hlog_r0, hlog_r1]
  push_cast
  have hdiff :
      (((n : ℝ) + 1) * (Real.log (aR (n + 1)) - Real.log (aR n)) - Real.log (aR (n + 1))) -
        (n : ℝ) * ((n : ℝ) + 1) / 2 *
          ((Real.log (aR (n + 2)) - Real.log (aR (n + 1))) -
            (Real.log (aR (n + 1)) - Real.log (aR n))) =
      ((n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) *
        ((Real.log (aR (n + 1)) / ((n : ℝ) + 1) - Real.log (aR n) / (n : ℝ)) -
          (Real.log (aR (n + 2)) / ((n : ℝ) + 1 + 1) - Real.log (aR (n + 1)) / ((n : ℝ) + 1))) := by
    have hn2' : (n : ℝ) + 1 + 1 ≠ 0 := by linarith
    field_simp [ne_of_gt hn0, ne_of_gt hn1, hn2']; ring
  have hfac : 0 < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by positivity
  constructor <;> intro h <;> nlinarith

private lemma rootRatio_lt_of_pow {n : ℕ} (hn : 1 ≤ n)
    (hpow : aR (n + 2) ^ (n * (n + 1)) * aR n ^ ((n + 1) * (n + 2)) <
      aR (n + 1) ^ (2 * n * (n + 2))) :
    rootRatio (n + 1) < rootRatio n := by
  have ha0 := aR_pos n hn
  have ha1 := aR_pos (n + 1) (by omega)
  have ha2 := aR_pos (n + 2) (by omega)
  have h1 : 0 < aR (n + 2) ^ (n * (n + 1)) * aR n ^ ((n + 1) * (n + 2)) := by positivity
  have hlog := Real.log_lt_log h1 hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [rootRatio_lt_iff hn]
  have hlog_r0 : Real.log (ratio n) = Real.log (aR (n + 1)) - Real.log (aR n) := by
    rw [ratio_eq_div, Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  have hlog_r1 : Real.log (ratio (n + 1)) = Real.log (aR (n + 2)) - Real.log (aR (n + 1)) := by
    rw [ratio_eq_div, Real.log_div (ne_of_gt ha2) (ne_of_gt ha1)]
  have hr0_pos : 0 < ratio n := div_pos ha1 ha0
  have hr1_pos : 0 < ratio (n + 1) := div_pos ha2 ha1
  rw [Real.log_div (ne_of_gt hr1_pos) (ne_of_gt hr0_pos), hlog_r0, hlog_r1]
  push_cast at hlog ⊢
  nlinarith

private lemma D_gt_eight_fifths (n : ℕ) (hn : 6 ≤ n) :
    (8 : ℝ) / 5 < ((n : ℝ) + 1) * Real.log (ratio n) - Real.log (aR (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    have h5 : aR 6 = 1359 := by simp [aR, a_6]
    have h6 : aR 7 = 6001 := by simp [aR, a_7]
    have hr6 : ratio 6 = 6001 / 1359 := by rw [ratio_eq_div, h5, h6]
    have hexp : Real.exp (8 / 5 : ℝ) < 5 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he8 : Real.exp (8 : ℝ) < 5 ^ 5 := by
        have h1 : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        have hpow : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 :=
          pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        linarith [show (2.72 : ℝ) ^ 8 < (5 : ℝ) ^ 5 by norm_num]
      have h5pow : (Real.exp (8 / 5 : ℝ)) ^ 5 = Real.exp (8 : ℝ) := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hle
      push Not at hle
      have hpow5 : (5 : ℝ) ^ 5 ≤ (Real.exp (8 / 5 : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hle 5
      linarith
    have hrat : (5 : ℝ) < ratio 6 ^ 7 / aR 7 := by
      rw [hr6, h6]; norm_num
    have hlt : Real.exp (8 / 5 : ℝ) < ratio 6 ^ 7 / aR 7 := lt_trans hexp hrat
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, Real.log_div (by rw [hr6]; positivity) (by rw [h6]; positivity),
        Real.log_pow] at hlog
    simp only [Nat.add_zero]
    push_cast at hlog ⊢
    linarith
  | succ m ih =>
    have ha1 : 0 < aR (6 + m + 1) := aR_pos _ (by omega)
    have ha2 : 0 < aR (6 + m + 2) := aR_pos _ (by omega)
    have hr0 : 0 < ratio (6 + m) := div_pos ha1 (aR_pos _ (by omega))
    have hr1 : 0 < ratio (6 + m + 1) := div_pos ha2 ha1
    have hinc : ratio (6 + m) < ratio (6 + m + 1) := ratio_strict_inc (6 + m) (by omega)
    have hlog_inc : Real.log (ratio (6 + m)) < Real.log (ratio (6 + m + 1)) :=
      Real.log_lt_log hr0 hinc
    have hstep : Real.log (aR (6 + m + 2)) =
        Real.log (aR (6 + m + 1)) + Real.log (ratio (6 + m + 1)) := by
      rw [ratio_eq_div, Real.log_div (ne_of_gt ha2) (ne_of_gt ha1)]; ring
    have heq : 6 + (m + 1) = 6 + m + 1 := by omega
    rw [heq, hstep]
    push_cast at ih ⊢
    nlinarith

private lemma rootRatio_strict_dec (n : ℕ) (hn : 5 ≤ n) :
    rootRatio (n + 1) < rootRatio n := by
  by_cases h6 : 6 ≤ n
  · rw [rootRatio_lt_iff (by omega)]
    have hD := D_gt_eight_fifths n h6
    rcases sandwich_and_pos n (by omega) with ⟨_, _, _, hlo0, _, _, hhi1⟩
    have hlo0_pos : 0 < lo n := lo_pos (by omega)
    have hr0_pos : 0 < ratio n := lt_trans hlo0_pos hlo0
    have hr1_pos : 0 < ratio (n + 1) := div_pos (aR_pos (n + 2) (by omega)) (aR_pos (n + 1) (by omega))
    have hquot_lt : ratio (n + 1) / ratio n < hi (n + 1) / lo n := by
      calc ratio (n + 1) / ratio n
          < hi (n + 1) / ratio n := div_lt_div_of_pos_right hhi1 hr0_pos
        _ < hi (n + 1) / lo n := div_lt_div_of_pos_left (hi_pos (by omega)) hlo0_pos hlo0
    have hhi_lo : hi (n + 1) / lo n - 1 = 21 / ((4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3)) := by
      dsimp [hi, lo]
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
      have hL := ne_of_gt L_pos
      have hd1 : 4 * (n : ℝ) + 7 ≠ 0 := by positivity
      have hd2 : 2 * (n : ℝ) - 3 ≠ 0 := by linarith
      have hd3 : 2 * (n : ℝ) ≠ 0 := by positivity
      have hnum : (4 * (((n + 1 : ℕ) : ℝ)) - 3) = 4 * (n : ℝ) + 1 := by push_cast; ring
      have hden : (4 * (((n + 1 : ℕ) : ℝ)) + 3) = 4 * (n : ℝ) + 7 := by push_cast; ring
      rw [hnum, hden]
      have hq : (L * (4 * (n : ℝ) + 1) / (4 * (n : ℝ) + 7)) / (L * (2 * (n : ℝ) - 3) / (2 * (n : ℝ))) =
          ((4 * (n : ℝ) + 1) * (2 * (n : ℝ))) / ((4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3)) := by
        rw [div_div_div_eq]
        field_simp [hL, hd1, hd2, hd3]
      rw [hq, div_sub_one (mul_ne_zero hd1 hd2)]
      congr 1; ring
    have hlog_le : Real.log (ratio (n + 1) / ratio n) ≤ ratio (n + 1) / ratio n - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hr1_pos hr0_pos)
    have hub_lt : (n : ℝ) * ((n : ℝ) + 1) / 2 * (21 / ((4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3))) < 8 / 5 := by
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
      have hd : 0 < (4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3) := by nlinarith
      rw [show (n : ℝ) * ((n : ℝ) + 1) / 2 * (21 / ((4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3))) =
          (21 * (n : ℝ) * ((n : ℝ) + 1)) / (2 * ((4 * (n : ℝ) + 7) * (2 * (n : ℝ) - 3))) by
            field_simp [ne_of_gt hd],
          div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      nlinarith
    have hcoeff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by positivity
    have h1 : (n : ℝ) * ((n : ℝ) + 1) / 2 * Real.log (ratio (n + 1) / ratio n) ≤
        (n : ℝ) * ((n : ℝ) + 1) / 2 * (hi (n + 1) / lo n - 1) :=
      mul_le_mul_of_nonneg_left (le_trans hlog_le (by linarith)) hcoeff_nn
    rw [hhi_lo] at h1
    linarith
  · have hn5 : n = 5 := by omega
    subst hn5
    exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_5, a_6, a_7]; norm_num)

/-! ### Part 4: Limit `Tendsto rootRatio atTop (𝓝 1)` -/

private lemma aR_bounds (n : ℕ) (hn : 4 ≤ n) :
    (87 * 6 / L ^ 4) * (L ^ n / ((n : ℝ) ^ 2)) ≤ aR n ∧
      aR n ≤ (87 / L ^ 4) * L ^ n := by
  have hstrong : ∀ m : ℕ,
      (87 * 6 / L ^ 4) * (L ^ (4 + m) / (((4 + m : ℕ) : ℝ) - 2) / (((4 + m : ℕ) : ℝ) - 1)) ≤
        aR (4 + m) ∧
      aR (4 + m) ≤ (87 / L ^ 4) * L ^ (4 + m) := by
    intro m
    induction m with
    | zero =>
      have h4 : aR 4 = 87 := by simp [aR, a_4]
      have hL0 : L ≠ 0 := ne_of_gt L_pos
      have hL4 : L ^ 4 ≠ 0 := pow_ne_zero 4 hL0
      rw [h4]; simp only [Nat.add_zero]
      constructor <;> (field_simp [hL4, hL0]; norm_num)
    | succ m ih =>
      rcases ih with ⟨hlo, hhi⟩
      rcases sandwich_and_pos (4 + m) (by omega) with ⟨ha, _, _, hlo0, hhi0, _, _⟩
      have ha_eq : aR (4 + (m + 1)) = ratio (4 + m) * aR (4 + m) := by
        rw [show 4 + (m + 1) = (4 + m) + 1 by omega, ratio_eq_div]
        exact (div_mul_cancel₀ _ (ne_of_gt ha)).symm
      rw [ha_eq]
      have hLpos := L_pos
      have hk4 : (4 : ℝ) ≤ ((4 + m : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 4 + m by omega)
      have hlo_ge : L * (((4 + m : ℕ) : ℝ) - 2) / ((4 + m : ℕ) : ℝ) ≤ ratio (4 + m) := by
        refine le_trans ?_ (le_of_lt hlo0)
        dsimp [lo]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hhi_le : ratio (4 + m) ≤ L := by
        refine le_trans (le_of_lt hhi0) ?_
        dsimp [hi]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      constructor
      · have h1 : (L * (((4 + m : ℕ) : ℝ) - 2) / ((4 + m : ℕ) : ℝ)) *
            ((87 * 6 / L ^ 4) *
              (L ^ (4 + m) / (((4 + m : ℕ) : ℝ) - 2) / (((4 + m : ℕ) : ℝ) - 1))) ≤
            ratio (4 + m) * aR (4 + m) :=
          mul_le_mul hlo_ge hlo (by
            have : (0 : ℝ) < ((4 + m : ℕ) : ℝ) - 2 := by linarith
            have : (0 : ℝ) < ((4 + m : ℕ) : ℝ) - 1 := by linarith
            positivity) (le_of_lt (lt_trans (lo_pos (by omega)) hlo0))
        have htel : (L * (((4 + m : ℕ) : ℝ) - 2) / ((4 + m : ℕ) : ℝ)) *
            ((87 * 6 / L ^ 4) *
              (L ^ (4 + m) / (((4 + m : ℕ) : ℝ) - 2) / (((4 + m : ℕ) : ℝ) - 1))) =
            (87 * 6 / L ^ 4) *
              (L ^ (4 + (m + 1)) / (((4 + (m + 1) : ℕ) : ℝ) - 2) / (((4 + (m + 1) : ℕ) : ℝ) - 1)) := by
          have hn1 : ((4 + m : ℕ) : ℝ) - 2 ≠ 0 := by linarith
          have hn2 : ((4 + m : ℕ) : ℝ) - 1 ≠ 0 := by linarith
          have hn3 : ((4 + m : ℕ) : ℝ) ≠ 0 := by positivity
          have heq1 : ((4 + (m + 1) : ℕ) : ℝ) - 2 = ((4 + m : ℕ) : ℝ) - 1 := by push_cast; ring
          have heq2 : ((4 + (m + 1) : ℕ) : ℝ) - 1 = ((4 + m : ℕ) : ℝ) := by push_cast; ring
          rw [heq1, heq2, show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ]
          field_simp [hn1, hn2, hn3, ne_of_gt hLpos]; ring
        linarith
      · calc ratio (4 + m) * aR (4 + m)
            ≤ L * ((87 / L ^ 4) * L ^ (4 + m)) :=
              mul_le_mul hhi_le hhi (le_of_lt ha) (le_of_lt hLpos)
          _ = (87 / L ^ 4) * L ^ (4 + (m + 1)) := by
              rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases hstrong m with ⟨hlo, hhi⟩
  refine ⟨le_trans ?_ hlo, hhi⟩
  have h1 : (0 : ℝ) < ((4 + m : ℕ) : ℝ) - 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (0 : ℝ) < ((4 + m : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (0 : ℝ) < ((4 + m : ℕ) : ℝ) := by positivity
  have hLpos := L_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := ((Real.continuousAt_const_rpow (ne_of_gt hc)).tendsto).comp h0
  simpa [Function.comp_def, Real.rpow_zero] using h1

private lemma tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ => ((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using h
    exact h'.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hpos]
  ring_nf

private lemma tendsto_nth_root :
    Tendsto (fun n : ℕ => aR n ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 L) := by
  set c₁ : ℝ := 87 * 6 / L ^ 4
  set c₂ : ℝ := 87 / L ^ 4
  have hLpos := L_pos
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hlo : Tendsto (fun n : ℕ => c₁ ^ ((1 : ℝ) / (n : ℝ)) *
      L / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 L) := by
    have h := ((tendsto_const_rpow_inv hc₁).mul_const L).div
      (tendsto_nat_rpow_inv.pow 2) (by norm_num)
    have h' : Tendsto (fun n : ℕ => c₁ ^ ((1 : ℝ) / (n : ℝ)) * L /
        (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 (1 * L / 1 ^ 2)) :=
      h.congr fun n => Pi.div_apply _ _ n
    simpa only [one_mul, one_pow, div_one] using h'
  have hhi : Tendsto (fun n : ℕ => c₂ ^ ((1 : ℝ) / (n : ℝ)) * L) atTop (𝓝 L) := by
    simpa using (tendsto_const_rpow_inv hc₂).mul_const L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hb := (aR_bounds n hn).1
    have hpow := Real.rpow_le_rpow (by positivity) hb hinv
    have hLn : (L ^ n) ^ ((1 : ℝ) / (n : ℝ)) = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos),
          mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one]
    have hn2 : ((n : ℝ) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) = ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (le_of_lt hpos), ← Real.rpow_mul (le_of_lt hpos), mul_comm]
    have hdiv : (L ^ n / (n : ℝ) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
        L / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.div_rpow (by positivity) (by positivity), hLn, hn2]
    have h1 : (c₁ * (L ^ n / (n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)) =
        c₁ ^ ((1 : ℝ) / (n : ℝ)) * L / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.mul_rpow (le_of_lt hc₁) (by positivity), hdiv]; ring
    rw [← h1]; exact hpow
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hb := (aR_bounds n hn).2
    have hpow := Real.rpow_le_rpow (le_of_lt (aR_pos n (by omega))) hb hinv
    have h1 : (c₂ * L ^ n) ^ ((1 : ℝ) / (n : ℝ)) = c₂ ^ ((1 : ℝ) / (n : ℝ)) * L := by
      rw [Real.mul_rpow (le_of_lt hc₂) (by positivity)]
      have hLn : (L ^ n) ^ ((1 : ℝ) / (n : ℝ)) = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos),
            mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one]
      rw [hLn]
    rw [← h1]; exact hpow

private lemma tendsto_rootRatio : Tendsto rootRatio atTop (𝓝 1) := by
  have hnum : Tendsto (fun n : ℕ => aR (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) := by
    have h := tendsto_nth_root.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hdiv := hnum.div tendsto_nth_root (ne_of_gt L_pos)
  rw [div_self (ne_of_gt L_pos)] at hdiv
  exact hdiv

theorem proof_main :
    (∀ n : ℕ, 3 ≤ n → ratio n < ratio (n + 1)) ∧
      Tendsto ratio atTop (𝓝 (3 + 2 * Real.sqrt 2)) ∧
      (∀ n : ℕ, 5 ≤ n → rootRatio (n + 1) < rootRatio n) ∧
      Tendsto rootRatio atTop (𝓝 1) :=
  ⟨ratio_strict_inc, tendsto_ratio, rootRatio_strict_dec, tendsto_rootRatio⟩

end OMA.S_oeis_a245769.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245769.main :=
  OMA.S_oeis_a245769.Proof.proof_main
