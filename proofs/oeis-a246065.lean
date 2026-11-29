import OMAStatements.S_oeis_a246065
import Mathlib

namespace OMA.S_oeis_a246065.Proof

open Filter Finset Topology

/-!
We prove Zhi-Wei Sun's conjecture (i) for OEIS A246065:
`a(n) = ∑_{k=0}^n C(n,k)^2 * C(2k,k) / (2k - 1)`.

1. Order-3 Zeilberger creative telescoping proves the degree-2 recurrence
   `(n+3)^2 a(n+3) - (11n^2+46n+47) a(n+2) + (19n^2+58n+63) a(n+1) - 9(n+1)^2 a(n) = 0`,
   which telescopes `L2(n+1) - L2(n) = (8n+13) * L3(n) = 0` with `L2(0) = 0`, yielding
   `(n+2)^2 (8n+5) a(n+2) - (80n^3+234n^2+214n+63) a(n+1) + 9(n+1)^2 (8n+13) a(n) = 0`.
2. Induction from `n = 5` proves the invariant sandwich `9 - 18/n < ratio n < 9 - 18/(n+2)`
   for all `n ≥ 5`, which immediately yields `ratio n < ratio (n+1)` for `n ≥ 2` and
   `Tendsto ratio atTop (𝓝 9)`.
3. For `rootRatio`: `n = 1..6` are verified by exact integer power comparison; for `n ≥ 7`,
   `D(n) := (n+1) log(ratio n) - log(a(n+1))` is strictly increasing with `D(7) > 5/2`,
   while `n(n+1)/2 * log(ratio(n+1)/ratio n) ≤ n(n+1)/2 * (ratio(n+1)/ratio n - 1) < 5/2 < D(n)`.
4. Telescoping `9 - 18/k = 9(k-2)/k` gives `c₁ / n^2 * 9^n ≤ a(n) ≤ c₂ * 9^n`,
   hence `a(n)^(1/n) → 9` and `rootRatio n → 1`.
-/

/-! ### Part 1: Zeilberger Creative Telescoping and 3-Term Recurrence -/

private def F (n k : ℕ) : ℚ :=
  ((n.choose k : ℚ)) ^ 2 * (Nat.centralBinom k : ℚ) / (2 * (k : ℚ) - 1)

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

private lemma centralBinom_succ_q (k : ℕ) :
    ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
      2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
  have hnat : (k + 1) * Nat.centralBinom (k + 1) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    have h1 := Nat.succ_mul_centralBinom_succ k
    linarith
  have hq := congrArg (Nat.cast (R := ℚ)) hnat
  push_cast at hq
  linarith

private lemma two_k_sub_one_ne_zero (k : ℕ) : (2 * (k : ℚ) - 1) ≠ 0 := by
  intro h
  have : (2 * k : ℤ) = 1 := by exact_mod_cast (show 2 * (k : ℚ) = 1 by linarith)
  omega

private lemma two_k_add_one_ne_zero (k : ℕ) : (2 * (k : ℚ) + 1) ≠ 0 := by
  positivity

private lemma F_shift_n (m k : ℕ) :
    ((m : ℚ) + 1) ^ 2 * F m k = ((m : ℚ) + 1 - (k : ℚ)) ^ 2 * F (m + 1) k := by
  unfold F
  have hc := choose_step_q m k
  have hc2 : ((m : ℚ) + 1) ^ 2 * (m.choose k : ℚ) ^ 2 =
      ((m : ℚ) + 1 - (k : ℚ)) ^ 2 * ((m + 1).choose k : ℚ) ^ 2 := by
    linear_combination (((m : ℚ) + 1) * (m.choose k : ℚ) + ((m : ℚ) + 1 - k) * ((m + 1).choose k : ℚ)) * hc
  have h2k := two_k_sub_one_ne_zero k
  field_simp [h2k]
  linear_combination (Nat.centralBinom k : ℚ) * hc2

private lemma F_shift_k (m k : ℕ) :
    ((k : ℚ) + 1) ^ 3 * F m (k + 1) =
      2 * ((m : ℚ) - (k : ℚ)) ^ 2 * (2 * (k : ℚ) - 1) * F m k := by
  have hc := choose_succ_k_q m k
  have hc2 : ((k : ℚ) + 1) ^ 2 * (m.choose (k + 1) : ℚ) ^ 2 =
      ((m : ℚ) - (k : ℚ)) ^ 2 * (m.choose k : ℚ) ^ 2 := by
    linear_combination (((k : ℚ) + 1) * (m.choose (k + 1) : ℚ) + ((m : ℚ) - k) * (m.choose k : ℚ)) * hc
  have hcb := centralBinom_succ_q k
  have h2k1 : (2 * ((k + 1 : ℕ) : ℚ) - 1) = 2 * (k : ℚ) + 1 := by push_cast; ring
  have hne1 := two_k_sub_one_ne_zero k
  have hne2 := two_k_add_one_ne_zero k
  apply mul_left_cancel₀ hne2
  have hL : (2 * (k : ℚ) + 1) * (((k : ℚ) + 1) ^ 3 * F m (k + 1)) =
      ((k : ℚ) + 1) ^ 3 * (m.choose (k + 1) : ℚ) ^ 2 * (Nat.centralBinom (k + 1) : ℚ) := by
    unfold F; rw [h2k1]; field_simp [hne2]
  have hR : (2 * (k : ℚ) + 1) * (2 * ((m : ℚ) - (k : ℚ)) ^ 2 * (2 * (k : ℚ) - 1) * F m k) =
      2 * ((m : ℚ) - (k : ℚ)) ^ 2 * (m.choose k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) *
        (2 * (k : ℚ) + 1) := by
    unfold F; field_simp [hne1]
  rw [hL, hR]
  linear_combination ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) * hc2 +
    ((m : ℚ) - (k : ℚ)) ^ 2 * (m.choose k : ℚ) ^ 2 * hcb

private def Rcert (n k : ℚ) : ℚ :=
  -(4 * n + 12) - (8 * n ^ 2 + 38 * n + 39) * k + (10 * n + 22) * k ^ 2 - 3 * k ^ 3

private def Gcert (n k : ℕ) : ℚ :=
  Rcert (n : ℚ) (k : ℚ) * (k : ℚ) ^ 3 / (((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 2) ^ 2) * F (n + 3) k

private lemma Gcert_zero (n : ℕ) : Gcert n 0 = 0 := by
  simp [Gcert]

private lemma Gcert_top (n : ℕ) : Gcert n (n + 4) = 0 := by
  simp [Gcert, F_eq_zero_of_lt (by omega : n + 3 < n + 4)]

private lemma zeilberger_step (n k : ℕ) :
    ((n : ℚ) + 3) ^ 2 * F (n + 3) k -
      (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * F (n + 2) k +
      (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * F (n + 1) k -
      9 * ((n : ℚ) + 1) ^ 2 * F n k =
    Gcert n (k + 1) - Gcert n k := by
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℚ) + 3 ≠ 0 := by positivity
  have hF2 : F (n + 2) k = ((n : ℚ) + 3 - k) ^ 2 / ((n : ℚ) + 3) ^ 2 * F (n + 3) k := by
    have h := F_shift_n (n + 2) k
    push_cast at h
    have h' : ((n : ℚ) + 3) ^ 2 * F (n + 2) k = ((n : ℚ) + 3 - k) ^ 2 * F (n + 3) k := by
      linarith
    field_simp [hn3]; linarith
  have hF1 : F (n + 1) k =
      ((n : ℚ) + 3 - k) ^ 2 * ((n : ℚ) + 2 - k) ^ 2 /
        (((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 2) ^ 2) * F (n + 3) k := by
    have h := F_shift_n (n + 1) k
    push_cast at h
    have h' : ((n : ℚ) + 2) ^ 2 * F (n + 1) k = ((n : ℚ) + 2 - k) ^ 2 * F (n + 2) k := by
      linarith
    rw [hF2] at h'
    field_simp [hn2, hn3] at h' ⊢
    linarith
  have hF0 : F n k =
      ((n : ℚ) + 3 - k) ^ 2 * ((n : ℚ) + 2 - k) ^ 2 * ((n : ℚ) + 1 - k) ^ 2 /
        (((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1) ^ 2) * F (n + 3) k := by
    have h := F_shift_n n k
    rw [hF1] at h
    field_simp [hn1, hn2, hn3] at h ⊢
    linarith
  have hGk1 : Gcert n (k + 1) =
      Rcert (n : ℚ) ((k : ℚ) + 1) * (2 * ((n : ℚ) + 3 - k) ^ 2 * (2 * (k : ℚ) - 1)) /
        (((n : ℚ) + 3) ^ 2 * ((n : ℚ) + 2) ^ 2) * F (n + 3) k := by
    unfold Gcert
    have hfk := F_shift_k (n + 3) k
    push_cast at hfk ⊢
    have hfk' : ((k : ℚ) + 1) ^ 3 * F (n + 3) (k + 1) =
        2 * ((n : ℚ) + 3 - k) ^ 2 * (2 * (k : ℚ) - 1) * F (n + 3) k := by linarith
    field_simp [hn2, hn3]
    linear_combination Rcert (n : ℚ) ((k : ℚ) + 1) * hfk'
  rw [hF2, hF1, hF0, hGk1]
  unfold Gcert Rcert
  field_simp [hn1, hn2, hn3]
  ring

private lemma a_rec3 (n : ℕ) :
    ((n : ℚ) + 3) ^ 2 * a (n + 3) -
      (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * a (n + 2) +
      (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * a (n + 1) -
      9 * ((n : ℚ) + 1) ^ 2 * a n = 0 := by
  rw [a_eq_sum_F_extend (n + 3) (n + 4) (by omega),
      a_eq_sum_F_extend (n + 2) (n + 4) (by omega),
      a_eq_sum_F_extend (n + 1) (n + 4) (by omega),
      a_eq_sum_F_extend n (n + 4) (by omega)]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hsum : ∑ k ∈ Finset.range (n + 4),
      (((n : ℚ) + 3) ^ 2 * F (n + 3) k -
        (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * F (n + 2) k +
        (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * F (n + 1) k -
        9 * ((n : ℚ) + 1) ^ 2 * F n k) =
      ∑ k ∈ Finset.range (n + 4), (Gcert n (k + 1) - Gcert n k) :=
    Finset.sum_congr rfl fun k _ => zeilberger_step n k
  rw [hsum, Finset.sum_range_sub (Gcert n) (n + 4), Gcert_top, Gcert_zero, sub_self]

private lemma a_0 : a 0 = -1 := by
  unfold a; norm_num [Finset.sum_range_succ, Nat.centralBinom]

private lemma a_1 : a 1 = 1 := by
  unfold a; norm_num [Finset.sum_range_succ, Nat.centralBinom]

private lemma a_2 : a 2 = 9 := by
  unfold a
  have hc4 : Nat.choose 4 2 = 6 := by decide
  simp [Finset.sum_range_succ, Nat.centralBinom, hc4]
  norm_num

private lemma a_rec2 (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * (8 * (n : ℚ) + 5) * a (n + 2) -
      (80 * (n : ℚ) ^ 3 + 234 * (n : ℚ) ^ 2 + 214 * (n : ℚ) + 63) * a (n + 1) +
      9 * ((n : ℚ) + 1) ^ 2 * (8 * (n : ℚ) + 13) * a n = 0 := by
  induction n with
  | zero =>
    rw [a_2, a_1, a_0]; norm_num
  | succ n ih =>
    have h3 := a_rec3 n
    have hdiff :
        (((n + 1 : ℕ) : ℚ) + 2) ^ 2 * (8 * ((n + 1 : ℕ) : ℚ) + 5) * a (n + 3) -
          (80 * ((n + 1 : ℕ) : ℚ) ^ 3 + 234 * ((n + 1 : ℕ) : ℚ) ^ 2 + 214 * ((n + 1 : ℕ) : ℚ) + 63) * a (n + 2) +
          9 * (((n + 1 : ℕ) : ℚ) + 1) ^ 2 * (8 * ((n + 1 : ℕ) : ℚ) + 13) * a (n + 1) -
        (((n : ℚ) + 2) ^ 2 * (8 * (n : ℚ) + 5) * a (n + 2) -
          (80 * (n : ℚ) ^ 3 + 234 * (n : ℚ) ^ 2 + 214 * (n : ℚ) + 63) * a (n + 1) +
          9 * ((n : ℚ) + 1) ^ 2 * (8 * (n : ℚ) + 13) * a n) =
        (8 * (n : ℚ) + 13) *
          (((n : ℚ) + 3) ^ 2 * a (n + 3) -
            (11 * (n : ℚ) ^ 2 + 46 * (n : ℚ) + 47) * a (n + 2) +
            (19 * (n : ℚ) ^ 2 + 58 * (n : ℚ) + 63) * a (n + 1) -
            9 * ((n : ℚ) + 1) ^ 2 * a n) := by
      push_cast; ring
    rw [h3, mul_zero, ih, sub_zero] at hdiff
    exact hdiff

private lemma a_3 : a 3 = 39 := by
  have h := a_rec2 1; rw [a_2, a_1] at h; norm_num at h; linarith

private lemma a_4 : a 4 = 177 := by
  have h := a_rec2 2; rw [a_3, a_2] at h; norm_num at h; linarith

private lemma a_5 : a 5 = 927 := by
  have h := a_rec2 3; rw [a_4, a_3] at h; norm_num at h; linarith

private lemma a_6 : a 6 = 5463 := by
  have h := a_rec2 4; rw [a_5, a_4] at h; norm_num at h; linarith

private lemma a_7 : a 7 = 34857 := by
  have h := a_rec2 5; rw [a_6, a_5] at h; norm_num at h; linarith

private lemma a_8 : a 8 = 234657 := by
  have h := a_rec2 6; rw [a_7, a_6] at h; norm_num at h; linarith

/-! ### Part 2: Ratio Recurrence, Golden Sandwich, and Monotonicity of `ratio` -/

private noncomputable def aR (n : ℕ) : ℝ := ((a n : ℚ) : ℝ)

private noncomputable def Bfun (n : ℕ) : ℝ :=
  (80 * (n : ℝ) ^ 3 + 234 * (n : ℝ) ^ 2 + 214 * (n : ℝ) + 63) /
    (((n : ℝ) + 2) ^ 2 * (8 * (n : ℝ) + 5))

private noncomputable def Cfun (n : ℕ) : ℝ :=
  9 * ((n : ℝ) + 1) ^ 2 * (8 * (n : ℝ) + 13) /
    (((n : ℝ) + 2) ^ 2 * (8 * (n : ℝ) + 5))

private lemma aR_rec2 (n : ℕ) :
    ((n : ℝ) + 2) ^ 2 * (8 * (n : ℝ) + 5) * aR (n + 2) -
      (80 * (n : ℝ) ^ 3 + 234 * (n : ℝ) ^ 2 + 214 * (n : ℝ) + 63) * aR (n + 1) +
      9 * ((n : ℝ) + 1) ^ 2 * (8 * (n : ℝ) + 13) * aR n = 0 := by
  have h := congrArg (Rat.cast (K := ℝ)) (a_rec2 n)
  simpa [aR] using h

private lemma ratio_eq_div (n : ℕ) : ratio n = aR (n + 1) / aR n := rfl

private lemma ratio_rec {n : ℕ} (ha : aR n ≠ 0) (ha1 : aR (n + 1) ≠ 0) :
    ratio (n + 1) = Bfun n - Cfun n / ratio n := by
  have hrec := aR_rec2 n
  have hden : ((n : ℝ) + 2) ^ 2 * (8 * (n : ℝ) + 5) ≠ 0 := by positivity
  rw [ratio_eq_div, ratio_eq_div, Bfun, Cfun]
  field_simp [ha, ha1, hden]
  linarith

private lemma poly_map_L (n : ℕ) (hn : 5 ≤ n) :
    let L := 9 * ((n : ℝ) - 2) / (n : ℝ)
    let L1 := 9 * ((n : ℝ) - 1) / ((n : ℝ) + 1)
    L1 < Bfun n - Cfun n / L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only [Bfun, Cfun]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) := by push_cast; positivity
  have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 2 := by push_cast; linarith
  have h3 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) + 1 := by push_cast; positivity
  have h4 : (0 : ℝ) < (((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5) := by
    push_cast; positivity
  have hLpos : 0 < 9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ) := by positivity
  have hgoal : 0 < (Bfun (5 + m) * (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) -
      Cfun (5 + m) -
      (9 * (((5 + m : ℕ) : ℝ) - 1) / (((5 + m : ℕ) : ℝ) + 1)) *
        (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ))) := by
    dsimp only [Bfun, Cfun]
    have hd : 0 < ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        ((5 + m : ℕ) : ℝ) * (((5 + m : ℕ) : ℝ) + 1) := by positivity
    rw [show (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
          ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
          (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) -
        9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
          ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) -
        9 * (((5 + m : ℕ) : ℝ) - 1) / (((5 + m : ℕ) : ℝ) + 1) *
          (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) =
        (92826 + 79380 * (m : ℝ) + 18468 * (m : ℝ) ^ 2 + 1296 * (m : ℝ) ^ 3) /
          (((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            ((5 + m : ℕ) : ℝ) * (((5 + m : ℕ) : ℝ) + 1)) by
      field_simp [ne_of_gt h1, ne_of_gt h3, ne_of_gt h4]; push_cast; ring]
    positivity
  dsimp only [Bfun, Cfun] at hgoal
  have hdiv : 9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
      ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) /
      (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) <
      (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
        ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) -
      9 * (((5 + m : ℕ) : ℝ) - 1) / (((5 + m : ℕ) : ℝ) + 1) := by
    rw [div_lt_iff₀ hLpos]; linarith
  linarith

private lemma poly_map_U (n : ℕ) (hn : 5 ≤ n) :
    let U := 9 * (n : ℝ) / ((n : ℝ) + 2)
    let U1 := 9 * ((n : ℝ) + 1) / ((n : ℝ) + 3)
    Bfun n - Cfun n / U < U1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only [Bfun, Cfun]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) := by push_cast; positivity
  have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) + 2 := by push_cast; positivity
  have h3 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) + 3 := by push_cast; positivity
  have h4 : (0 : ℝ) < (((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5) := by
    push_cast; positivity
  have hUpos : 0 < 9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2) := by positivity
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hUpos]
  have hgoal : 0 <
      (9 * (((5 + m : ℕ) : ℝ) + 1) / (((5 + m : ℕ) : ℝ) + 3)) *
        (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) -
      Bfun (5 + m) * (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) +
      Cfun (5 + m) := by
    dsimp only [Bfun, Cfun]
    have hd : 0 < ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        (((5 + m : ℕ) : ℝ) + 2) * (((5 + m : ℕ) : ℝ) + 3) := by positivity
    rw [show 9 * (((5 + m : ℕ) : ℝ) + 1) / (((5 + m : ℕ) : ℝ) + 3) *
          (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) -
        (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
          ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
          (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) +
        9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
          ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) =
        (205902 + 104940 * (m : ℝ) + 17820 * (m : ℝ) ^ 2 + 1008 * (m : ℝ) ^ 3) /
          (((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            (((5 + m : ℕ) : ℝ) + 2) * (((5 + m : ℕ) : ℝ) + 3)) by
      field_simp [ne_of_gt h2, ne_of_gt h3, ne_of_gt h4]; push_cast; ring]
    positivity
  dsimp only [Bfun, Cfun] at hgoal
  linarith

private lemma poly_inc_L (n : ℕ) (hn : 5 ≤ n) :
    let L := 9 * ((n : ℝ) - 2) / (n : ℝ)
    L ^ 2 - Bfun n * L + Cfun n < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only [Bfun, Cfun]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) := by push_cast; positivity
  have h4 : (0 : ℝ) < (((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5) := by
    push_cast; positivity
  have hpos : 0 < -(9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) ^ 2 +
      (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
        ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) -
      9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
        ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) := by
    have hd : 0 < ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        ((5 + m : ℕ) : ℝ) ^ 2 := by positivity
    rw [show -(9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) ^ 2 +
          (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
            ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) -
          9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
            ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) =
        (255960 + 181278 * (m : ℝ) + 38718 * (m : ℝ) ^ 2 + 2592 * (m : ℝ) ^ 3) /
          (((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            ((5 + m : ℕ) : ℝ) ^ 2) by
      field_simp [ne_of_gt h1, ne_of_gt h4]; push_cast; ring]
    positivity
  linarith

private lemma poly_inc_U (n : ℕ) (hn : 5 ≤ n) :
    let U := 9 * (n : ℝ) / ((n : ℝ) + 2)
    U ^ 2 - Bfun n * U + Cfun n < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only [Bfun, Cfun]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) + 2 := by push_cast; positivity
  have h4 : (0 : ℝ) < (((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5) := by
    push_cast; positivity
  have hpos : 0 < -(9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) ^ 2 +
      (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
        ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) -
      9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
        ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) := by
    have hd : 0 < ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
        (((5 + m : ℕ) : ℝ) + 2) ^ 2 := by positivity
    rw [show -(9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) ^ 2 +
          (80 * ((5 + m : ℕ) : ℝ) ^ 3 + 234 * ((5 + m : ℕ) : ℝ) ^ 2 + 214 * ((5 + m : ℕ) : ℝ) + 63) /
            ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) -
          9 * (((5 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 13) /
            ((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) =
        (43092 + 25182 * (m : ℝ) + 4734 * (m : ℝ) ^ 2 + 288 * (m : ℝ) ^ 3) /
          (((((5 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((5 + m : ℕ) : ℝ) + 5)) *
            (((5 + m : ℕ) : ℝ) + 2) ^ 2) by
      field_simp [ne_of_gt h2, ne_of_gt h4]; push_cast; ring]
    positivity
  linarith

private lemma sandwich_and_pos (n : ℕ) (hn : 5 ≤ n) :
    0 < aR n ∧ 0 < aR (n + 1) ∧
      9 * ((n : ℝ) - 2) / (n : ℝ) < ratio n ∧
      ratio n < 9 * (n : ℝ) / ((n : ℝ) + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    have h5 : aR 5 = 927 := by simp [aR, a_5]
    have h6 : aR 6 = 5463 := by simp [aR, a_6]
    rw [ratio_eq_div, h5, h6]
    norm_num
  | succ m ih =>
    rcases ih with ⟨ha, ha1, hL, hU⟩
    have hrec := ratio_rec (ne_of_gt ha) (ne_of_gt ha1)
    have hCpos : 0 < Cfun (5 + m) := by dsimp [Cfun]; positivity
    have hLpos : 0 < 9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ) := by
      have h1 : (5 : ℝ) ≤ ((5 + m : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 5 + m by omega)
      have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 2 := by linarith
      positivity
    have hrpos : 0 < ratio (5 + m) := lt_trans hLpos hL
    have hUpos : 0 < 9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2) := by positivity
    have hdivL : Cfun (5 + m) / ratio (5 + m) <
        Cfun (5 + m) / (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) :=
      div_lt_div_of_pos_left hCpos hLpos hL
    have hdivU : Cfun (5 + m) / (9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2)) <
        Cfun (5 + m) / ratio (5 + m) :=
      div_lt_div_of_pos_left hCpos hrpos hU
    have hmL := poly_map_L (5 + m) (by omega)
    have hmU := poly_map_U (5 + m) (by omega)
    have hL1 : 9 * (((5 + (m + 1) : ℕ) : ℝ) - 2) / ((5 + (m + 1) : ℕ) : ℝ) <
        ratio (5 + (m + 1)) := by
      have heq1 : ((5 + (m + 1) : ℕ) : ℝ) = ((5 + m : ℕ) : ℝ) + 1 := by push_cast; ring
      have heq2 : ((5 + (m + 1) : ℕ) : ℝ) - 2 = ((5 + m : ℕ) : ℝ) - 1 := by linarith
      rw [heq2, heq1, show 5 + (m + 1) = (5 + m) + 1 by omega, hrec]
      linarith
    have hU1 : ratio (5 + (m + 1)) <
        9 * ((5 + (m + 1) : ℕ) : ℝ) / (((5 + (m + 1) : ℕ) : ℝ) + 2) := by
      have heq1 : ((5 + (m + 1) : ℕ) : ℝ) = ((5 + m : ℕ) : ℝ) + 1 := by push_cast; ring
      have heq2 : ((5 + (m + 1) : ℕ) : ℝ) + 2 = ((5 + m : ℕ) : ℝ) + 3 := by linarith
      rw [heq2, heq1, show 5 + (m + 1) = (5 + m) + 1 by omega, hrec]
      linarith
    have hL1pos : 0 < 9 * (((5 + (m + 1) : ℕ) : ℝ) - 2) / ((5 + (m + 1) : ℕ) : ℝ) := by
      have h1 : (5 : ℝ) ≤ ((5 + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 5 + (m + 1) by omega)
      have h2 : (0 : ℝ) < ((5 + (m + 1) : ℕ) : ℝ) - 2 := by linarith
      positivity
    have ha2 : 0 < aR (5 + (m + 1) + 1) := by
      have hr1 : 0 < ratio (5 + (m + 1)) := lt_trans hL1pos hL1
      rw [ratio_eq_div] at hr1
      have ha1' : 0 < aR (5 + (m + 1)) := by simpa [add_assoc] using ha1
      exact (div_pos_iff_of_pos_right ha1').mp hr1
    exact ⟨by simpa [add_assoc] using ha1, ha2, hL1, hU1⟩

private lemma aR_pos (n : ℕ) (hn : 1 ≤ n) : 0 < aR n := by
  by_cases h5 : 5 ≤ n
  · exact (sandwich_and_pos n h5).1
  · interval_cases n
    · simp [aR, a_1]
    · simp [aR, a_2]
    · simp [aR, a_3]
    · simp [aR, a_4]

private lemma ratio_strict_inc (n : ℕ) (hn : 2 ≤ n) : ratio n < ratio (n + 1) := by
  by_cases h5 : 5 ≤ n
  · rcases sandwich_and_pos n h5 with ⟨ha, ha1, hL, hU⟩
    have hrec := ratio_rec (ne_of_gt ha) (ne_of_gt ha1)
    set L : ℝ := 9 * ((n : ℝ) - 2) / (n : ℝ)
    set U : ℝ := 9 * (n : ℝ) / ((n : ℝ) + 2)
    have hLpos : 0 < L := by
      have h1 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
      have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    have hrpos : 0 < ratio n := lt_trans hLpos hL
    have hqL : L ^ 2 - Bfun n * L + Cfun n < 0 := poly_inc_L n h5
    have hqU : U ^ 2 - Bfun n * U + Cfun n < 0 := poly_inc_U n h5
    -- Convexity of x ↦ x^2 - B*x + C on [L, U]:
    have hqr : ratio n ^ 2 - Bfun n * ratio n + Cfun n < 0 := by
      have hU_gt_L : 0 < U - L := by linarith
      have hlin : (U - ratio n) * (L ^ 2 - Bfun n * L + Cfun n) +
          (ratio n - L) * (U ^ 2 - Bfun n * U + Cfun n) < 0 := by
        have h1 : (U - ratio n) * (L ^ 2 - Bfun n * L + Cfun n) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hqL
        have h2 : (ratio n - L) * (U ^ 2 - Bfun n * U + Cfun n) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hqU
        linarith
      have hconv : (U - L) * (ratio n ^ 2 - Bfun n * ratio n + Cfun n) =
          (U - ratio n) * (L ^ 2 - Bfun n * L + Cfun n) +
          (ratio n - L) * (U ^ 2 - Bfun n * U + Cfun n) -
          (U - L) * (U - ratio n) * (ratio n - L) := by ring
      have hextra : 0 < (U - L) * (U - ratio n) * (ratio n - L) := by
        have h1 : 0 < U - ratio n := by linarith
        have h2 : 0 < ratio n - L := by linarith
        positivity
      nlinarith
    rw [hrec]
    have hdiv : Cfun n / ratio n < Bfun n - ratio n := (div_lt_iff₀ hrpos).mpr (by nlinarith)
    linarith
  · interval_cases n
    · simp only [ratio_eq_div, aR]; rw [a_2, a_3, a_4]; norm_num
    · simp only [ratio_eq_div, aR]; rw [a_3, a_4, a_5]; norm_num
    · simp only [ratio_eq_div, aR]; rw [a_4, a_5, a_6]; norm_num

private lemma tendsto_ratio : Tendsto ratio atTop (𝓝 9) := by
  have hL : Tendsto (fun n : ℕ => 9 * ((n : ℝ) - 2) / (n : ℝ)) atTop (𝓝 9) := by
    have hinv : Tendsto (fun n : ℕ => (18 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => (9 : ℝ) - 18 / (n : ℝ)) atTop (𝓝 (9 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hU : Tendsto (fun n : ℕ => 9 * (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 9) := by
    have hinv : Tendsto (fun n : ℕ => (18 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ => (9 : ℝ) - 18 / ((n : ℝ) + 2)) atTop (𝓝 (9 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    exact le_of_lt (sandwich_and_pos n hn).2.2.1
  · filter_upwards [eventually_ge_atTop 5] with n hn
    exact le_of_lt (sandwich_and_pos n hn).2.2.2

/-! ### Part 3: Strict Decrease of `rootRatio` -/

private lemma rootRatio_lt_iff {n : ℕ} (hn : 1 ≤ n) :
    rootRatio (n + 1) < rootRatio n ↔
      (n : ℝ) * ((n : ℝ) + 1) / 2 * Real.log (ratio (n + 1) / ratio n) <
        ((n : ℝ) + 1) * Real.log (ratio n) - Real.log (aR (n + 1)) := by
  have ha0 : 0 < aR n := aR_pos n hn
  have ha1 : 0 < aR (n + 1) := aR_pos (n + 1) (by omega)
  have ha2 : 0 < aR (n + 2) := aR_pos (n + 2) (by omega)
  have hr0 : 0 < ratio n := div_pos ha1 ha0
  have hr1 : 0 < ratio (n + 1) := div_pos ha2 ha1
  have hrr0 : 0 < rootRatio n := div_pos (Real.rpow_pos_of_pos ha1 _) (Real.rpow_pos_of_pos ha0 _)
  have hrr1 : 0 < rootRatio (n + 1) :=
    div_pos (Real.rpow_pos_of_pos ha2 _) (Real.rpow_pos_of_pos ha1 _)
  rw [← Real.log_lt_log_iff hrr1 hrr0]
  unfold rootRatio
  change Real.log (aR (n + 2) ^ ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) /
      aR (n + 1) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) <
    Real.log (aR (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / aR n ^ ((1 : ℝ) / (n : ℝ))) ↔ _
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos ha2 _)) (ne_of_gt (Real.rpow_pos_of_pos ha1 _)),
      Real.log_div (ne_of_gt (Real.rpow_pos_of_pos ha1 _)) (ne_of_gt (Real.rpow_pos_of_pos ha0 _)),
      Real.log_rpow ha2, Real.log_rpow ha1, Real.log_rpow ha1, Real.log_rpow ha0]
  have hlogr0 : Real.log (ratio n) = Real.log (aR (n + 1)) - Real.log (aR n) :=
    Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)
  have hlogr1 : Real.log (ratio (n + 1)) = Real.log (aR (n + 2)) - Real.log (aR (n + 1)) :=
    Real.log_div (ne_of_gt ha2) (ne_of_gt ha1)
  have hlogquot : Real.log (ratio (n + 1) / ratio n) =
      Real.log (ratio (n + 1)) - Real.log (ratio n) :=
    Real.log_div (ne_of_gt hr1) (ne_of_gt hr0)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul : 0 < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  rw [hlogquot, hlogr1, hlogr0]
  push_cast
  have hcalc : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      (1 / ((n : ℝ) + 1 + 1) * Real.log (aR (n + 2)) -
        1 / ((n : ℝ) + 1) * Real.log (aR (n + 1))) =
      (n : ℝ) * ((n : ℝ) + 1) * Real.log (aR (n + 2)) -
        (n : ℝ) * ((n : ℝ) + 2) * Real.log (aR (n + 1)) := by
    have hn2' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hn0, ne_of_gt hn1, hn2']; ring
  have hcalc2 : (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
      (1 / ((n : ℝ) + 1) * Real.log (aR (n + 1)) -
        1 / (n : ℝ) * Real.log (aR n)) =
      (n : ℝ) * ((n : ℝ) + 2) * Real.log (aR (n + 1)) -
        ((n : ℝ) + 1) * ((n : ℝ) + 2) * Real.log (aR n) := by
    field_simp [ne_of_gt hn0, ne_of_gt hn1]
  constructor
  · intro h
    have h' := mul_lt_mul_of_pos_left h hmul
    rw [hcalc, hcalc2] at h'
    linarith
  · intro h
    refine lt_of_mul_lt_mul_left ?_ (le_of_lt hmul)
    rw [hcalc, hcalc2]
    linarith

private lemma rootRatio_lt_of_pow {n : ℕ} (hn : 1 ≤ n)
    (hpow : aR (n + 2) ^ (n * (n + 1)) * aR n ^ ((n + 1) * (n + 2)) <
      aR (n + 1) ^ (2 * n * (n + 2))) :
    rootRatio (n + 1) < rootRatio n := by
  have ha0 : 0 < aR n := aR_pos n hn
  have ha1 : 0 < aR (n + 1) := aR_pos (n + 1) (by omega)
  have ha2 : 0 < aR (n + 2) := aR_pos (n + 2) (by omega)
  have hlog := Real.log_lt_log (mul_pos (pow_pos ha2 _) (pow_pos ha0 _)) hpow
  rw [Real.log_mul (ne_of_gt (pow_pos ha2 _)) (ne_of_gt (pow_pos ha0 _)),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  rw [rootRatio_lt_iff hn]
  have hr0 : 0 < ratio n := div_pos ha1 ha0
  have hr1 : 0 < ratio (n + 1) := div_pos ha2 ha1
  rw [Real.log_div (ne_of_gt hr1) (ne_of_gt hr0),
      ratio_eq_div, ratio_eq_div,
      Real.log_div (ne_of_gt ha2) (ne_of_gt ha1),
      Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  push_cast at hlog
  linarith

private lemma poly_ub_rootRatio (n : ℕ) (hn : 7 ≤ n) :
    let L := 9 * ((n : ℝ) - 2) / (n : ℝ)
    Bfun n / 2 < L ∧
      (n : ℝ) * ((n : ℝ) + 1) / 2 * ((-L ^ 2 + Bfun n * L - Cfun n) / L ^ 2) < 5 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp only [Bfun, Cfun]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (0 : ℝ) < ((7 + m : ℕ) : ℝ) := by push_cast; positivity
  have h2 : (0 : ℝ) < ((7 + m : ℕ) : ℝ) - 2 := by push_cast; linarith
  have h4 : (0 : ℝ) < (((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5) := by
    push_cast; positivity
  have hLpos : 0 < 9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ) := by positivity
  constructor
  · have hpos : 0 < 2 * (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) -
        (80 * ((7 + m : ℕ) : ℝ) ^ 3 + 234 * ((7 + m : ℕ) : ℝ) ^ 2 + 214 * ((7 + m : ℕ) : ℝ) + 63) /
          ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) := by
      have hd : 0 < ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
          ((7 + m : ℕ) : ℝ) := by positivity
      rw [show 2 * (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) -
            (80 * ((7 + m : ℕ) : ℝ) ^ 3 + 234 * ((7 + m : ℕ) : ℝ) ^ 2 + 214 * ((7 + m : ℕ) : ℝ) + 63) /
              ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) =
          (161421 + 98861 * (m : ℝ) + 21230 * (m : ℝ) ^ 2 + 1936 * (m : ℝ) ^ 3 + 64 * (m : ℝ) ^ 4) /
            (((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
              ((7 + m : ℕ) : ℝ)) by
        field_simp [ne_of_gt h1, ne_of_gt h4]; push_cast; ring]
      positivity
    linarith
  · have hpos : 0 < 5 * (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) ^ 2 -
        ((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1) *
          (-(9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) ^ 2 +
            (80 * ((7 + m : ℕ) : ℝ) ^ 3 + 234 * ((7 + m : ℕ) : ℝ) ^ 2 + 214 * ((7 + m : ℕ) : ℝ) + 63) /
              ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
              (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) -
            9 * (((7 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 13) /
              ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5))) := by
      have hd : 0 < ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
          ((7 + m : ℕ) : ℝ) ^ 2 := by positivity
      rw [show 5 * (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) ^ 2 -
            ((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1) *
              (-(9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) ^ 2 +
                (80 * ((7 + m : ℕ) : ℝ) ^ 3 + 234 * ((7 + m : ℕ) : ℝ) ^ 2 + 214 * ((7 + m : ℕ) : ℝ) + 63) /
                  ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
                  (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) -
                9 * (((7 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 13) /
                  ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5))) =
          (5556681 + 5211216 * (m : ℝ) + 1805976 * (m : ℝ) ^ 2 + 291924 * (m : ℝ) ^ 3 +
            22275 * (m : ℝ) ^ 4 + 648 * (m : ℝ) ^ 5) /
            (((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) *
              ((7 + m : ℕ) : ℝ) ^ 2) by
        field_simp [ne_of_gt h1, ne_of_gt h4]; push_cast; ring]
      positivity
    have hL2pos : 0 < (9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)) ^ 2 := by positivity
    set L : ℝ := 9 * (((7 + m : ℕ) : ℝ) - 2) / ((7 + m : ℕ) : ℝ)
    set num : ℝ := -L ^ 2 +
      (80 * ((7 + m : ℕ) : ℝ) ^ 3 + 234 * ((7 + m : ℕ) : ℝ) ^ 2 + 214 * ((7 + m : ℕ) : ℝ) + 63) /
        ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5)) * L -
      9 * (((7 + m : ℕ) : ℝ) + 1) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 13) /
        ((((7 + m : ℕ) : ℝ) + 2) ^ 2 * (8 * ((7 + m : ℕ) : ℝ) + 5))
    change ((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1) / 2 * (num / L ^ 2) < 5 / 2
    rw [show ((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1) / 2 * (num / L ^ 2) =
        (((7 + m : ℕ) : ℝ) * (((7 + m : ℕ) : ℝ) + 1) * num) / (2 * L ^ 2) by ring]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith

private lemma D_ge_five_halves (n : ℕ) (hn : 7 ≤ n) :
    (5 : ℝ) / 2 < ((n : ℝ) + 1) * Real.log (ratio n) - Real.log (aR (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    have h7 : aR 7 = 34857 := by simp [aR, a_7]
    have h8 : aR 8 = 234657 := by simp [aR, a_8]
    have hr7 : ratio 7 = 234657 / 34857 := by rw [ratio_eq_div, h7, h8]
    have hexp : Real.exp (5 / 2 : ℝ) < 15 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he5 : Real.exp (5 : ℝ) < 225 := by
        have h1 : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        have hpow : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        linarith [show (2.72 : ℝ) ^ 5 < 225 by norm_num]
      have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 = Real.exp (5 : ℝ) := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (5 / 2 : ℝ)]
    have hrat : (15 : ℝ) < ratio 7 ^ 8 / aR 8 := by
      rw [hr7, h8]; norm_num
    have hlt : Real.exp (5 / 2 : ℝ) < ratio 7 ^ 8 / aR 8 := lt_trans hexp hrat
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp, Real.log_div (by rw [hr7]; positivity) (by rw [h8]; positivity),
        Real.log_pow] at hlog
    simp only [Nat.add_zero]
    push_cast at hlog ⊢
    linarith
  | succ m ih =>
    have ha1 : 0 < aR (7 + m + 1) := aR_pos _ (by omega)
    have ha2 : 0 < aR (7 + m + 2) := aR_pos _ (by omega)
    have hr0 : 0 < ratio (7 + m) := div_pos ha1 (aR_pos _ (by omega))
    have hr1 : 0 < ratio (7 + m + 1) := div_pos ha2 ha1
    have hinc : ratio (7 + m) < ratio (7 + m + 1) := ratio_strict_inc (7 + m) (by omega)
    have hlog_inc : Real.log (ratio (7 + m)) < Real.log (ratio (7 + m + 1)) :=
      Real.log_lt_log hr0 hinc
    have hstep : Real.log (aR (7 + m + 2)) =
        Real.log (aR (7 + m + 1)) + Real.log (ratio (7 + m + 1)) := by
      rw [ratio_eq_div, Real.log_div (ne_of_gt ha2) (ne_of_gt ha1)]; ring
    have heq : 7 + (m + 1) = 7 + m + 1 := by omega
    rw [heq, hstep]
    push_cast at ih ⊢
    nlinarith

private lemma rootRatio_strict_dec (n : ℕ) (hn : 1 ≤ n) :
    rootRatio (n + 1) < rootRatio n := by
  by_cases h7 : 7 ≤ n
  · rw [rootRatio_lt_iff hn]
    have hD := D_ge_five_halves n h7
    rcases sandwich_and_pos n (by omega) with ⟨ha, ha1, hL, _⟩
    have hrec := ratio_rec (ne_of_gt ha) (ne_of_gt ha1)
    set L : ℝ := 9 * ((n : ℝ) - 2) / (n : ℝ)
    have hLpos : 0 < L := by
      have h1 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
      have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    have hrpos : 0 < ratio n := lt_trans hLpos hL
    have hr1pos : 0 < ratio (n + 1) := div_pos (aR_pos (n + 2) (by omega)) ha1
    have hlog_le : Real.log (ratio (n + 1) / ratio n) ≤ ratio (n + 1) / ratio n - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hr1pos hrpos)
    have hquot : ratio (n + 1) / ratio n - 1 =
        (-ratio n ^ 2 + Bfun n * ratio n - Cfun n) / ratio n ^ 2 := by
      rw [hrec]; field_simp [ne_of_gt hrpos]; ring
    rcases poly_ub_rootRatio n h7 with ⟨hLB, hub⟩
    have hnum_dec : -ratio n ^ 2 + Bfun n * ratio n - Cfun n ≤
        -L ^ 2 + Bfun n * L - Cfun n := by
      -- -(r^2 - L^2) + B*(r - L) = (r - L)*(B - r - L) < 0 since r > L > B/2
      nlinarith [hL, hLB]
    have hnum_pos : 0 < -L ^ 2 + Bfun n * L - Cfun n := by
      have := poly_inc_L n (by omega); linarith
    have hfrac_le : (-ratio n ^ 2 + Bfun n * ratio n - Cfun n) / ratio n ^ 2 ≤
        (-L ^ 2 + Bfun n * L - Cfun n) / L ^ 2 := by
      calc (-ratio n ^ 2 + Bfun n * ratio n - Cfun n) / ratio n ^ 2
          ≤ (-L ^ 2 + Bfun n * L - Cfun n) / ratio n ^ 2 :=
            div_le_div_of_nonneg_right hnum_dec (sq_nonneg _)
        _ ≤ (-L ^ 2 + Bfun n * L - Cfun n) / L ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hnum_pos) (sq_pos_of_pos hLpos)
              (by nlinarith [hL, hLpos])
    have hcoeff_nn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by positivity
    have hstep1 : (n : ℝ) * ((n : ℝ) + 1) / 2 * Real.log (ratio (n + 1) / ratio n) ≤
        (n : ℝ) * ((n : ℝ) + 1) / 2 * ((-L ^ 2 + Bfun n * L - Cfun n) / L ^ 2) := by
      refine mul_le_mul_of_nonneg_left (le_trans hlog_le ?_) hcoeff_nn
      rw [hquot]; exact hfrac_le
    linarith
  · interval_cases n
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_1, a_2, a_3]; norm_num)
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_2, a_3, a_4]; norm_num)
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_3, a_4, a_5]; norm_num)
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_4, a_5, a_6]; norm_num)
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_5, a_6, a_7]; norm_num)
    · exact rootRatio_lt_of_pow (by omega) (by simp [aR, a_6, a_7, a_8]; norm_num)

/-! ### Part 4: Limit `Tendsto rootRatio atTop (𝓝 1)` -/

private lemma aR_bounds (n : ℕ) (hn : 5 ≤ n) :
    (927 * 12 / (9 : ℝ) ^ 5) * ((9 : ℝ) ^ n / ((n : ℝ) ^ 2)) ≤ aR n ∧
      aR n ≤ (927 / (9 : ℝ) ^ 5) * (9 : ℝ) ^ n := by
  have hstrong : ∀ m : ℕ,
      (927 * 12 / (9 : ℝ) ^ 5) * ((9 : ℝ) ^ (5 + m) / (((5 + m : ℕ) : ℝ) - 2) / (((5 + m : ℕ) : ℝ) - 1)) ≤
        aR (5 + m) ∧
      aR (5 + m) ≤ (927 / (9 : ℝ) ^ 5) * (9 : ℝ) ^ (5 + m) := by
    intro m
    induction m with
    | zero =>
      have h5 : aR 5 = 927 := by simp [aR, a_5]
      rw [h5]; norm_num
    | succ m ih =>
      rcases ih with ⟨hlo, hhi⟩
      rcases sandwich_and_pos (5 + m) (by omega) with ⟨ha, _, hL, hU⟩
      have ha_eq : aR (5 + (m + 1)) = ratio (5 + m) * aR (5 + m) := by
        rw [show 5 + (m + 1) = (5 + m) + 1 by omega, ratio_eq_div]
        exact (div_mul_cancel₀ _ (ne_of_gt ha)).symm
      rw [ha_eq]
      have hLpos : 0 < 9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ) := by
        have h1 : (5 : ℝ) ≤ ((5 + m : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 5 + m by omega)
        have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 2 := by linarith
        positivity
      have hU_lt9 : ratio (5 + m) ≤ 9 := by
        have h1 : 9 * ((5 + m : ℕ) : ℝ) / (((5 + m : ℕ) : ℝ) + 2) ≤ 9 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact le_trans (le_of_lt hU) h1
      constructor
      · have h1 : (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) *
            ((927 * 12 / (9 : ℝ) ^ 5) *
              ((9 : ℝ) ^ (5 + m) / (((5 + m : ℕ) : ℝ) - 2) / (((5 + m : ℕ) : ℝ) - 1))) ≤
            ratio (5 + m) * aR (5 + m) :=
          mul_le_mul (le_of_lt hL) hlo (by
            have : (5 : ℝ) ≤ ((5 + m : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ 5 + m by omega)
            have : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 2 := by linarith
            have : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 1 := by linarith
            positivity) (le_of_lt (lt_trans hLpos hL))
        have htel : (9 * (((5 + m : ℕ) : ℝ) - 2) / ((5 + m : ℕ) : ℝ)) *
            ((927 * 12 / (9 : ℝ) ^ 5) *
              ((9 : ℝ) ^ (5 + m) / (((5 + m : ℕ) : ℝ) - 2) / (((5 + m : ℕ) : ℝ) - 1))) =
            (927 * 12 / (9 : ℝ) ^ 5) *
              ((9 : ℝ) ^ (5 + (m + 1)) / (((5 + (m + 1) : ℕ) : ℝ) - 2) / (((5 + (m + 1) : ℕ) : ℝ) - 1)) := by
          have hn1 : ((5 + m : ℕ) : ℝ) - 2 ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          have hn2 : ((5 + m : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          have hn3 : ((5 + m : ℕ) : ℝ) ≠ 0 := by positivity
          have heq1 : ((5 + (m + 1) : ℕ) : ℝ) - 2 = ((5 + m : ℕ) : ℝ) - 1 := by push_cast; ring
          have heq2 : ((5 + (m + 1) : ℕ) : ℝ) - 1 = ((5 + m : ℕ) : ℝ) := by push_cast; ring
          rw [heq1, heq2, show 5 + (m + 1) = (5 + m) + 1 by omega, pow_succ]
          field_simp [hn1, hn2, hn3]
          ring
        linarith
      · calc ratio (5 + m) * aR (5 + m)
            ≤ 9 * ((927 / (9 : ℝ) ^ 5) * (9 : ℝ) ^ (5 + m)) :=
              mul_le_mul hU_lt9 hhi (le_of_lt ha) (by norm_num)
          _ = (927 / (9 : ℝ) ^ 5) * (9 : ℝ) ^ (5 + (m + 1)) := by
              rw [show 5 + (m + 1) = (5 + m) + 1 by omega, pow_succ]; ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases hstrong m with ⟨hlo, hhi⟩
  refine ⟨le_trans ?_ hlo, hhi⟩
  have h1 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : (0 : ℝ) < ((5 + m : ℕ) : ℝ) := by positivity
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
    have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using h
    exact h'.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hpos]
  ring_nf

private lemma tendsto_nth_root :
    Tendsto (fun n : ℕ => aR n ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 9) := by
  set c₁ : ℝ := 927 * 12 / (9 : ℝ) ^ 5
  set c₂ : ℝ := 927 / (9 : ℝ) ^ 5
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hlo : Tendsto (fun n : ℕ => c₁ ^ ((1 : ℝ) / (n : ℝ)) *
      (9 : ℝ) / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 9) := by
    have h := ((tendsto_const_rpow_inv hc₁).mul_const (9 : ℝ)).div
      (tendsto_nat_rpow_inv.pow 2) (by norm_num)
    have h' : Tendsto (fun n : ℕ => c₁ ^ ((1 : ℝ) / (n : ℝ)) * (9 : ℝ) /
        (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 (1 * 9 / 1 ^ 2)) :=
      h.congr fun n => Pi.div_apply _ _ n
    simpa only [one_mul, one_pow, div_one] using h'
  have hhi : Tendsto (fun n : ℕ => c₂ ^ ((1 : ℝ) / (n : ℝ)) * (9 : ℝ)) atTop (𝓝 9) := by
    simpa using (tendsto_const_rpow_inv hc₂).mul_const (9 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hb := (aR_bounds n hn).1
    have hpow := Real.rpow_le_rpow (by positivity) hb hinv
    have h9 : ((9 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = 9 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one]
    have hn2 : ((n : ℝ) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) = ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (le_of_lt hpos), ← Real.rpow_mul (le_of_lt hpos), mul_comm]
    have hdiv : ((9 : ℝ) ^ n / (n : ℝ) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
        (9 : ℝ) / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.div_rpow (by positivity) (by positivity), h9, hn2]
    have h1 : (c₁ * ((9 : ℝ) ^ n / (n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)) =
        c₁ ^ ((1 : ℝ) / (n : ℝ)) * (9 : ℝ) / (((n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Real.mul_rpow (le_of_lt hc₁) (by positivity), hdiv]; ring
    linarith
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hinv : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hb := (aR_bounds n hn).2
    have hpow := Real.rpow_le_rpow (le_of_lt (aR_pos n (by omega))) hb hinv
    have h1 : (c₂ * (9 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) =
        c₂ ^ ((1 : ℝ) / (n : ℝ)) * (9 : ℝ) := by
      rw [Real.mul_rpow (le_of_lt hc₂) (by positivity)]
      have h9 : ((9 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = 9 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_one_div_cancel (ne_of_gt hpos), Real.rpow_one]
      rw [h9]
    linarith

private lemma tendsto_rootRatio : Tendsto rootRatio atTop (𝓝 1) := by
  have hnum : Tendsto (fun n : ℕ => aR (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 9) := by
    have h := tendsto_nth_root.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hdiv := hnum.div tendsto_nth_root (by norm_num)
  rw [div_self (by norm_num : (9 : ℝ) ≠ 0)] at hdiv
  exact hdiv

theorem proof_main :
    (∀ n : ℕ, 2 ≤ n → ratio n < ratio (n + 1)) ∧
      Tendsto ratio atTop (𝓝 9) ∧
      (∀ n : ℕ, 1 ≤ n → rootRatio (n + 1) < rootRatio n) ∧
      Tendsto rootRatio atTop (𝓝 1) :=
  ⟨ratio_strict_inc, tendsto_ratio, rootRatio_strict_dec, tendsto_rootRatio⟩

end OMA.S_oeis_a246065.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a246065.main :=
  OMA.S_oeis_a246065.Proof.proof_main
