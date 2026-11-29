import OMAStatements.S_mo_129917

/-!
# A weighted sum of ratios of truncated binomial sums

Source: https://mathoverflow.net/questions/129917.

Proof overview:
1. Swap the order of summation in `original m k - original n k` to obtain a single sum
   over `N ∈ Ico n m` with weight `N + 1 - k`.
2. Express the harmonic correction and the telescoping RHS `4 k^2 (1/n - 1/m)` as sums
   over `Ico n m`, reducing to a term-by-term bound for every `N ≥ 3 * k`.
3. Clear denominators and rewrite `N * ∑_{j < k} C(N-1, j)` as `∑_{j ≤ k} j * C(N, j)`.
   The `j = k` term cancels the leading part of the `j = k - 1` term identically,
   leaving `T1 - T2` where `T1 * (N + 1) = k^2 (C(N, k) + C(N, k - 1))` and `T2` is
   bounded via a geometric induction in `r = k / (N - k + 1)`.
-/

open Finset OMA.S_mo_129917

namespace OMA.P_mo_129917

private lemma sum_Ico_swap (k : ℕ) (f : ℕ → ℚ) :
    ∀ n, k ≤ n →
      ∑ x ∈ Ico k n, ∑ N ∈ Ico x n, f N =
        ∑ N ∈ Ico k n, ((N + 1 - k : ℕ) : ℚ) * f N := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, Finset.sum_Ico_succ_top hkn]
    have hstep : ∑ x ∈ Ico k n, ∑ N ∈ Ico x (n + 1), f N =
        (∑ x ∈ Ico k n, ∑ N ∈ Ico x n, f N) + ((n - k : ℕ) : ℚ) * f n := by
      have h1 : ∀ x ∈ Ico k n,
          ∑ N ∈ Ico x (n + 1), f N = (∑ N ∈ Ico x n, f N) + f n := by
        intro x hx
        exact Finset.sum_Ico_succ_top (Finset.mem_Ico.mp hx).2.le f
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul]
    rw [hstep, ih]
    have hlast : ∑ N ∈ Ico n (n + 1), f N = f n := by simp
    rw [hlast]
    have hcast : ((n + 1 - k : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by
      have : n + 1 - k = (n - k) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring

private lemma original_sub (k n m : ℕ) (hkn : k ≤ n) (hnm : n ≤ m) :
    original m k - original n k =
      ∑ N ∈ Ico n m, ((N + 1 - k : ℕ) : ℚ) * ratio N k := by
  unfold original
  rw [sum_Ico_swap k (fun N => ratio N k) m (hkn.trans hnm),
    sum_Ico_swap k (fun N => ratio N k) n hkn]
  have hsplit := Finset.sum_Ico_consecutive
    (fun N => ((N + 1 - k : ℕ) : ℚ) * ratio N k) hkn hnm
  linarith

private lemma sum_Ico_inv_mul_succ (n : ℕ) (hn : 0 < n) :
    ∀ m, n ≤ m →
      ∑ N ∈ Ico n m, (1 : ℚ) / ((N : ℚ) * ((N : ℚ) + 1)) = (1 : ℚ) / n - 1 / m := by
  intro m hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ih]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma choose_step_q (N j : ℕ) (hj : j < N) :
    ((N : ℚ) - j) * (N.choose j : ℚ) = ((j : ℚ) + 1) * (N.choose (j + 1) : ℚ) := by
  have h := Nat.choose_succ_right_eq N j
  have hq : (N.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
      (N.choose j : ℚ) * ((N - j : ℕ) : ℚ) := by exact_mod_cast h
  have hsub : ((N - j : ℕ) : ℚ) = (N : ℚ) - j := by
    rw [Nat.cast_sub hj.le]
  rw [hsub] at hq
  push_cast at hq
  linarith

private lemma mul_choose_pred_q (N j : ℕ) (hN : 1 ≤ N) :
    (N : ℚ) * ((N - 1).choose j : ℚ) = ((j : ℚ) + 1) * (N.choose (j + 1) : ℚ) := by
  have h := Nat.add_one_mul_choose_eq (N - 1) j
  have hN1 : N - 1 + 1 = N := by omega
  rw [hN1] at h
  have hq : (N : ℚ) * ((N - 1).choose j : ℚ) =
      (N.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  linarith

private lemma diff_identity (k N : ℕ) (hk : 0 < k) (hN : 3 * k ≤ N) :
    ((N : ℚ) - k + 1) * (N : ℚ) * (∑ j ∈ range k, ((N - 1).choose j : ℚ)) -
      ((k : ℚ) * N - (k : ℚ) ^ 2) * mass N k =
    (k : ℚ) * (N.choose (k - 1) : ℚ) -
      ∑ j ∈ range (k - 1),
        (((k : ℚ) - j) * ((N : ℚ) - k + 1) - k) * (N.choose j : ℚ) := by
  have hN1 : 1 ≤ N := by omega
  have hA : (N : ℚ) * (∑ j ∈ range k, ((N - 1).choose j : ℚ)) =
      ∑ j ∈ range (k + 1), (j : ℚ) * (N.choose j : ℚ) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_choose_pred_q N j hN1]
    push_cast
    ring
  rw [mul_assoc, hA, mass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcomb : ∀ j ∈ range (k + 1),
      ((N : ℚ) - k + 1) * ((j : ℚ) * (N.choose j : ℚ)) -
        ((k : ℚ) * N - (k : ℚ) ^ 2) * (N.choose j : ℚ) =
      ((j : ℚ) * ((N : ℚ) - k + 1) - ((k : ℚ) * N - (k : ℚ) ^ 2)) * (N.choose j : ℚ) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hcomb]
  have hk1 : k = (k - 1) + 1 := by omega
  rw [Finset.sum_range_succ, hk1, Finset.sum_range_succ]
  have hcancel : ((N : ℚ) - ((k - 1 : ℕ) : ℚ)) * (N.choose (k - 1) : ℚ) =
      (((k - 1 : ℕ) : ℚ) + 1) * (N.choose ((k - 1) + 1) : ℚ) :=
    choose_step_q N (k - 1) (by omega)
  rw [← hk1] at hcancel ⊢
  have hkcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hkcast] at hcancel
  have htop :
      (((k - 1 : ℕ) : ℚ) * ((N : ℚ) - k + 1) - ((k : ℚ) * N - (k : ℚ) ^ 2)) *
          (N.choose (k - 1) : ℚ) +
        ((k : ℚ) * ((N : ℚ) - k + 1) - ((k : ℚ) * N - (k : ℚ) ^ 2)) * (N.choose k : ℚ) =
      (k : ℚ) * (N.choose (k - 1) : ℚ) := by
    rw [hkcast]
    linarith
  have htail :
      ∑ j ∈ range (k - 1),
        ((j : ℚ) * ((N : ℚ) - k + 1) - ((k : ℚ) * N - (k : ℚ) ^ 2)) * (N.choose j : ℚ) =
      -∑ j ∈ range (k - 1),
        (((k : ℚ) - j) * ((N : ℚ) - k + 1) - k) * (N.choose j : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [add_assoc, htop, htail]
  ring

private lemma choose_ratio_le (k N j : ℕ) (hN : 3 * k ≤ N) (hj : j < k) :
    (N.choose j : ℚ) ≤ ((k : ℚ) / ((N : ℚ) - k + 1)) * (N.choose (j + 1) : ℚ) := by
  have hM : (0 : ℚ) < (N : ℚ) - k + 1 := by
    have : (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast (show k ≤ N by omega)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  have hstep := choose_step_q N j (by omega)
  have h1 : (N : ℚ) - k + 1 ≤ (N : ℚ) - j := by
    have : ((j : ℚ) + 1) ≤ (k : ℚ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    linarith
  have h2 : (j : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast (show j + 1 ≤ k by omega)
  have hc0 : (0 : ℚ) ≤ (N.choose j : ℚ) := Nat.cast_nonneg _
  have hc1 : (0 : ℚ) ≤ (N.choose (j + 1) : ℚ) := Nat.cast_nonneg _
  nlinarith

private lemma tail_sum_bound (k N : ℕ) (hk : 2 ≤ k) (hN : 3 * k ≤ N) :
    let M : ℚ := (N : ℚ) - k + 1
    let D : ℚ := (N : ℚ) - 2 * k + 1
    let a : ℚ := M / D
    let b : ℚ := (k : ℚ) * M / D ^ 2
    ∀ m, 1 ≤ m → m ≤ k - 1 →
      ∑ j ∈ range m, (((k : ℚ) - j) * M - k) * (N.choose j : ℚ) ≤
        (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * (N.choose (m - 1) : ℚ) := by
  intro M D a b m hm1 hmk
  have hDpos : (0 : ℚ) < D := by
    dsimp [D]
    have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have hMpos : (0 : ℚ) < M := by
    dsimp [M]
    have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  induction m, hm1 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, range_one, sum_singleton, Nat.cast_zero, sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    have ha1 : (1 : ℚ) ≤ a := by
      dsimp [a, M, D]
      rw [one_le_div hDpos]
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
      linarith
    have hb0 : (0 : ℚ) ≤ b := by
      dsimp [b]
      positivity
    have hf0 : (0 : ℚ) ≤ (k : ℚ) * M - k := by
      have : (1 : ℚ) ≤ M := by
        dsimp [M]
        have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
        have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        linarith
      nlinarith
    nlinarith
  | succ m hm1 ih =>
    have hih := ih (by omega)
    rw [Finset.sum_range_succ]
    have hcoeff_nonneg : (0 : ℚ) ≤ a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M := by
      have ha0 : (0 : ℚ) ≤ a := by dsimp [a]; positivity
      have hb0 : (0 : ℚ) ≤ b := by dsimp [b]; positivity
      have hfm : (0 : ℚ) ≤ ((k : ℚ) - (m - 1 : ℕ)) * M - k := by
        have h1 : (2 : ℚ) ≤ (k : ℚ) - (m - 1 : ℕ) := by
          have : (m - 1 : ℕ) + 2 ≤ k := by omega
          have : ((m - 1 : ℕ) : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast this
          linarith
        have h2 : (k : ℚ) ≤ M := by
          dsimp [M]
          have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
          linarith
        nlinarith
      nlinarith
    have hratio : (N.choose (m - 1) : ℚ) ≤ ((k : ℚ) / M) * (N.choose m : ℚ) := by
      have h := choose_ratio_le k N (m - 1) hN (by omega)
      have hm_eq : m - 1 + 1 = m := by omega
      rwa [hm_eq] at h
    have hstep1 :
        (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * (N.choose (m - 1) : ℚ) ≤
        (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * (((k : ℚ) / M) * (N.choose m : ℚ)) :=
      mul_le_mul_of_nonneg_left hratio hcoeff_nonneg
    have hmcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    have halg :
        (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * ((k : ℚ) / M) +
          (((k : ℚ) - m) * M - k) =
        a * (((k : ℚ) - m) * M - k) + b * M := by
      rw [hmcast]
      dsimp [a, b]
      have hDne : D ≠ 0 := hDpos.ne'
      have hMne : M ≠ 0 := hMpos.ne'
      have hMD : M - (k : ℚ) = D := by dsimp [M, D]; ring
      field_simp
      nlinarith [hMD]
    have hsub : (m + 1 - 1 : ℕ) = m := by omega
    rw [hsub]
    calc
      (∑ j ∈ range m, (((k : ℚ) - j) * M - k) * (N.choose j : ℚ)) +
          (((k : ℚ) - m) * M - k) * (N.choose m : ℚ)
        ≤ (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * (N.choose (m - 1) : ℚ) +
          (((k : ℚ) - m) * M - k) * (N.choose m : ℚ) := by linarith
      _ ≤ (a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * (((k : ℚ) / M) * (N.choose m : ℚ)) +
          (((k : ℚ) - m) * M - k) * (N.choose m : ℚ) := by linarith
      _ = ((a * (((k : ℚ) - (m - 1 : ℕ)) * M - k) + b * M) * ((k : ℚ) / M) +
          (((k : ℚ) - m) * M - k)) * (N.choose m : ℚ) := by ring
      _ = (a * (((k : ℚ) - m) * M - k) + b * M) * (N.choose m : ℚ) := by rw [halg]

private lemma mass_pos (N k : ℕ) : (0 : ℚ) < mass N k := by
  unfold mass
  have hmem : (0 : ℕ) ∈ range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle : (N.choose 0 : ℚ) ≤ ∑ j ∈ range (k + 1), (N.choose j : ℚ) :=
    Finset.single_le_sum (fun j _ => Nat.cast_nonneg (N.choose j)) hmem
  simp only [Nat.choose_zero_right, Nat.cast_one] at hle
  linarith

private lemma mass_ge_top_two (N k : ℕ) (hk : 0 < k) :
    (N.choose k : ℚ) + (N.choose (k - 1) : ℚ) ≤ mass N k := by
  unfold mass
  have hk1 : k = (k - 1) + 1 := by omega
  rw [Finset.sum_range_succ, hk1, Finset.sum_range_succ, ← hk1]
  have hnonneg : (0 : ℚ) ≤ ∑ j ∈ range (k - 1), (N.choose j : ℚ) :=
    Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  linarith

private lemma poly_ineq (k D : ℚ) (hk : 0 < k) (hDk : k ≤ D) :
    (k - 1) * ((D + k) * (D * (2 * (D + k) - k) + k * (D + k))) ≤
      5 * k * (D + k + 1) * D ^ 2 := by
  have hDpos : 0 < D := lt_of_lt_of_le hk hDk
  have hdiff :
      5 * k * (D + k + 1) * D ^ 2 -
        (k - 1) * ((D + k) * (D * (2 * (D + k) - k) + k * (D + k))) =
      k * (3 * D + k) * (D - k) * (D + k) +
        5 * k * D ^ 2 + (D + k) * (2 * D ^ 2 + 2 * k * D + k ^ 2) := by
    ring
  have h1 : 0 ≤ k * (3 * D + k) * (D - k) * (D + k) := by
    have : 0 ≤ D - k := sub_nonneg.mpr hDk
    positivity
  have h2 : 0 ≤ 5 * k * D ^ 2 + (D + k) * (2 * D ^ 2 + 2 * k * D + k ^ 2) := by positivity
  linarith

private lemma tail_mul_succ_le (k N : ℕ) (hk : 2 ≤ k) (hN : 3 * k ≤ N) :
    (∑ j ∈ range (k - 1),
        (((k : ℚ) - j) * ((N : ℚ) - k + 1) - k) * (N.choose j : ℚ)) * ((N : ℚ) + 1) ≤
      5 * (k : ℚ) ^ 2 * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) := by
  set M : ℚ := (N : ℚ) - k + 1
  set D : ℚ := (N : ℚ) - 2 * k + 1
  set T2 : ℚ := ∑ j ∈ range (k - 1), (((k : ℚ) - j) * M - k) * (N.choose j : ℚ)
  have hN1pos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
  have hDpos : 0 < D := by
    dsimp [D]
    have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have htail := tail_sum_bound k N hk hN (k - 1) (by omega) le_rfl
  have hT2_le : T2 ≤ ((M / D) * (2 * M - k) + (k : ℚ) * M / D ^ 2 * M) *
      (N.choose (k - 2) : ℚ) := by
    have hkm2 : (k - 1 - 1 : ℕ) = k - 2 := by omega
    rw [hkm2] at htail
    have hk2cast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
      rw [Nat.cast_sub hk, Nat.cast_ofNat]
    rw [hk2cast] at htail
    convert htail using 2
    ring
  have hstep2 := choose_step_q N (k - 2) (by omega)
  have hk21 : k - 2 + 1 = k - 1 := by omega
  rw [hk21] at hstep2
  have hk2cast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
  rw [hk2cast] at hstep2
  have hstep1 := choose_step_q N (k - 1) (by omega)
  have hk10 : k - 1 + 1 = k := by omega
  rw [hk10] at hstep1
  have hk1cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1cast] at hstep1
  have hcomb_eq :
      (k : ℚ) * ((k : ℚ) - 1) * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) =
      ((N : ℚ) + 1) * (M + 1) * (N.choose (k - 2) : ℚ) := by
    dsimp [M]
    linear_combination -((k : ℚ) - 1) * hstep1 - ((N : ℚ) + 1) * hstep2
  have hpoly :
      ((k : ℚ) - 1) * (M * (D * (2 * M - k) + (k : ℚ) * M)) ≤
      5 * (k : ℚ) * (M + 1) * D ^ 2 := by
    have hMD : M = D + k := by dsimp [M, D]; ring
    have hDk : (k : ℚ) ≤ D := by
      dsimp [D]
      have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
      linarith
    have hk0 : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    rw [hMD]
    exact poly_ineq (k : ℚ) D hk0 hDk
  have hD2pos : 0 < D ^ 2 := sq_pos_of_pos hDpos
  have hk1pos : (0 : ℚ) < (k : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have h1 : T2 * ((N : ℚ) + 1) * ((k : ℚ) - 1) * D ^ 2 ≤
      ((k : ℚ) - 1) * (M * (D * (2 * M - k) + (k : ℚ) * M)) *
        ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right hT2_le
      (mul_nonneg (mul_nonneg hN1pos.le hk1pos.le) hD2pos.le)
    have heq :
        ((M / D) * (2 * M - k) + (k : ℚ) * M / D ^ 2 * M) * (N.choose (k - 2) : ℚ) *
          (((N : ℚ) + 1) * ((k : ℚ) - 1) * D ^ 2) =
        ((k : ℚ) - 1) * (M * (D * (2 * M - k) + (k : ℚ) * M)) *
          ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) := by
      have hDne : D ≠ 0 := hDpos.ne'
      field_simp
    linarith
  have h2 :
      ((k : ℚ) - 1) * (M * (D * (2 * M - k) + (k : ℚ) * M)) *
        ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) ≤
      5 * (k : ℚ) * (M + 1) * D ^ 2 * ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) := by
    have hc2 : 0 ≤ ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) :=
      mul_nonneg hN1pos.le (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hpoly hc2
    linarith
  have h3 :
      5 * (k : ℚ) * (M + 1) * D ^ 2 * ((N : ℚ) + 1) * (N.choose (k - 2) : ℚ) =
      5 * (k : ℚ) ^ 2 * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) *
        ((k : ℚ) - 1) * D ^ 2 := by
    linear_combination -5 * (k : ℚ) * D ^ 2 * hcomb_eq
  have h4 :
      T2 * ((N : ℚ) + 1) * (((k : ℚ) - 1) * D ^ 2) ≤
      5 * (k : ℚ) ^ 2 * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) *
        (((k : ℚ) - 1) * D ^ 2) := by
    linarith
  exact le_of_mul_le_mul_right h4 (mul_pos hk1pos hD2pos)

private lemma term_bound (k N : ℕ) (hk : 0 < k) (hN : 3 * k ≤ N) :
    |((N + 1 - k : ℕ) : ℚ) * ratio N k - ((k : ℚ) - (k : ℚ) ^ 2 / N)| ≤
      4 * (k : ℚ) ^ 2 / ((N : ℚ) * ((N : ℚ) + 1)) := by
  have hBpos : (0 : ℚ) < mass N k := mass_pos N k
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (show 0 < N by omega)
  have hN1pos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
  have hcast : ((N + 1 - k : ℕ) : ℚ) = (N : ℚ) - k + 1 := by
    have : k ≤ N + 1 := by omega
    rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, ratio]
  set A : ℚ := ∑ j ∈ range k, ((N - 1).choose j : ℚ)
  set B : ℚ := mass N k
  set diff : ℚ := ((N : ℚ) - k + 1) * (N : ℚ) * A - ((k : ℚ) * N - (k : ℚ) ^ 2) * B
  have hrewrite :
      ((N : ℚ) - k + 1) * (A / B) - ((k : ℚ) - (k : ℚ) ^ 2 / N) = diff / (B * N) := by
    dsimp [diff]
    have hBne : B ≠ 0 := hBpos.ne'
    have hNne : (N : ℚ) ≠ 0 := hNpos.ne'
    field_simp
  rw [hrewrite, abs_div, abs_of_pos (mul_pos hBpos hNpos),
    div_le_div_iff₀ (mul_pos hBpos hNpos) (mul_pos hNpos hN1pos)]
  suffices hmain : |diff| * ((N : ℚ) + 1) ≤ 4 * (k : ℚ) ^ 2 * B by
    nlinarith
  have hdiff := diff_identity k N hk hN
  change diff = _ at hdiff
  set T1 : ℚ := (k : ℚ) * (N.choose (k - 1) : ℚ)
  set T2 : ℚ := ∑ j ∈ range (k - 1),
    (((k : ℚ) - j) * ((N : ℚ) - k + 1) - k) * (N.choose j : ℚ)
  have hT2_nonneg : 0 ≤ T2 := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hjk : j < k - 1 := Finset.mem_range.mp hj
    have h1 : (2 : ℚ) ≤ (k : ℚ) - j := by
      have : j + 2 ≤ k := by omega
      have : (j : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast this
      linarith
    have h2 : (k : ℚ) ≤ (N : ℚ) - k + 1 := by
      have : 3 * (k : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
      linarith
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hc : (0 : ℚ) ≤ (N.choose j : ℚ) := Nat.cast_nonneg _
    exact mul_nonneg (by nlinarith) hc
  have hT1_id : T1 * ((N : ℚ) + 1) =
      (k : ℚ) ^ 2 * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) := by
    have hstep := choose_step_q N (k - 1) (by omega)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1] at hstep
    have hkcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hkcast] at hstep
    dsimp [T1]
    nlinarith
  have hB2 : (N.choose k : ℚ) + (N.choose (k - 1) : ℚ) ≤ B := mass_ge_top_two N k hk
  have hupper : diff * ((N : ℚ) + 1) ≤ 4 * (k : ℚ) ^ 2 * B := by
    rw [hdiff]
    have h1 : T1 * ((N : ℚ) + 1) ≤ (k : ℚ) ^ 2 * B := by
      rw [hT1_id]
      nlinarith
    have hk2B : 0 ≤ (k : ℚ) ^ 2 * B := by positivity
    nlinarith
  have hlower : -(4 * (k : ℚ) ^ 2 * B) ≤ diff * ((N : ℚ) + 1) := by
    rw [hdiff]
    by_cases hk2 : k = 1
    · have hT20 : T2 = 0 := by simp [T2, hk2]
      rw [hT20]
      have hT1_nonneg : 0 ≤ T1 := by dsimp [T1]; positivity
      have hk2B : 0 ≤ (k : ℚ) ^ 2 * B := by positivity
      nlinarith
    · have hk_ge2 : 2 ≤ k := by omega
      have hT2_bound : T2 * ((N : ℚ) + 1) ≤
          5 * (k : ℚ) ^ 2 * ((N.choose k : ℚ) + (N.choose (k - 1) : ℚ)) :=
        tail_mul_succ_le k N hk_ge2 hN
      rw [sub_mul, hT1_id]
      nlinarith
  have habs : |diff * ((N : ℚ) + 1)| ≤ 4 * (k : ℚ) ^ 2 * B := abs_le.mpr ⟨hlower, hupper⟩
  rwa [abs_mul, abs_of_pos hN1pos] at habs

end OMA.P_mo_129917

theorem OMA.solution : type_of% @OMA.S_mo_129917.main := by
  intro k n m hk hkn hnm
  have hkn' : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  rw [OMA.P_mo_129917.original_sub k n m hkn' hnm]
  have hcorr : (k : ℚ) * (m - n : ℕ) - (k : ℚ) ^ 2 * ∑ j ∈ Ico n m, (1 : ℚ) / j =
      ∑ N ∈ Ico n m, ((k : ℚ) - (k : ℚ) ^ 2 / N) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hdiv : (k : ℚ) ^ 2 * ∑ j ∈ Ico n m, (1 : ℚ) / j =
        ∑ N ∈ Ico n m, (k : ℚ) ^ 2 / N := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun N _ => by ring
    rw [hdiv]
    ring
  rw [hcorr, ← Finset.sum_sub_distrib]
  have hrhs : 4 * (k : ℚ) ^ 2 * ((1 : ℚ) / n - 1 / m) =
      ∑ N ∈ Ico n m, 4 * (k : ℚ) ^ 2 / ((N : ℚ) * ((N : ℚ) + 1)) := by
    rw [← OMA.P_mo_129917.sum_Ico_inv_mul_succ n hn0 m hnm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => by ring
  rw [hrhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun N hN => ?_
  exact OMA.P_mo_129917.term_bound k N hk (hkn.trans (Finset.mem_Ico.mp hN).1)
