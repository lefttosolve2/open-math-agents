import OMAReductions.R_oeis_a329107_R1

-- Step oeis-a329107.R1.H2: hypothesis H2 of reduction oeis-a329107.R1
-- Credit: @pankajarm (maha1). (Uses the 10^k / 11^k coefficient bound and n >= 8 invariant
-- from desk notes by @follperson and @i-qedaudit.)

open Polynomial OMA.S_oeis_a329107

private def triStep (b c : ℤ) (row : List ℤ) : List ℤ :=
  (List.range (row.length + 2)).map fun j =>
    (if 2 ≤ j then row.getD (j - 2) 0 else 0) +
    (if 1 ≤ j then row.getD (j - 1) 0 else 0) * b +
    row.getD j 0 * c

private def triRow (b c : ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => triStep b c (triRow b c k)

private lemma getD_triStep (b c : ℤ) (row : List ℤ) (j : ℕ) :
    (triStep b c row).getD j 0 =
      (if 2 ≤ j then row.getD (j - 2) 0 else 0) +
      (if 1 ≤ j then row.getD (j - 1) 0 else 0) * b +
      row.getD j 0 * c := by
  unfold triStep
  by_cases hj : j < row.length + 2
  · simp [List.getD_eq_getElem?_getD, hj]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have h0 : row.getD j 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h1 : row.getD (j - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
    have h2 : row.getD (j - 2) 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h0, h1, h2]
    simp

private lemma coeff_pow_eq_triRow (b c : ℤ) (k j : ℕ) :
    ((X ^ 2 + C b * X + C c) ^ k).coeff j = (triRow b c k).getD j 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [triRow]
    | succ j => simp [triRow, Polynomial.coeff_one]
  | succ k ih =>
    let p := (X ^ 2 + C b * X + C c) ^ k
    have hmul : p * (X ^ 2 + C b * X + C c) =
        p * X ^ 2 + (p * X ^ 1) * C b + p * C c := by ring
    rw [pow_succ, hmul, triRow, getD_triStep]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', p, ih]

private lemma T_eq_triRow (k : ℕ) (b c : ℤ) : T k b c = (triRow b c k).getD k 0 :=
  coeff_pow_eq_triRow b c k k

private lemma abs_coeff_pow_le (b c : ℤ) (k j : ℕ) :
    |((X ^ 2 + C b * X + C c) ^ k).coeff j| ≤ (1 + |b| + |c|) ^ k := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one]
  | succ k ih =>
    let p := (X ^ 2 + C b * X + C c) ^ k
    have hmul : p * (X ^ 2 + C b * X + C c) =
        p * X ^ 2 + (p * X ^ 1) * C b + p * C c := by ring
    rw [pow_succ, hmul]
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', p]
    have hM : (0 : ℤ) ≤ (1 + |b| + |c|) ^ k := by positivity
    have h1 : |(if 2 ≤ j then p.coeff (j - 2) else 0)| ≤ (1 + |b| + |c|) ^ k := by
      split_ifs
      · exact ih (j - 2)
      · simpa using hM
    have h2 : |(if 1 ≤ j then p.coeff (j - 1) else 0) * b| ≤ (1 + |b| + |c|) ^ k * |b| := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg b)
      split_ifs
      · exact ih (j - 1)
      · simpa using hM
    have h3 : |p.coeff j * c| ≤ (1 + |b| + |c|) ^ k * |c| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ih j) (abs_nonneg c)
    have htri : |(if 2 ≤ j then p.coeff (j - 2) else 0) +
        (if 1 ≤ j then p.coeff (j - 1) else 0) * b + p.coeff j * c| ≤
        |(if 2 ≤ j then p.coeff (j - 2) else 0)| +
        |(if 1 ≤ j then p.coeff (j - 1) else 0) * b| + |p.coeff j * c| := by
      refine (abs_add_le _ _).trans ?_
      linarith [abs_add_le (if 2 ≤ j then p.coeff (j - 2) else 0)
        ((if 1 ≤ j then p.coeff (j - 1) else 0) * b)]
    have hpow : (1 + |b| + |c|) ^ k * (1 + |b| + |c|) =
        (1 + |b| + |c|) ^ k + (1 + |b| + |c|) ^ k * |b| + (1 + |b| + |c|) ^ k * |c| := by ring
    rw [pow_succ (1 + |b| + |c|) k, hpow]
    linarith

private lemma abs_T_8_1_le (k : ℕ) : |T k 8 1| ≤ 10 ^ k := by
  have h := abs_coeff_pow_le 8 1 k k
  rw [show (1 + |(8 : ℤ)| + |(1 : ℤ)| : ℤ) = 10 by decide] at h
  exact h

private lemma abs_T_5_neg5_le (k : ℕ) : |T k 5 (-5)| ≤ 11 ^ k := by
  have h := abs_coeff_pow_le 5 (-5) k k
  rw [show (1 + |(5 : ℤ)| + |(-5 : ℤ)| : ℤ) = 11 by decide] at h
  exact h

private def exactNum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n,
    ((840 * (k : ℤ) + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) *
      (triRow 8 1 k).getD k 0 * (triRow 5 (-5) k).getD k 0 ^ 2)

private lemma exactNum_eq_sum (n : ℕ) :
    (∑ k ∈ Finset.range n,
      ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ)) =
      exactNum n := by
  unfold exactNum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T_eq_triRow k 8 1, T_eq_triRow k 5 (-5)]

private lemma exactNum_succ (n : ℕ) :
    exactNum (n + 1) =
      2430 * exactNum n +
      (840 * (n : ℤ) + 197) * (-1 : ℤ) ^ n * T n 8 1 * T n 5 (-5) ^ 2 := by
  rw [← exactNum_eq_sum, ← exactNum_eq_sum, Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hexp : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  · simp

private lemma initial_bounds :
    (∀ n : Fin 9, 0 < n.val → 0 < exactNum n.val) ∧
    9 * (1210 : ℤ) ^ 8 ≤ exactNum 8 := by
  decide

private lemma exactNum_ge_invariant (n : ℕ) (hn : 8 ≤ n) :
    ((n : ℤ) + 1) * 1210 ^ n ≤ exactNum n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa using initial_bounds.2
  | succ n hn ih =>
    rw [exactNum_succ n]
    have hT1 : |T n 8 1| ≤ 10 ^ n := abs_T_8_1_le n
    have hT2 : |T n 5 (-5)| ≤ 11 ^ n := abs_T_5_neg5_le n
    have hT2sq : T n 5 (-5) ^ 2 ≤ (11 ^ n) ^ 2 := by
      have : |T n 5 (-5)| ^ 2 ≤ (11 ^ n) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hT2 2
      simpa [sq_abs] using this
    have hprod : |T n 8 1 * T n 5 (-5) ^ 2| ≤ 1210 ^ n := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (T n 5 (-5)))]
      calc
        |T n 8 1| * T n 5 (-5) ^ 2 ≤ 10 ^ n * (11 ^ n) ^ 2 :=
          mul_le_mul hT1 hT2sq (sq_nonneg _) (by positivity)
        _ = 1210 ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
          norm_num
    have hterm_abs :
        |(840 * (n : ℤ) + 197) * (-1 : ℤ) ^ n * T n 8 1 * T n 5 (-5) ^ 2| ≤
          (840 * (n : ℤ) + 197) * 1210 ^ n := by
      rw [mul_assoc ((840 * (n : ℤ) + 197) * (-1 : ℤ) ^ n), abs_mul, abs_mul, abs_pow]
      have hlin : (0 : ℤ) ≤ 840 * (n : ℤ) + 197 := by positivity
      rw [abs_of_nonneg hlin]
      simp only [abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left hprod hlin
    have hterm_lo : -((840 * (n : ℤ) + 197) * 1210 ^ n) ≤
        (840 * (n : ℤ) + 197) * (-1 : ℤ) ^ n * T n 8 1 * T n 5 (-5) ^ 2 :=
      (abs_le.mp hterm_abs).1
    have h1210 : (0 : ℤ) ≤ 1210 ^ n := by positivity
    have hstep : ((n + 1 : ℕ) + 1 : ℤ) * 1210 ^ (n + 1) ≤
        2430 * (((n : ℤ) + 1) * 1210 ^ n) - (840 * (n : ℤ) + 197) * 1210 ^ n := by
      push_cast
      rw [pow_succ]
      have hcoef : (n : ℤ) * 1210 + 2 * 1210 ≤ 2430 * ((n : ℤ) + 1) - (840 * (n : ℤ) + 197) := by
        omega
      nlinarith
    linarith

theorem OMA.solution : OMA.R_oeis_a329107_R1.H2 := by
  intro n hn
  rw [exactNum_eq_sum]
  by_cases h8 : n < 9
  · exact initial_bounds.1 ⟨n, h8⟩ (show 0 < n by omega)
  · have hinv := exactNum_ge_invariant n (by omega)
    have hpos : (0 : ℤ) < ((n : ℤ) + 1) * 1210 ^ n := by positivity
    linarith
