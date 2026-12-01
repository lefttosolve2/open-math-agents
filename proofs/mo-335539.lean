import OMAStatements.S_mo_335539

open Polynomial

def s2FactorCoeff (i d : ℕ) : ℤ :=
  if i ∣ d then (-1 : ℤ) ^ (d / i) * (i.choose (d / i) : ℤ) else 0

def s2StepRow (i : ℕ) (row : List ℤ) : List ℤ :=
  (List.range 10).map fun k =>
    ((List.range (k + 1)).map fun a => row.getD a 0 * s2FactorCoeff i (k - a)).sum

def s2Row : ℕ → List ℤ
  | 0 => 1 :: List.replicate 9 0
  | j + 1 => s2StepRow (j + 1) (s2Row j)

lemma s2_coeff_one_sub_X_pow (n k : ℕ) :
    ((1 - X : ℤ[X]) ^ n).coeff k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  have hrewrite : (1 - X : ℤ[X]) = (-1 : ℤ[X]) * (X - 1) := by
    ring
  have hXsub : (X - 1 : ℤ[X]) = X + C (-1 : ℤ) := by
    simp [sub_eq_add_neg]
  rw [hrewrite, mul_pow, hXsub]
  have hconst : ((-1 : ℤ[X]) ^ n) = ((((-1 : ℤ) ^ n) : ℤ) : ℤ[X]) := by
    simp
  rw [hconst, Polynomial.coeff_intCast_mul, Polynomial.coeff_X_add_C_pow]
  by_cases hzero : (n.choose k : ℤ) = 0
  · simp [hzero]
  · have hklen : k ≤ n := by
      by_contra h
      have hc0n : n.choose k = 0 := Nat.choose_eq_zero_of_lt (not_le.mp h)
      have hc0z : (n.choose k : ℤ) = 0 := by exact_mod_cast hc0n
      exact hzero hc0z
    have hsign : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ k := by
      have hdecomp : n + (n - k) = k + 2 * (n - k) := by omega
      calc
        (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n + (n - k)) := by
          rw [pow_add]
        _ = (-1 : ℤ) ^ k := by
          rw [hdecomp, pow_add, (even_two_mul (n - k)).neg_one_pow, mul_one]
    calc
      ((-1 : ℤ) ^ n : ℤ) * ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) =
          ((-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ) := by ring
      _ = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by rw [hsign]

lemma s2_expand_one_sub_pow (i : ℕ) :
    Polynomial.expand ℤ i ((1 - X : ℤ[X]) ^ i) = (1 - X ^ i : ℤ[X]) ^ i := by
  rw [map_pow, map_sub, map_one, Polynomial.expand_X]

lemma s2_factor_coeff_correct (i d : ℕ) (hi : 0 < i) :
    ((1 - X ^ i) ^ i : ℤ[X]).coeff d = s2FactorCoeff i d := by
  rw [← s2_expand_one_sub_pow i, Polynomial.coeff_expand hi]
  by_cases h : i ∣ d <;> simp [s2FactorCoeff, s2_coeff_one_sub_X_pow, h]

lemma s2StepRow_getD (i : ℕ) (row : List ℤ) (k : ℕ) (hk : k < 10) :
    (s2StepRow i row).getD k 0 =
      ((List.range (k + 1)).map fun a => row.getD a 0 * s2FactorCoeff i (k - a)).sum := by
  simp [s2StepRow, hk]

lemma s2_prod_coeff_eq_row_getD : ∀ j, j ≤ 9 → ∀ k, k < 10 →
    (∏ i ∈ Finset.Icc 1 j, (1 - X ^ i) ^ i : ℤ[X]).coeff k = (s2Row j).getD k 0 := by
  intro j
  induction j with
  | zero =>
      intro _ k hk
      rw [Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1)]
      have hk0 : 0 ≤ k := Nat.zero_le k
      have hk9 : k ≤ 9 := Nat.le_of_lt_succ hk
      interval_cases k <;> simp [s2Row, Polynomial.coeff_one]
  | succ j ih =>
      intro hj k hk
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      change _ = (s2StepRow (j + 1) (s2Row j)).getD k 0
      rw [s2StepRow_getD (j + 1) (s2Row j) k hk]
      change _ = ∑ a ∈ Finset.range (k + 1),
        (s2Row j).getD a 0 * s2FactorCoeff (j + 1) (k - a)
      apply Finset.sum_congr rfl
      intro a ha
      have ha10 : a < 10 := by
        rw [Finset.mem_range] at ha
        omega
      rw [ih (by omega) a ha10]
      rw [s2_factor_coeff_correct (j + 1) (k - a) (by omega)]

set_option maxRecDepth 100000 in
lemma s2Row_nine : s2Row 9 = [1, -1, -2, -1, 0, 4, 4, 7, 3, -2] := by
  decide

lemma s2_one_sub_X_pow_pow_eq_one_add_X_pow_mul (m i : ℕ) :
    ∃ r : ℤ[X], (1 - X ^ i) ^ m = 1 + X ^ i * r := by
  induction m with
  | zero =>
      exact ⟨0, by simp⟩
  | succ m ih =>
      rcases ih with ⟨r, hr⟩
      refine ⟨r - 1 - X ^ i * r, ?_⟩
      calc
        (1 - X ^ i) ^ (m + 1) = (1 - X ^ i) ^ m * (1 - X ^ i) := by rw [pow_succ]
        _ = (1 + X ^ i * r) * (1 - X ^ i) := by rw [hr]
        _ = 1 + X ^ i * (r - 1 - X ^ i * r) := by ring

lemma s2_coeff_mul_one_sub_X_pow_pow_of_lt (p : ℤ[X]) {k i m : ℕ} (hki : k < i) :
    (p * (1 - X ^ i) ^ m).coeff k = p.coeff k := by
  rcases s2_one_sub_X_pow_pow_eq_one_add_X_pow_mul m i with ⟨r, hr⟩
  rw [hr]
  have hzero : (p * (X ^ i * r)).coeff k = 0 := by
    have hrewrite : p * (X ^ i * r) = (p * r) * X ^ i := by ring
    rw [hrewrite, Polynomial.coeff_mul_X_pow', if_neg (not_le_of_gt hki)]
  rw [mul_add, mul_one, coeff_add, hzero, add_zero]

lemma s2_coeff_mul_prod_one_sub_X_pow_pow_of_forall_lt (s : Finset ℕ) {k : ℕ}
    (hs : ∀ i ∈ s, k < i) :
    ∀ p : ℤ[X], (p * ∏ i ∈ s, (1 - X ^ i) ^ i).coeff k = p.coeff k := by
  induction s using Finset.induction_on with
  | empty =>
      intro p
      simp
  | insert a s ha ih =>
      intro p
      have hka : k < a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, k < i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, ← mul_assoc, ih hs']
      exact s2_coeff_mul_one_sub_X_pow_pow_of_lt p hka

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  have hsplit :
      (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]) =
        (∏ i ∈ Finset.Icc 1 9, (1 - X ^ i) ^ i : ℤ[X]) *
          ∏ i ∈ Finset.Icc 10 N, (1 - X ^ i) ^ i := by
    calc
      (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]) =
          ∏ i ∈ Finset.Ico 1 (N + 1), (1 - X ^ i) ^ i := by
          rw [Finset.Ico_add_one_right_eq_Icc]
      _ = (∏ i ∈ Finset.Ico 1 (9 + 1), (1 - X ^ i) ^ i : ℤ[X]) *
            ∏ i ∈ Finset.Ico (9 + 1) (N + 1), (1 - X ^ i) ^ i := by
          exact (Finset.prod_Ico_consecutive (fun i => (1 - X ^ i : ℤ[X]) ^ i)
            (by omega : 1 ≤ 9 + 1) (by omega : 9 + 1 ≤ N + 1)).symm
      _ = (∏ i ∈ Finset.Icc 1 9, (1 - X ^ i) ^ i : ℤ[X]) *
            ∏ i ∈ Finset.Icc 10 N, (1 - X ^ i) ^ i := by
          rw [Finset.Ico_add_one_right_eq_Icc 1 9,
            Finset.Ico_add_one_right_eq_Icc (9 + 1) N]
  rw [hsplit]
  have hhigh : ∀ i ∈ Finset.Icc 10 N, k < i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  rw [s2_coeff_mul_prod_one_sub_X_pow_pow_of_forall_lt (Finset.Icc 10 N) hhigh
    (∏ i ∈ Finset.Icc 1 9, (1 - X ^ i) ^ i : ℤ[X])]
  rw [s2_prod_coeff_eq_row_getD 9 (le_refl 9) k (by omega : k < 10)]
  rw [s2Row_nine]
  rfl
