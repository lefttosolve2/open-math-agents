import OMAStatements.S_mo_487937

namespace OMA_mo_487937_Proof

open OMA.S_mo_487937 Polynomial

private lemma sum_choose_diag :
    ∀ n m : ℕ, ∑ r ∈ Finset.range (n + 1), (r + m).choose (2 * m) =
      (n + m + 1).choose (2 * m + 1)
  | 0, m => by
      simp only [Finset.sum_range_one, zero_add]
      cases m with
      | zero => simp
      | succ m' =>
          have h1 : m' + 1 < 2 * (m' + 1) := by omega
          have h2 : m' + 1 + 1 < 2 * (m' + 1) + 1 := by omega
          rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
  | n + 1, m => by
      rw [Finset.sum_range_succ, sum_choose_diag n m]
      have h1 : n + 1 + m = n + m + 1 := by omega
      rw [h1, Nat.choose_succ_succ (n + m + 1) (2 * m)]
      have h2 : (2 * m).succ = 2 * m + 1 := rfl
      rw [h2]
      omega

private lemma sum_weighted_choose :
    ∀ i m : ℕ, ∑ r ∈ Finset.range (i + 1), (i + 1 - r) * (r + m).choose (2 * m) =
      (i + m + 2).choose (2 * m + 2)
  | 0, m => by
      simp only [Finset.sum_range_one, tsub_zero, one_mul, zero_add]
      cases m with
      | zero => simp
      | succ m' =>
          have h1 : m' + 1 < 2 * (m' + 1) := by omega
          have h2 : m' + 1 + 2 < 2 * (m' + 1) + 2 := by omega
          rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
  | i + 1, m => by
      rw [Finset.sum_range_succ]
      have hsub : i + 1 + 1 - (i + 1) = 1 := by omega
      rw [hsub, one_mul]
      have hsplit : ∑ r ∈ Finset.range (i + 1), (i + 1 + 1 - r) * (r + m).choose (2 * m) =
          ∑ r ∈ Finset.range (i + 1),
            ((i + 1 - r) * (r + m).choose (2 * m) + (r + m).choose (2 * m)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have heq : i + 1 + 1 - r = (i + 1 - r) + 1 := by omega
        rw [heq, add_mul, one_mul]
      rw [hsplit, Finset.sum_add_distrib, sum_weighted_choose i m]
      have hdiag : ∑ r ∈ Finset.range (i + 1), (r + m).choose (2 * m) +
          (i + 1 + m).choose (2 * m) = (i + m + 2).choose (2 * m + 1) := by
        rw [← Finset.sum_range_succ, sum_choose_diag (i + 1) m]
        have hm : i + 1 + m + 1 = i + m + 2 := by omega
        rw [hm]
      rw [add_assoc, hdiag]
      have hs : i + 1 + m + 2 = (i + m + 2) + 1 := by omega
      rw [hs, Nat.choose_succ_succ (i + m + 2) (2 * m + 1)]
      have h2 : (2 * m + 1).succ = 2 * m + 2 := rfl
      rw [h2]
      omega

private lemma coeff_rho (n : ℕ) :
    ∀ k : ℕ, (rho n).coeff k = ((n + k).choose (2 * k) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
        rw [rho, coeff_one]
        cases k with
        | zero => simp
        | succ k' =>
            have hlt : k' + 1 < 2 * (k' + 1) := by omega
            rw [if_neg (Nat.succ_ne_zero k'), zero_add, Nat.choose_eq_zero_of_lt hlt]
            simp
    | succ i =>
        cases k with
        | zero =>
            rw [rho, coeff_add, coeff_one, if_pos rfl, finsetSum_coeff]
            have hzero : ∀ j : Fin (i + 1),
                (C (((j : ℕ) : ℤ) + 1) * X * rho (i - (j : ℕ))).coeff 0 = 0 := by
              intro j
              rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
            simp_rw [hzero]
            simp
        | succ k' =>
            rw [rho, coeff_add, coeff_one, if_neg (Nat.succ_ne_zero k'), zero_add,
              finsetSum_coeff]
            have hterm : ∀ j : Fin (i + 1),
                (C (((j : ℕ) : ℤ) + 1) * X * rho (i - (j : ℕ))).coeff (k' + 1) =
                  (((j : ℕ) : ℤ) + 1) * (((i - (j : ℕ) + k').choose (2 * k') : ℕ) : ℤ) := by
              intro j
              rw [mul_assoc, coeff_C_mul, coeff_X_mul]
              have hj : i - (j : ℕ) < i + 1 := by omega
              rw [ih (i - (j : ℕ)) hj k']
            simp_rw [hterm]
            norm_cast
            rw [Fin.sum_univ_eq_sum_range (fun j => (j + 1) * (i - j + k').choose (2 * k'))]
            have hrefl : ∑ j ∈ Finset.range (i + 1), (j + 1) * (i - j + k').choose (2 * k') =
                ∑ r ∈ Finset.range (i + 1), (i + 1 - r) * (r + k').choose (2 * k') := by
              have h := Finset.sum_range_reflect
                (fun r => (i + 1 - r) * (r + k').choose (2 * k')) (i + 1)
              rw [← h]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              have h1 : i + 1 - (i + 1 - 1 - j) = j + 1 := by omega
              have h2 : i + 1 - 1 - j = i - j := by omega
              rw [h1, h2]
            rw [hrefl, sum_weighted_choose i k']
            have hk : i + 1 + (k' + 1) = i + k' + 2 := by omega
            have h2k : 2 * (k' + 1) = 2 * k' + 2 := by omega
            rw [hk, h2k]

end OMA_mo_487937_Proof

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n k
  exact OMA_mo_487937_Proof.coeff_rho n k
