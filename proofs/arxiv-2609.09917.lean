import OMAStatements.S_arxiv_2609_09917

open Finset fwdDiff

lemma key_sum (m : ℕ) :
    ∑ k ∈ range (m+1), (-1:ℤ)^k * ((m+3).choose k : ℤ) * (((m+2-k).choose 2 : ℕ) : ℤ)
      = (-1)^m := by
  set f : ℕ → ℤ := (fun x => (x.choose 2 : ℤ)) + (-1 : ℤ) • (fun x => (x.choose 1 : ℤ))
    + (fun x => (x.choose 0 : ℤ)) with hf
  have h0 : (fwdDiff 1)^[m+3] f 0 = 0 := by
    rw [hf, fwdDiff_iter_add, fwdDiff_iter_add, fwdDiff_iter_const_smul]
    simp only [Pi.add_apply, Pi.smul_apply, fwdDiff_iter_choose_zero]
    simp
  rw [fwdDiff_iter_eq_sum_shift, ← sum_range_reflect] at h0
  simp only [sum_range_succ] at h0
  rw [show m + 3 + 1 - 1 - (m+1) = 2 by omega, show m + 3 + 1 - 1 - (m+2) = 1 by omega,
    show m + 3 + 1 - 1 - (m+3) = 0 by omega] at h0
  rw [← sub_eq_zero, ← h0]
  simp only [← sum_range_succ]
  have hf1 : ∀ j : ℕ, f (j+1) = ((j.choose 2 : ℕ) : ℤ) := by
    intro j
    simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.choose_succ_succ, Nat.choose_zero_right,
      Nat.choose_one_right]
    push_cast; ring
  have hs : ∀ k ∈ range (m+1), ((-1:ℤ) ^ (m + 3 - (m + 3 + 1 - 1 - k)) *
      ((m + 3).choose (m + 3 + 1 - 1 - k) : ℤ)) • f (0 + (m + 3 + 1 - 1 - k) • 1)
      = (-1:ℤ)^k * ((m+3).choose k : ℤ) * (((m+2-k).choose 2 : ℕ) : ℤ) := by
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    rw [show m + 3 + 1 - 1 - k = (m+2-k) + 1 by omega, show m + 3 - ((m+2-k)+1) = k by omega,
      zero_add, smul_eq_mul, smul_eq_mul, mul_one, hf1, show (m+2-k)+1 = m+3-k by omega,
      Nat.choose_symm (by omega)]
  conv_rhs => rw [sum_congr rfl hs]
  simp [hf]
  ring

lemma term_id (a b k : ℕ) (hb : 0 < b) :
    (2 * b + k - 1).choose k * (2 * a + 2 * b + 2).choose (2 * b + k - 1)
      = (2 * a + 2 * b + 2).choose (2 * b - 1) * (2 * a + 3).choose k := by
  have h1 : (2 * b + k - 1).choose k = (2 * b + k - 1).choose (2 * b - 1) := by
    rw [Nat.choose_symm_of_eq_add]; omega
  rw [h1, mul_comm, Nat.choose_mul (by omega)]
  congr 2 <;> omega

lemma choose_two_eq (n : ℕ) : 2 * (n.choose 2) = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917.main := by
  intro a b ha hb
  have ht : ∀ k, ((2 * b + k - 1).choose k : ℤ) * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)
      = ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℤ) * ((2 * a + 3).choose k : ℤ) := by
    intro k; exact_mod_cast term_id a b k hb
  set T : ℤ := ((2 * a + 2 * b + 2).choose (2 * b - 1) : ℤ)
  have hL : ∀ k, ((2 * b + k - 1).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)
      = T * (((2 * a + 3).choose k : ℤ) * ((2 * a + (2 - k)).choose (2 - k) : ℤ) * (-1) ^ k) := by
    intro k; linear_combination (((2 * a + (2 - k)).choose (2 - k) : ℤ) * (-1) ^ k) * ht k
  have hR : ∀ k ∈ range (2 * a + 1), ((2 * b + k - 1).choose k : ℤ) * ((2 + (2 * a - k)).choose (2 * a - k) : ℤ) *
        (-1) ^ k * ((2 * a + 2 * b + 2).choose (2 * b + k - 1) : ℤ)
      = T * ((-1:ℤ)^k * ((2 * a + 3).choose k : ℤ) * (((2 * a + 2 - k).choose 2 : ℕ) : ℤ)) := by
    intro k hk
    have hk' : k ≤ 2 * a := by simp at hk; omega
    rw [show 2 + (2 * a - k) = 2 * a + 2 - k by omega, Nat.choose_symm_of_eq_add (by omega : 2 * a + 2 - k = 2 * a - k + 2)]
    linear_combination ((((2 * a + 2 - k).choose 2 : ℕ) : ℤ) * (-1) ^ k) * ht k
  rw [sum_congr rfl hR, ← mul_sum, key_sum, sum_congr rfl (fun k _ => hL k), ← mul_sum]
  rw [pow_mul, neg_one_sq, one_pow]
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  have e1 := choose_two_eq (2 * a + 2)
  have e2 := choose_two_eq (2 * a + 3)
  rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega] at e1
  rw [show 2 * a + 3 - 1 = 2 * a + 2 by omega] at e2
  have e1' : (2 : ℤ) * ((2 * a + 2).choose 2 : ℕ) = (2 * a + 2) * (2 * a + 1) := by exact_mod_cast e1
  have e2' : (2 : ℤ) * ((2 * a + 3).choose 2 : ℕ) = (2 * a + 3) * (2 * a + 2) := by exact_mod_cast e2
  push_cast at *
  have hin : (((2 * a + 2).choose 2 : ℕ) : ℤ) + -((2 * (a:ℤ) + 3) * (2 * a + 1)) + (((2 * a + 3).choose 2 : ℕ) : ℤ) = 1 := by
    linarith
  rw [hin, mul_one]
