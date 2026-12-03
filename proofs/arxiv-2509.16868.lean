import OMAStatements.S_arxiv_2509_16868

namespace OMA.P_arxiv_2509_16868

open OMA.S_arxiv_2509_16868

private lemma log_concave_step (a : ℤ → ℝ) (hnn : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    ∀ (d : ℕ) (j : ℤ), a (j - 1) * a (j + d + 1) ≤ a j * a (j + d) := by
  intro d
  induction d with
  | zero =>
    intro j
    simpa [sq] using hlc j
  | succ d ih =>
    intro j
    by_cases h1 : a (j - 1) = 0
    · rw [h1, zero_mul]
      exact mul_nonneg (hnn _) (hnn _)
    by_cases h2 : a (j + (d + 1 : ℕ) + 1) = 0
    · rw [h2, mul_zero]
      exact mul_nonneg (hnn _) (hnn _)
    have hmid_ne : a (j + d + 1) ≠ 0 :=
      hnz (j - 1) (j + d + 1) (j + (d + 1 : ℕ) + 1) (by omega) (by omega) h1 h2
    have hmid_pos : 0 < a (j + d + 1) := lt_of_le_of_ne (hnn _) hmid_ne.symm
    have hprev_ne : a (j + d) ≠ 0 :=
      hnz (j - 1) (j + d) (j + (d + 1 : ℕ) + 1) (by omega) (by omega) h1 h2
    have hprev_pos : 0 < a (j + d) := lt_of_le_of_ne (hnn _) hprev_ne.symm
    have hih : a (j - 1) * a (j + d + 1) ≤ a j * a (j + d) := ih j
    have hloc : a (j + d) * a (j + (d + 1 : ℕ) + 1) ≤ a (j + d + 1) ^ 2 := by
      have := hlc (j + d + 1)
      have heq1 : j + d + 1 - 1 = j + d := by omega
      have heq2 : j + d + 1 + 1 = j + (d + 1 : ℕ) + 1 := by omega
      rwa [heq1, heq2] at this
    have hprod : (a (j - 1) * a (j + d + 1)) * (a (j + d) * a (j + (d + 1 : ℕ) + 1)) ≤
        (a j * a (j + d)) * a (j + d + 1) ^ 2 :=
      mul_le_mul hih hloc (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))
    have hfac_pos : 0 < a (j + d) * a (j + d + 1) := mul_pos hprev_pos hmid_pos
    have hrew : (a (j - 1) * a (j + (d + 1 : ℕ) + 1)) * (a (j + d) * a (j + d + 1)) ≤
        (a j * a (j + (d + 1 : ℕ))) * (a (j + d) * a (j + d + 1)) := by
      have heq : j + (d + 1 : ℕ) = j + d + 1 := by omega
      rw [heq] at hprod ⊢
      rw [sq] at hprod
      linarith
    exact le_of_mul_le_mul_right hrew hfac_pos

private lemma log_concave_nat (a : ℤ → ℝ) (hnn : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    ∀ (k : ℕ) (i : ℤ), a (i - k) * a (i + k) ≤ a i ^ 2 := by
  intro k
  induction k with
  | zero => intro i; simp [sq]
  | succ k ih =>
    intro i
    have hstep := log_concave_step a hnn hlc hnz (2 * k) (i - k)
    have h1 : i - k - 1 = i - (k + 1 : ℕ) := by omega
    have h2 : i - k + (2 * k : ℕ) + 1 = i + (k + 1 : ℕ) := by omega
    have h3 : i - k + (2 * k : ℕ) = i + k := by omega
    rw [h1, h2, h3] at hstep
    exact hstep.trans (ih i)

theorem solution : ∀ a : ℤ → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) →
    (∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) →
    ∀ i k : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by
  intro a hnn hlc hnz i k
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    exact log_concave_nat a hnn hlc hnz k i
  · have hnk : 0 ≤ -k := by omega
    lift -k to ℕ using hnk with m hm
    have hk_eq : k = -(m : ℤ) := by omega
    rw [hk_eq, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact log_concave_nat a hnn hlc hnz m i

end OMA.P_arxiv_2509_16868

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := OMA.P_arxiv_2509_16868.solution
