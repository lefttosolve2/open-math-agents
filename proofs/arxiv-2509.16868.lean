import OMAStatements.S_arxiv_2509_16868
import Mathlib

theorem OMA.X2509.ratio (a : ℤ → ℝ) (hn : ∀ i, 0 ≤ a i) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (L R : ℤ) (hpos : ∀ j, L ≤ j → j ≤ R → 0 < a j) :
    ∀ d : ℕ, ∀ m : ℤ, L ≤ m → m + d + 1 ≤ R → a (m + d + 1) * a m ≤ a (m + 1) * a (m + d) := by
  intro d
  induction d with
  | zero => intro m _ _; simp [mul_comm]
  | succ d ih =>
    intro m hL hR
    push_cast at hR
    have h2 := ih m hL (by linarith)
    have h1 := hlc (m + d + 1)
    have hA : a (m + ((d + 1 : ℕ) : ℤ) + 1) = a (m + d + 1 + 1) := by congr 1; push_cast; ring
    have hB : a (m + ((d + 1 : ℕ) : ℤ)) = a (m + d + 1) := by congr 1; push_cast; ring
    have hC : a (m + d + 1 - 1) = a (m + d) := by congr 1; ring
    rw [hC] at h1
    rw [hA, hB]
    have hd : (0 : ℤ) ≤ d := by positivity
    have p1 : 0 < a (m + d) := hpos _ (by linarith) (by linarith)
    have : a (m + d + 1 + 1) * a m * a (m + d) ≤ a (m + 1) * a (m + d + 1) * a (m + d) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (hn m), mul_le_mul_of_nonneg_left h2 (hn (m + d + 1))]
    exact le_of_mul_le_mul_right this p1

theorem OMA.X2509.chain (a : ℤ → ℝ) (hn : ∀ i, 0 ≤ a i) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (i : ℤ) (k : ℕ) (hpos : ∀ j, i - k ≤ j → j ≤ i + k → 0 < a j) :
    ∀ t : ℕ, t ≤ k → a (i - t) * a (i + t) ≤ a i ^ 2 := by
  intro t
  induction t with
  | zero => intro _; simp [sq]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := OMA.X2509.ratio a hn hlc (i - k) (i + k) hpos (2 * t + 1) (i - t - 1)
      (by push_cast; omega) (by push_cast; omega)
    have e1 : a (i - ↑t - 1 + ((2 * t + 1 : ℕ) : ℤ) + 1) = a (i + ((t + 1 : ℕ) : ℤ)) := by
      congr 1; push_cast; ring
    have e2 : a (i - ↑t - 1 + 1) = a (i - t) := by congr 1; ring
    have e3 : a (i - ↑t - 1 + ((2 * t + 1 : ℕ) : ℤ)) = a (i + t) := by congr 1; push_cast; ring
    have e4 : a (i - ↑t - 1) = a (i - ((t + 1 : ℕ) : ℤ)) := by congr 1; push_cast; ring
    rw [e1, e2, e3, e4] at h2
    nlinarith

theorem OMA.X2509.nat (a : ℤ → ℝ) (hn : ∀ i, 0 ≤ a i) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) (i : ℤ) (K : ℕ) :
    a (i - K) * a (i + K) ≤ a i ^ 2 := by
  by_cases h0 : a (i - K) = 0
  · rw [h0, zero_mul]; positivity
  by_cases h1 : a (i + K) = 0
  · rw [h1, mul_zero]; positivity
  apply OMA.X2509.chain a hn hlc i K _ K le_rfl
  intro j hj1 hj2
  rcases eq_or_lt_of_le hj1 with h | h
  · rw [← h]; exact lt_of_le_of_ne (hn _) (Ne.symm h0)
  rcases eq_or_lt_of_le hj2 with h' | h'
  · rw [h']; exact lt_of_le_of_ne (hn _) (Ne.symm h1)
  exact lt_of_le_of_ne (hn _) (Ne.symm (hnz _ _ _ h h' h0 h1))

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hn hlc hnz i k
  rcases Int.eq_nat_or_neg k with ⟨K, rfl | rfl⟩
  · exact OMA.X2509.nat a hn hlc hnz i K
  · have := OMA.X2509.nat a hn hlc hnz i K
    rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    exact this
