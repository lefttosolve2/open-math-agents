import OMAStatements.S_arxiv_2509_16868
import Mathlib

namespace Ax250916868

theorem Q (a : ℤ → ℝ) (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2) :
    ∀ d : ℕ, ∀ m : ℤ, (∀ j, m - 1 ≤ j → j ≤ m + d + 1 → 0 < a j) →
      a (m - 1) * a (m + d + 1) ≤ a m * a (m + d) := by
  intro d
  induction d with
  | zero =>
    intro m _
    have h := hlc m
    rw [sq] at h
    simp only [Nat.cast_zero, add_zero]
    exact h
  | succ d ih =>
    intro m hpos
    have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    have h1 := ih m (fun j hj1 hj2 => hpos j hj1 (by push_cast; linarith))
    have h2 := hlc (m + d + 1)
    have e1 : m + (d : ℤ) + 1 - 1 = m + d := by ring
    have e2 : m + ((d + 1 : ℕ) : ℤ) = m + d + 1 := by push_cast; ring
    rw [e1] at h2
    rw [e2]
    have p1 : 0 < a (m + d) := hpos _ (by linarith) (by push_cast; linarith)
    have p2 : 0 < a (m + d + 1) := hpos _ (by linarith) (by push_cast; linarith)
    have p3 : 0 < a (m - 1) := hpos _ le_rfl (by push_cast; linarith)
    have h3 : a (m - 1) * a (m + d + 1 + 1) * a (m + d)
        ≤ a m * a (m + d + 1) * a (m + d) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 p3.le, mul_le_mul_of_nonneg_right h1 p2.le]
    exact le_of_mul_le_mul_right h3 p1

theorem main_nat (a : ℤ → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    ∀ k : ℕ, ∀ i : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro i
    simp only [Nat.cast_zero, sub_zero, add_zero]
    exact le_of_eq (by ring)
  | succ k ih =>
    intro i
    have e1 : i - ((k + 1 : ℕ) : ℤ) = i - k - 1 := by push_cast; ring
    have e2 : i + ((k + 1 : ℕ) : ℤ) = i - k + ((2 * k : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e1, e2]
    by_cases hz1 : a (i - k - 1) = 0
    · rw [hz1, zero_mul]
      positivity
    by_cases hz2 : a (i - k + ((2 * k : ℕ) : ℤ) + 1) = 0
    · rw [hz2, mul_zero]
      positivity
    have hpos : ∀ j, i - k - 1 ≤ j → j ≤ i - k + ((2 * k : ℕ) : ℤ) + 1 → 0 < a j := by
      intro j hj1 hj2
      have hne : a j ≠ 0 := by
        rcases eq_or_lt_of_le hj1 with h | h
        · rw [← h]
          exact hz1
        rcases eq_or_lt_of_le hj2 with h' | h'
        · rw [h']
          exact hz2
        · exact hnz _ _ _ h h' hz1 hz2
      exact lt_of_le_of_ne (h0 j) (Ne.symm hne)
    have hq := Q a hlc (2 * k) (i - k) hpos
    have e3 : i - (k : ℤ) + ((2 * k : ℕ) : ℤ) = i + k := by push_cast; ring
    have hih := ih i
    rw [e3] at hq ⊢
    linarith

theorem main' (a : ℤ → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hnz : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) (i k : ℤ) :
    a (i - k) * a (i + k) ≤ a i ^ 2 := by
  rcases le_total 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact main_nat a h0 hlc hnz n i
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk)
    have h := main_nat a h0 hlc hnz n i
    have e1 : i - k = i + n := by rw [← hn]; ring
    have e2 : i + k = i - n := by rw [← hn]; ring
    rw [e1, e2, mul_comm]
    exact h

end Ax250916868

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := fun a h0 hlc hnz i k => Ax250916868.main' a h0 hlc hnz i k
