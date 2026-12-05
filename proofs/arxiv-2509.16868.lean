import OMAStatements.S_arxiv_2509_16868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a hnn hlc hint
  have Q : ∀ d : ℕ, ∀ m n : ℤ, n = m + d → a (m - 1) * a (n + 1) ≤ a m * a n := by
    intro d
    induction d with
    | zero =>
      intro m n hn
      have hnm : n = m := by simpa using hn
      subst hnm
      have h := hlc n
      rw [sq] at h
      exact h
    | succ d ih =>
      intro m n hn
      have hn' : n - 1 = m + d := by push_cast at hn; linarith
      have h1 := ih m (n - 1) hn'
      rw [show n - 1 + 1 = n by ring] at h1
      have h2 := hlc n
      by_cases hz1 : a (m - 1) = 0
      · rw [hz1, zero_mul]; exact mul_nonneg (hnn _) (hnn _)
      by_cases hz2 : a (n + 1) = 0
      · rw [hz2, mul_zero]; exact mul_nonneg (hnn _) (hnn _)
      have hn0 : a n ≠ 0 := hint (m - 1) n (n + 1) (by omega) (by omega) hz1 hz2
      have hn1 : a (n - 1) ≠ 0 :=
        hint (m - 1) (n - 1) (n + 1) (by omega) (by omega) hz1 hz2
      have hp0 : 0 < a n := lt_of_le_of_ne (hnn _) (Ne.symm hn0)
      have hp1 : 0 < a (n - 1) := lt_of_le_of_ne (hnn _) (Ne.symm hn1)
      have key : (a (m - 1) * a (n + 1)) * (a (n - 1) * a n) ≤
          (a m * a n) * (a (n - 1) * a n) := by
        calc (a (m - 1) * a (n + 1)) * (a (n - 1) * a n)
            = (a (m - 1) * a n) * (a (n - 1) * a (n + 1)) := by ring
          _ ≤ (a (m - 1) * a n) * a n ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg (hnn _) (hnn _))
          _ ≤ (a m * a (n - 1)) * a n ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (a m * a n) * (a (n - 1) * a n) := by ring
      exact le_of_mul_le_mul_right key (mul_pos hp1 hp0)
  have P : ∀ k : ℕ, ∀ i : ℤ, a (i - k) * a (i + k) ≤ a i ^ 2 := by
    intro k
    induction k with
    | zero => intro i; simp [sq]
    | succ k ih =>
      intro i
      have h1 := Q (2 * k) (i - k) (i + k) (by push_cast; ring)
      have h2 := ih i
      have e1 : i - (k : ℤ) - 1 = i - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : i + (k : ℤ) + 1 = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2] at h1
      exact h1.trans h2
  intro i k
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact P n i
  · have h := P n i
    rw [mul_comm, show i + -(n : ℤ) = i - n by ring, show i - -(n : ℤ) = i + n by ring]
    exact h
