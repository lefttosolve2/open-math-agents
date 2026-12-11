import OMAStatements.S_oeis_a132827
import Mathlib

-- Disproof at i = 4, j = 0: a 14 = 6, but f takes 3, 6 and then values of at least 8,
-- so the positive integers missed by f begin 1, 2, 4, 5, 7 and start 4 = 7.

open OMA.S_oeis_a132827

lemma P132827 (n : ℕ) (hn : 0 < n) : if n ≤ 2 then f n = 3 * n else 8 ≤ f n := by
  have h1 : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h2 : √5 < (2.237 : ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
  unfold f
  split_ifs
  · rw [Nat.floor_eq_iff (by positivity)]
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> constructor <;> push_cast <;> linarith
  · apply Nat.le_floor
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    push_cast
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a132827.main) := by
  classical
  intro h
  have h1 := P132827 1
  have h2 := P132827 2
  simp at h1 h2
  have e : ∀ m < 8, (∀ n, 0 < n → ¬f n = m) ↔ m ≠ 3 ∧ m ≠ 6 := by
    intro m hm
    constructor
    · intro H
      exact ⟨fun h => H 1 one_pos (h1.trans h.symm), fun h => H 2 two_pos (h2.trans h.symm)⟩
    · rintro ⟨h3, h6⟩ n hn hf
      have := P132827 n hn
      split_ifs at this <;> omega
  have hs : Nat.sqrt (8 * 14 + 1) = 10 := by
    rw [show 8 * 14 + 1 = 10 * 10 + 13 by norm_num]
    exact Nat.sqrt_add_eq 10 (by norm_num)
  have a14 : a 14 = 6 := by
    simp only [a, hs]
    decide
  have c : Nat.count (fun m => 0 < m ∧ ¬∃ n, 0 < n ∧ f n = m) 7 = 4 := by
    simp [Nat.count_succ, e]
  have s := Nat.nth_count (p := fun m => 0 < m ∧ ¬∃ n, 0 < n ∧ f n = m) (n := 7) (by simp [e])
  rw [c] at s
  have st : start 4 = 7 := s
  have := h 4 0
  norm_num [T, st, a14] at this
