import OMAStatements.S_mse_3736729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3736729.main := by
  intro t h1 h2 h
  have R : ∀ n : ℕ, t (n + 3) = (5 * t (n + 2) + 1) / (25 * t (n + 1)) := by
    intro n
    have := h (n + 3) (by omega)
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at this
    exact this
  have step : ∀ m : ℕ, t (5 * m + 1) = 20 → t (5 * m + 2) = 21 → t (5 * m + 3) = 53 / 250 ∧ t (5 * m + 4) = 103 / 26250 ∧ t (5 * m + 5) = 101 / 525 := by
    intro m a1 a2
    have e3 : t (5 * m + 3) = 53 / 250 := by rw [R, a2, a1]; norm_num
    have e4 : t (5 * m + 4) = 103 / 26250 := by
      rw [show 5 * m + 4 = (5 * m + 1) + 3 by ring, R, show 5 * m + 1 + 2 = 5 * m + 3 by ring, show 5 * m + 1 + 1 = 5 * m + 2 by ring, e3, a2]
      norm_num
    have e5 : t (5 * m + 5) = 101 / 525 := by
      rw [show 5 * m + 5 = (5 * m + 2) + 3 by ring, R, show 5 * m + 2 + 2 = 5 * m + 4 by ring, show 5 * m + 2 + 1 = 5 * m + 3 by ring, e4, e3]
      norm_num
    exact ⟨e3, e4, e5⟩
  have key : ∀ k : ℕ, t (5 * k + 1) = 20 ∧ t (5 * k + 2) = 21 := by
    intro k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ m ih =>
      obtain ⟨a1, a2⟩ := ih
      obtain ⟨e3, e4, e5⟩ := step m a1 a2
      have e6 : t (5 * (m + 1) + 1) = 20 := by
        rw [show 5 * (m + 1) + 1 = (5 * m + 3) + 3 by ring, R, show 5 * m + 3 + 2 = 5 * m + 5 by ring, show 5 * m + 3 + 1 = 5 * m + 4 by ring, e5, e4]
        norm_num
      have e7 : t (5 * (m + 1) + 2) = 21 := by
        rw [show 5 * (m + 1) + 2 = (5 * m + 4) + 3 by ring, R, show 5 * m + 4 + 2 = 5 * (m + 1) + 1 by ring, show 5 * m + 4 + 1 = 5 * m + 5 by ring, e6, e5]
        norm_num
      exact ⟨e6, e7⟩
  obtain ⟨a1, a2⟩ := key 403
  have := (step 403 a1 a2).2.2
  norm_num at this
  exact this
