import OMAStatements.S_mse_388229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_388229.main := by
  intro a h0 h1 h
  have a2 : a 2 = 3 := by have e := h 0; norm_num [h0, h1] at e; omega
  have a3 : a 3 = 6 := by have e := h 1; norm_num [h1, a2] at e; omega
  have a4 : a 4 = 22 := by have e := h 2; norm_num [a2, a3] at e; omega
  have a5 : a 5 = 137 := by have e := h 3; norm_num [a3, a4] at e; omega
  have a6 : a 6 = 3020 := by have e := h 4; norm_num [a4, a5] at e; omega
  have key : ∀ k : ℕ, Odd (a (2 * k + 5)) ∧ Even (a (2 * k + 6)) := by
    intro k
    induction k with
    | zero =>
      show Odd (a 5) ∧ Even (a 6)
      rw [a5, a6]
      exact ⟨⟨68, by norm_num⟩, ⟨1510, by norm_num⟩⟩
    | succ k ih =>
      obtain ⟨ho, he⟩ := ih
      have e1 : a (2 * k + 7) = a (2 * k + 6) * a (2 * k + 5) + (2 * k + 7) := by
        have := h (2 * k + 5)
        rwa [show 2 * k + 5 + 2 = 2 * k + 7 by ring, show 2 * k + 5 + 1 = 2 * k + 6 by ring] at this
      have e2 : a (2 * k + 8) = a (2 * k + 7) * a (2 * k + 6) + (2 * k + 8) := by
        have := h (2 * k + 6)
        rwa [show 2 * k + 6 + 2 = 2 * k + 8 by ring, show 2 * k + 6 + 1 = 2 * k + 7 by ring] at this
      rw [show 2 * (k + 1) + 5 = 2 * k + 7 by ring, show 2 * (k + 1) + 6 = 2 * k + 8 by ring]
      refine ⟨?_, ?_⟩
      · rw [e1]; exact (he.mul_right _).add_odd ⟨k + 3, by ring⟩
      · rw [e2]; exact (he.mul_left _).add ⟨k + 4, by ring⟩
  have := (key 1003).1
  rwa [show 2 * 1003 + 5 = 2011 by norm_num] at this
