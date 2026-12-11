import OMAStatements.S_mse_923451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_923451.main := by
  intro x y z h1 h2
  have key : ∀ a b c : ℝ, a + b + c = 2 → a * b + b * c + c * a = 1 → 0 ≤ a ∧ a ≤ 4 / 3 := by
    intro a b c e1 e2
    have hq : a * (3 * a - 4) ≤ 0 := by
      have hc : c = 2 - a - b := by linarith
      subst hc
      nlinarith [sq_nonneg (2 * b + a - 2)]
    constructor
    · nlinarith
    · nlinarith
  exact ⟨key x y z h1 h2, key y z x (by linarith) (by linarith), key z x y (by linarith) (by linarith)⟩
