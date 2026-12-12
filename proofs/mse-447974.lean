import OMAStatements.S_mse_447974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_447974.main := by
  have key : ∀ a b c : ℝ, a + b + c = 4 → a ^ 2 + b ^ 2 + c ^ 2 = 6 → 2 / 3 ≤ a ∧ a ≤ 2 := by
    intro a b c h1 h2
    have hq : 0 ≤ -3 * a ^ 2 + 8 * a - 4 := by nlinarith [sq_nonneg (b - c)]
    constructor <;> nlinarith
  intro x y z h1 h2
  exact ⟨key x y z h1 h2, key y x z (by linarith) (by linarith), key z x y (by linarith) (by linarith)⟩
