import OMAStatements.S_mse_4265002
import Mathlib.Tactic

/-!
# Proof for MSE 4265002 (Two identities for the index at the special prime)

We prove `OMA.S_mse_4265002.main` by linear combinations of the given index and
geometric-sum relations over `ℚ`.
-/

/-- Proves `OMA.S_mse_4265002.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  refine ⟨?_, ?_⟩
  · linear_combination i * h₃ - (q - 1) * h₁ + q * h₂
  · have h2i : 2 * i * (n ^ 2 - q ^ k) = i ^ 2 * s - 2 * t := by
      linear_combination -i * h₁ - 2 * h₂
    rw [← h2i]
    field_simp
