import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H2 := by
  unfold OMA.R_GoldbachConjecture_goldbach_R3_H1_R2.H2
  show ∀ n : ℕ, 0 < n → Even n → (1.32 : ℝ) ≤ (1.3203236316 : ℝ) *
    ∏ p ∈ (Finset.range (n + 1)).filter (fun p : ℕ => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
      (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2)
  intro n _ _
  have hprod : (1 : ℝ) ≤ ∏ p ∈ (Finset.range (n + 1)).filter
      (fun p : ℕ => Nat.Prime p ∧ 2 < p ∧ p ∣ n), (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ _p ∈ (Finset.range (n + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ 2 < p ∧ p ∣ n), (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ (Finset.range (n + 1)).filter
          (fun p : ℕ => Nat.Prime p ∧ 2 < p ∧ p ∣ n), (((p : ℕ) : ℝ) - 1) / (((p : ℕ) : ℝ) - 2) := by
        apply Finset.prod_le_prod
        · intro _ _
          exact zero_le_one
        · intro p hp
          have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2.1
          have hp2' : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
          rw [one_le_div (by linarith)]
          linarith
  nlinarith
