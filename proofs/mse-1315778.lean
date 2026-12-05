import OMAStatements.S_mse_1315778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1315778.main := by
  intro a b c d n h
  have key : ∀ m : ℕ, (a * b - c * d) ∣ c ^ m + d ^ m - (a ^ m + b ^ m) ∧ (a * b - c * d) ∣ c ^ (m + 1) + d ^ (m + 1) - (a ^ (m + 1) + b ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [show c ^ (0 + 1) + d ^ (0 + 1) - (a ^ (0 + 1) + b ^ (0 + 1)) = 0 by simp only [zero_add, pow_one]; linarith]
      exact dvd_zero _
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : c ^ (k + 1 + 1) + d ^ (k + 1 + 1) - (a ^ (k + 1 + 1) + b ^ (k + 1 + 1)) = (c + d) * (c ^ (k + 1) + d ^ (k + 1) - (a ^ (k + 1) + b ^ (k + 1))) - c * d * (c ^ k + d ^ k - (a ^ k + b ^ k)) + (a * b - c * d) * (a ^ k + b ^ k) := by
        have hd : d = a + b - c := by linarith
        subst hd
        ring
      rw [e]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right ih.2 _) (dvd_mul_of_dvd_right ih.1 _)) (dvd_mul_right _ _)
  exact (key n).1
