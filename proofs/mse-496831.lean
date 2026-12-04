import OMAStatements.S_mse_496831
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_496831.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Nat.factorial (3 * (n + 1)) = (3 * n + 3) * ((3 * n + 2) * ((3 * n + 1) * Nat.factorial (3 * n))) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by ring]
      simp only [Nat.factorial_succ]
    have h6 : Nat.factorial 3 ∣ (3 * n + 3) * ((3 * n + 2) * (3 * n + 1)) := by
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self (3 * n + 1)
      refine ⟨(n + 1) * j, ?_⟩
      have h3 : Nat.factorial 3 = 6 := rfl
      rw [h3]
      calc (3 * n + 3) * ((3 * n + 2) * (3 * n + 1)) = 3 * (n + 1) * ((3 * n + 1) * (3 * n + 1 + 1)) := by ring
        _ = 3 * (n + 1) * (j + j) := by rw [hj]
        _ = 6 * ((n + 1) * j) := by ring
    rw [e, pow_succ]
    rw [show (3 * n + 3) * ((3 * n + 2) * ((3 * n + 1) * Nat.factorial (3 * n)))
        = Nat.factorial (3 * n) * ((3 * n + 3) * ((3 * n + 2) * (3 * n + 1))) by ring]
    exact Nat.mul_dvd_mul ih h6
