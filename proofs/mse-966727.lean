import OMAStatements.S_mse_966727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_966727.main := by
  intro p hp h5
  rcases hp.eq_two_or_odd' with h2 | ⟨k, hk⟩
  · omega
  · have hk3 : 3 ≤ k := by omega
    rw [show p - 1 = 2 * k by omega]
    rw [← Nat.mul_factorial_pred (show 2 * k ≠ 0 by omega), sq]
    apply Nat.mul_dvd_mul_left
    have h1 : Nat.factorial k ∣ Nat.factorial (2 * k - 1) := Nat.factorial_dvd_factorial (by omega)
    have h2 : 2 * k ∣ Nat.factorial k := by
      rw [← Nat.mul_factorial_pred (show k ≠ 0 by omega), mul_comm 2 k]
      exact Nat.mul_dvd_mul_left k (Nat.dvd_factorial (by norm_num) (by omega))
    exact h2.trans h1
