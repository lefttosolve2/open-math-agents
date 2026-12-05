import OMAStatements.S_mse_243805
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_243805.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have e : Nat.factorial (3 * (k + 1)) = Nat.factorial (3 * k) * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) := by
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Nat.factorial_succ (3 * k + 1 + 1),
        Nat.factorial_succ (3 * k + 1), Nat.factorial_succ (3 * k)]
      ring
    have h6 : 2 * 3 ∣ (3 * k + 1) * (3 * k + 2) * (3 * k + 3) := by
      have hev : Even ((3 * k + 1) * (3 * k + 1 + 1)) := Nat.even_mul_succ_self (3 * k + 1)
      obtain ⟨r, hr⟩ := hev
      refine ⟨r * (k + 1), ?_⟩
      have hr' : (3 * k + 1) * (3 * k + 2) = r + r := by
        rw [show 3 * k + 2 = 3 * k + 1 + 1 by ring]
        exact hr
      calc (3 * k + 1) * (3 * k + 2) * (3 * k + 3) = (r + r) * (3 * (k + 1)) := by rw [hr']; ring
        _ = 2 * 3 * (r * (k + 1)) := by ring
    rw [e, pow_succ, pow_succ, show 2 ^ k * 2 * (3 ^ k * 3) = (2 ^ k * 3 ^ k) * (2 * 3) by ring]
    exact mul_dvd_mul ih h6
