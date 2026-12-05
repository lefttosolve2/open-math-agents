import OMAStatements.S_mse_1311466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1311466.main := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
    have f1 : Nat.factorial (3 * (k + 1)) = (3 * k + 3) * ((3 * k + 2) * (3 * k + 1)) * Nat.factorial (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, Nat.factorial_succ, show 3 * k + 2 = 3 * k + 1 + 1 by ring,
        Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : (3 * k + 2) * (3 * k + 1) = 18 * j + 2 := by nlinarith [hj]
    refine ⟨c * (k + 1) * (9 * j + 1), ?_⟩
    rw [f1, h2, hc, pow_succ, show Nat.factorial 3 = 6 by rfl]
    ring
