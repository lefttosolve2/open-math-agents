import OMAStatements.S_mse_4198143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4198143.main := by
  have key : ∀ k : ℕ, 3 ≤ k → 3 ^ (3 * k) < Nat.factorial (3 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ n hn ih =>
      have e1 : Nat.factorial (3 * n + 3) = (3 * n + 3) * Nat.factorial (3 * n + 2) := Nat.factorial_succ _
      have e2 : Nat.factorial (3 * n + 2) = (3 * n + 2) * Nat.factorial (3 * n + 1) := Nat.factorial_succ _
      have e3 : Nat.factorial (3 * n + 1) = (3 * n + 1) * Nat.factorial (3 * n) := Nat.factorial_succ _
      have hP : 27 ≤ (3 * n + 3) * ((3 * n + 2) * (3 * n + 1)) := by
        have a1 : 12 ≤ 3 * n + 3 := by omega
        have a2 : 11 ≤ 3 * n + 2 := by omega
        have a3 : 10 ≤ 3 * n + 1 := by omega
        calc 27 ≤ 12 * (11 * 10) := by norm_num
          _ ≤ (3 * n + 3) * ((3 * n + 2) * (3 * n + 1)) :=
            Nat.mul_le_mul a1 (Nat.mul_le_mul a2 a3)
      have hF := Nat.factorial_pos (3 * n)
      rw [show 3 * (n + 1) = 3 * n + 3 by ring, e1, e2, e3, pow_add]
      nlinarith
  intro x
  constructor
  · intro h
    by_contra hx
    rcases (show x ≤ 2 ∨ 3 ≤ x by omega) with hx2 | hx3
    · interval_cases x <;> norm_num [Nat.factorial] at h <;> omega
    · have h1 := key x hx3
      have h2 : 3 ^ (3 * x) - 3 ^ x < Nat.factorial (3 * x) := lt_of_le_of_lt (Nat.sub_le _ _) h1
      rw [h] at h2
      exact lt_irrefl _ h2
  · rintro rfl
    norm_num [Nat.factorial]
