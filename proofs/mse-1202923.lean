import OMAStatements.S_mse_1202923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1202923.main := by
  intro a n _
  have h3 : ∀ x : ℤ, 6 ∣ x ^ 3 - x := by
    intro x
    rw [Int.dvd_iff_emod_eq_zero]
    have h : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases h with h | h | h | h | h | h <;> simp [h, pow_succ, Int.sub_emod, Int.mul_emod]
  have key : ∀ m : ℕ, (6 : ℤ) ∣ (a : ℤ) ^ (2 * m + 1) - a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : (a : ℤ) ^ (2 * (m + 1) + 1) - a = (a : ℤ) ^ 2 * ((a : ℤ) ^ (2 * m + 1) - a) + ((a : ℤ) ^ 3 - a) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (h3 a)
  have hle : a ≤ a ^ (2 * n + 1) := Nat.le_self_pow (by omega) a
  have := key n
  rw [← Nat.cast_pow, ← Nat.cast_sub hle] at this
  exact_mod_cast this
