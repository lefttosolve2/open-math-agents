import OMAStatements.S_mse_1968970
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1968970.main := by
  intro y hy
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by omega⟩
  have hk : (0:ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have e : (Nat.factorial (k + 2) : ℝ) / (Nat.factorial (k + 2 - 2) * Nat.factorial 2) = ((k:ℝ) + 2) * ((k:ℝ) + 1) / 2 := by
    rw [show k + 2 - 2 = k by omega, Nat.factorial_two, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    first | (field_simp; ring) | field_simp
  rw [e]
  push_cast
  constructor
  · intro h
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h6 : (k:ℝ) = 6 := by nlinarith
    have : k = 6 := by exact_mod_cast h6
    omega
  · intro h
    have : k = 6 := by omega
    subst this
    norm_num
