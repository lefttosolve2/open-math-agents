import OMAStatements.S_mse_92297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_92297.main := by
  intro n hn
  obtain ⟨k, hk⟩ : 4 ∣ Nat.factorial n := Nat.dvd_factorial (by norm_num) hn
  have hk1 : 1 ≤ k := by
    have := Nat.factorial_pos n
    rw [hk] at this
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨j + 2, j, ?_⟩
  rw [hk]
  have e : (j + 2) ^ 2 = 4 * (j + 1) + j ^ 2 := by ring
  rw [e, Nat.add_sub_cancel]
