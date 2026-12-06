import OMAStatements.S_mse_2167985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2167985.main := by
  intro n hn h9
  obtain ⟨k, rfl⟩ := hn
  have hk3 : 3 ≤ k := by nlinarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e : (j + 1) * (j + 1) - 1 = j * (j + 2) := by
    have : (j + 1) * (j + 1) = j * (j + 2) + 1 := by ring
    omega
  rw [e]
  constructor
  · nlinarith
  · intro hp
    rcases hp.eq_one_or_self_of_dvd j (dvd_mul_right j (j + 2)) with h | h
    · omega
    · nlinarith
