import OMAStatements.S_mse_116131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_116131.main := by
  intro n k
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Nat.add_one_mul_choose_eq (2 * m + 1) (2 * k)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h
  rw [even_iff_two_dvd]
  have h2 : 2 ∣ (2 * (m + 1)).choose (2 * k + 1) * (2 * k + 1) := by
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_two_left.mpr (odd_two_mul_add_one k)) h2
