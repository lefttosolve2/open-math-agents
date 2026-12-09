import OMAStatements.S_mse_1163184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1163184.main := by
  intro n
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [Nat.factorial] at hm hne <;>
      · have hm4 : m < 4 := by nlinarith
        interval_cases m <;> norm_num at hm
    · have h4 : 4 ∣ Nat.factorial n := Nat.dvd_factorial (by norm_num) hn
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
        omega
      · have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        omega
  · rintro rfl
    exact ⟨4, by norm_num [Nat.factorial]⟩
