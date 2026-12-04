import OMAStatements.S_mse_878025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_878025.main := by
  intro p hp h5
  have key : ∀ n : ℕ, 6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h6 : (m + 1) ∣ 6 * ∑ i ∈ Finset.range (m + 1), i ^ 2 := by
    rw [key m]
    exact Dvd.intro_left (m * (2 * m + 1)) (by ring)
  have hcop : Nat.Coprime (m + 1) 6 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    have hm4 : 4 ≤ m := by omega
    have hm5 : m ≤ 5 := by omega
    interval_cases m
    · omega
    · norm_num at hp
  first
  | exact hcop.dvd_of_dvd_mul_left h6
  | exact hcop.dvd_of_dvd_mul_right h6
