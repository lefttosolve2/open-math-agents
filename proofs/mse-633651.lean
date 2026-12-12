import OMAStatements.S_mse_633651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_633651.main := by
  rintro n hn ⟨k, hk⟩
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
  · exfalso
    obtain ⟨m, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h
    ring_nf at hk
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 1 := ⟨k / 3, by omega⟩
    refine ⟨m, m, m + 1, ?_⟩
    ring_nf at hk ⊢
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 2 := ⟨k / 3, by omega⟩
    refine ⟨m + 1, m + 1, m, ?_⟩
    ring_nf at hk ⊢
    omega
