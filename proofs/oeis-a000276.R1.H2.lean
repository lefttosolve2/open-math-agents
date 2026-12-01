import OMAReductions.R_oeis_a000276_R1

open OMA.S_oeis_a000276

theorem OMA.solution : OMA.R_oeis_a000276_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have h1 : k + 7 - 1 = k + 6 := by omega
  have h2 : k + 7 - 2 = k + 5 := by omega
  have h3 : k + 7 - 3 = k + 4 := by omega
  rw [h1, h2, h3]
  unfold a
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]
  rw [Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3)]
  rw [harmonic_succ (k + 4), harmonic_succ (k + 3), harmonic_succ (k + 2)]
  push_cast
  have hk3 : (k : ℚ) + 3 ≠ 0 := by positivity
  have hk4 : (k : ℚ) + 4 ≠ 0 := by positivity
  have hk5 : (k : ℚ) + 5 ≠ 0 := by positivity
  field_simp
  ring
