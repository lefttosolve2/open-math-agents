import OMAStatements.S_oeis_a316680

open OMA.S_oeis_a316680

private theorem orbit_period (k : ℕ) : orbit 1376 (k + 5) = orbit 1376 k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show k+1+5 = k+5+1 by omega]
    change step (orbit 1376 (k+5)) = step (orbit 1376 k)
    rw [ih]

private theorem no_fixed (k : ℕ) : orbit 1376 (k + 1) ≠ orbit 1376 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 5
    · interval_cases k <;> decide +kernel
    · rw [show k+1 = k-5+1+5 by omega, orbit_period]
      conv_rhs => rw [show k = k-5+5 by omega, orbit_period]
      exact ih (k-5) (by omega)

private theorem cycle_multiples (k : ℕ) : orbit 1376 (5*k) = 1376 := by
  induction k with
  | zero => rfl
  | succ k ih => rwa [Nat.mul_succ, orbit_period]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316680.main) := by
  intro h
  rcases h 1376 (by decide) with ⟨k, hk⟩ | h
  · exact no_fixed k hk
  · obtain ⟨K, hK⟩ := h 1376
    have hk := hK (5*K) (by omega)
    rw [cycle_multiples] at hk
    omega