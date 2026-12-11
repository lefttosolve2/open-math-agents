import OMAStatements.S_oeis_a087676

namespace OMA.R_oeis_a087676_R2

open OMA.S_oeis_a087676

private def fails (n : ℕ) : Prop := 6 ≤ n ∧ ∀ j : ℕ, ∀ z : ℤ, b n j ≠ (z : ℚ)

private noncomputable def exceptional (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fails

/-- The parameters whose recurrence never hits an integer have natural density zero. -/
def H1 : Prop :=
  ∀ D : ℕ, ∃ threshold : ℕ, ∀ N ≥ threshold, D * (exceptional N).card ≤ N

/-- If an exception exists, the exceptional parameters have positive upper density. -/
def H2 : Prop :=
  (∃ n : ℕ, fails n) →
  ∃ D : ℕ, 0 < D ∧ ∀ threshold : ℕ,
    ∃ N ≥ threshold, N ≤ D * (exceptional N).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087676.main := by
  intro zero positive n hn
  by_contra! h
  obtain ⟨D, _, upper⟩ := positive ⟨n, hn, h⟩
  obtain ⟨threshold, lower⟩ := zero (D + 1)
  obtain ⟨N, hN, hp⟩ := upper (max threshold 1)
  have hz := lower N ((le_max_left _ _).trans hN)
  have hn1 : 1 ≤ N := (le_max_right _ _).trans hN
  rw [Nat.add_mul, Nat.one_mul] at hz
  have hc : (exceptional N).card = 0 := by omega
  rw [hc, Nat.mul_zero] at hp
  omega

end OMA.R_oeis_a087676_R2
