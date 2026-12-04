import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

-- Step Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.ferreira_large_n.R1.H1.R1.H1.R1
-- Credit: @Stewasev
-- H1 := (∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ p : ℕ, m * (m + 1) < p ∧ p < (m + 1) ^ 2 ∧ p.Prime) →   (∀ᶠ x : ℕ in Filter.atTop,     ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime)

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun x hx => ?_⟩
  obtain ⟨p, h1, h2, hp⟩ := hN (x - 1) (by omega)
  have hx' : x - 1 + 1 = x := by omega
  rw [hx'] at h1 h2
  refine ⟨p, Finset.mem_Ioo.mpr ⟨?_, h2⟩, hp⟩
  rw [Nat.mul_comm x (x - 1)]
  exact h1
