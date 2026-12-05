import OMAReductions.R_oeis_a330488_R1

theorem OMA.solution : OMA.R_oeis_a330488_R1.H1 := by
  intro ℓ hprime
  by_cases h : ℓ ≤ 45
  · -- Small primes only require witnesses among 1, 2, 3 and 4.
    have small : ∀ p : Fin 46, p.val.Prime → ∃ q : Fin 5, 0 < q.val ∧
        ¬ p.val ∣ q.val ∧ ¬ p.val ∣ (18 * q.val - 1) ∧
        ¬ p.val ∣ (18 * q.val + 1) ∧ ¬ p.val ∣ (37 * q.val + 8) := by
      decide +kernel
    obtain ⟨q, hq⟩ := small ⟨ℓ, by omega⟩ hprime
    exact ⟨q.val, hq⟩
  · -- At q = 1 all four values are positive and at most 45.
    refine ⟨1, by decide, ?_, ?_, ?_, ?_⟩ <;>
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
