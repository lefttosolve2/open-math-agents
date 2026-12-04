import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1

-- Step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1.H1: hypothesis H1 of reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1
-- Credit: @Stewasev
-- H1 := (∀ B : ℕ,     (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨     (∃ r e : ℕ, 1 ≤ e ∧ (B ≤ 2 * r + 3 ∨ B ≤ e) ∧ (2 * r + 3).Prime ∧       ((2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1).Prime)) →   (∀ B : ℕ,     (∃ t : ℕ, B ≤ t ∧ (6 * t + 5).Prime ∧ (12 * t + 13).Prime) ∨     (∃ p e : ℕ, 3 ≤ p ∧ 1 ≤ e ∧ B ≤ max p e ∧       p.Prime ∧ (p ^ (e + 1) - (p - 1)).Prime))

theorem OMA.solution : OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  unfold OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1
  intro h B
  rcases h B with h1 | ⟨r, e, he, hB, hq, hP⟩
  · exact Or.inl h1
  · right
    refine ⟨2 * r + 3, e, by omega, he, ?_, hq, ?_⟩
    · rcases hB with hB | hB
      · exact le_trans hB (le_max_left _ _)
      · exact le_trans hB (le_max_right _ _)
    · have hg := geom_sum_mul_add (2 * r + 2) e
      have h3 : 2 * r + 2 + 1 = 2 * r + 3 := by ring
      rw [h3] at hg
      have key : (2 * r + 3) ^ (e + 1) - (2 * r + 3 - 1)
          = (2 * r + 3) * (2 * r + 2) * (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) + 1 := by
        rw [pow_succ, ← hg]
        generalize (∑ i ∈ Finset.range e, (2 * r + 3) ^ i) = S
        have hexp : ((S * (2 * r + 2)) + 1) * (2 * r + 3)
            = (2 * r + 3) * (2 * r + 2) * S + 1 + (2 * r + 2) := by ring
        rw [hexp]
        generalize (2 * r + 3) * (2 * r + 2) * S = A
        omega
      rw [key]
      exact hP
