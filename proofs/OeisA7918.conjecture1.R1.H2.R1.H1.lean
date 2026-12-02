import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

open OeisA7918

private theorem a_four : a 4 = 5 := by
  have h : IsLeast {p : ℕ | p.Prime ∧ 4 ≤ p} 5 := by
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    rintro p ⟨hp, hge⟩
    by_contra! hlt
    have heq : p = 4 := by omega
    exact (by decide : ¬ Nat.Prime 4) (heq ▸ hp)
  exact h.csInf_eq

private theorem a_five : a 5 = 5 := by
  have h : IsLeast {p : ℕ | p.Prime ∧ 5 ≤ p} 5 :=
    ⟨⟨by decide, le_rfl⟩, fun _ hp => hp.2⟩
  exact h.csInf_eq

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro large n hn
  by_cases h : 6 ≤ n
  · obtain ⟨m, hm, hp⟩ := large n h
    exact ⟨30 * m, Nat.mul_pos (by decide) (by omega), hp⟩
  · interval_cases n
    · rw [a_1]
      refine ⟨1, by decide, ?_⟩
      intro k hk
      interval_cases k <;> decide +kernel
    · rw [a_2]
      refine ⟨1, by decide, ?_⟩
      intro k hk
      interval_cases k <;> decide +kernel
    · rw [a_3]
      refine ⟨2, by decide, ?_⟩
      intro k hk
      interval_cases k <;> decide +kernel
    · rw [a_four]
      refine ⟨6, by decide, ?_⟩
      intro k hk
      interval_cases k <;> decide +kernel
    · rw [a_five]
      refine ⟨6, by decide, ?_⟩
      intro k hk
      interval_cases k <;> decide +kernel
