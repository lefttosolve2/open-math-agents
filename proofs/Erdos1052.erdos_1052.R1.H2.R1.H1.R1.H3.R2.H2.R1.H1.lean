import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p : ℕ, p.Prime → 3 ≤ p →     1 ≤ (1 + p).factorization 2 ∧       (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧       (p % 4 = 1 → (1 + p).factorization 2 = 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1
  intro p hp h3
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hne : 1 + p ≠ 0 := by omega
  have key := fun k => (Nat.Prime.pow_dvd_iff_le_factorization (k := k) Nat.prime_two hne)
  refine ⟨?_, ?_, ?_⟩
  · apply (key 1).mp; simp; omega
  · intro h; apply (key 2).mp; norm_num; omega
  · intro h
    apply le_antisymm
    · by_contra hc; push_neg at hc
      have := (key 2).mpr hc; norm_num at this; omega
    · apply (key 1).mp; simp; omega
