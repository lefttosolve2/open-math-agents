import OMAStatements.S_mo_161089

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a ha p hp
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have vB0 : (p ᵥ* OMA.S_mo_161089.B) 0 = p 1 + p 2 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.B]
  have vB1 : (p ᵥ* OMA.S_mo_161089.B) 1 = p 0 + p 2 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.B]
  have vB2 : (p ᵥ* OMA.S_mo_161089.B) 2 = p 0 + p 1 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.B]
  have vA0 : (p ᵥ* OMA.S_mo_161089.A a) 0 = 0 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.A]
  have vA1 : (p ᵥ* OMA.S_mo_161089.A a) 1 = p 0 * a := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.A]
  have vA2 : (p ᵥ* OMA.S_mo_161089.A a) 2 = 0 := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, OMA.S_mo_161089.A]
  constructor
  · intro h
    have e0 := h 0; have e1 := h 1; have e2 := h 2
    rw [vB0, vA0] at e0; rw [vB1, vA1] at e1; rw [vB2, vA2] at e2
    have hp0 : p 0 = 0 := by
      by_contra hne
      have hpos : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm hne)
      have hs : p 1 + p 2 = 0 := by
        rcases mul_eq_zero.mp e0 with h' | h'
        · exact absurd h' hne
        · exact h'
      have hp1 : p 1 = 0 := by linarith
      rw [hp1] at e1
      nlinarith
    refine ⟨hp0, ?_⟩
    rw [hp0, zero_add] at e2
    rcases mul_eq_zero.mp e2 with h' | h'
    · right; exact h'
    · left; exact h'
  · rintro ⟨hp0, h12⟩ i
    fin_cases i
    · show p 0 * (p ᵥ* OMA.S_mo_161089.B) 0 = (p ᵥ* OMA.S_mo_161089.A a) 0
      rw [vB0, vA0, hp0, zero_mul]
    · show p 1 * (p ᵥ* OMA.S_mo_161089.B) 1 = (p ᵥ* OMA.S_mo_161089.A a) 1
      rw [vB1, vA1, hp0, zero_add, zero_mul]
      rcases h12 with h | h <;> rw [h] <;> ring
    · show p 2 * (p ᵥ* OMA.S_mo_161089.B) 2 = (p ᵥ* OMA.S_mo_161089.A a) 2
      rw [vB2, vA2, hp0, zero_add]
      rcases h12 with h | h <;> rw [h] <;> ring
