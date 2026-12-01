import OMAStatements.S_mo_161089

open OMA.S_mo_161089 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_161089.main := by
  intro a ha p hp
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have e : Balance a p ↔ (p 0 * (p 1 + p 2) = 0 ∧ p 1 * (p 0 + p 2) = p 0 * a ∧ p 2 * (p 0 + p 1) = 0) := by
    unfold Balance
    constructor
    · intro h
      have q0 := h 0
      have q1 := h 1
      have q2 := h 2
      simp [vecMul, dotProduct, Fin.sum_univ_three, A, B, -mul_eq_zero] at q0 q1 q2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨q0, q1, q2⟩ i
      fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three, A, B, -mul_eq_zero] <;> linarith
  rw [e]
  constructor
  · rintro ⟨q0, q1, q2⟩
    have hp0 : p 0 = 0 := by
      by_contra hne
      have hpos : 0 < p 0 := lt_of_le_of_ne h0 (Ne.symm hne)
      have : p 1 + p 2 = 0 := by
        rcases mul_eq_zero.mp q0 with h | h
        · exact absurd h hne
        · exact h
      have e1 : p 1 = 0 := by linarith
      have e2 : p 2 = 0 := by linarith
      rw [e1, e2] at q1
      nlinarith
    refine ⟨hp0, ?_⟩
    rw [hp0] at q1
    have : p 1 * p 2 = 0 := by linarith
    exact mul_eq_zero.mp this
  · rintro ⟨hp0, h12⟩
    rw [hp0]
    rcases h12 with h | h <;> rw [h] <;> ring_nf <;> simp
