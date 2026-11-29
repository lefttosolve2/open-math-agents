import OMAReductions.R_Erdos388_erdos_388_variants_general_R1_H2_R1

-- Step Erdos388.erdos_388.variants.general.R1.H2.R1.H1: hypothesis H1 of reduction Erdos388.erdos_388.variants.general.R1.H2.R1

/-! a * L <= m2 * m2^k1 <= m2^k2 < U <= b * U, since every factor of L is at most m1 + k1 <= m2 and every factor of U exceeds m2. -/

theorem OMA.solution : OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1.H1 := by
  intro a b m₁ k₁ m₂ k₂ _ hb _ _ hm ham hk h
  have hm2 : 0 < m₂ := by omega
  have hL : (∏ i ∈ Finset.Icc 1 k₁, (m₁ + i)) ≤ m₂ ^ k₁ := by
    have := Finset.prod_le_pow_card (Finset.Icc 1 k₁) (fun i => m₁ + i) m₂ (by
      intro i hi; rw [Finset.mem_Icc] at hi; omega)
    simpa using this
  have hU : m₂ ^ k₂ < ∏ j ∈ Finset.Icc 1 k₂, (m₂ + j) := by
    have := Finset.prod_lt_prod_of_nonempty (s := Finset.Icc 1 k₂) (f := fun _ => m₂)
      (g := fun j => m₂ + j) (fun _ _ => hm2)
      (fun i hi => by rw [Finset.mem_Icc] at hi; omega) ⟨1, by rw [Finset.mem_Icc]; omega⟩
    simpa using this
  have h1 : a * (∏ i ∈ Finset.Icc 1 k₁, (m₁ + i)) ≤ m₂ ^ (k₁ + 1) := by
    rw [pow_succ, Nat.mul_comm (m₂ ^ k₁)]
    exact Nat.mul_le_mul ham hL
  have h2 : m₂ ^ (k₁ + 1) ≤ m₂ ^ k₂ := Nat.pow_le_pow_right hm2 hk
  have h3 : (∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)) ≤ b * (∏ j ∈ Finset.Icc 1 k₂, (m₂ + j)) :=
    Nat.le_mul_of_pos_left _ hb
  linarith
