import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2
-- Credit: @theopavlove

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2.H2 := by
  intro p e
  have h30 : (3 : ZMod 3) = 0 := by decide
  have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
  have key : ∀ q : ℕ, q % 3 = 2 → (q : ZMod 3) = 2 := by
    intro q hq
    have hq' : q = 3 * (q / 3) + 2 := by
      have := Nat.div_add_mod q 3
      omega
    rw [hq']
    push_cast
    rw [h30]
    simp
  have key1 : ∀ q : ℕ, q % 3 = 1 → (q : ZMod 3) = 1 := by
    intro q hq
    have hq' : q = 3 * (q / 3) + 1 := by
      have := Nat.div_add_mod q 3
      omega
    rw [hq']
    push_cast
    rw [h30]
    simp
  constructor
  · rintro ⟨h2, ⟨k, rfl⟩⟩
    have hp : (p : ZMod 3) = 2 := key p h2
    have hz : ((1 + p ^ (2 * k + 1) : ℕ) : ZMod 3) = 0 := by
      push_cast
      rw [hp, pow_add, pow_mul, pow_one, hsq, one_pow, one_mul]
      decide
    exact (ZMod.natCast_eq_zero_iff (1 + p ^ (2 * k + 1)) 3).mp hz
  · rintro (h1 | ⟨h2, ⟨k, rfl⟩⟩)
    · have hp : (p : ZMod 3) = 1 := key1 p h1
      have hz : ((1 + p ^ e : ℕ) : ZMod 3) ≠ 0 := by
        push_cast
        rw [hp, one_pow]
        decide
      intro hdvd
      exact hz ((ZMod.natCast_eq_zero_iff (1 + p ^ e) 3).mpr hdvd)
    · have hp : (p : ZMod 3) = 2 := key p h2
      have hz : ((1 + p ^ (k + k) : ℕ) : ZMod 3) ≠ 0 := by
        push_cast
        rw [hp, ← two_mul, pow_mul, hsq, one_pow]
        decide
      intro hdvd
      exact hz ((ZMod.natCast_eq_zero_iff (1 + p ^ (k + k)) 3).mpr hdvd)
