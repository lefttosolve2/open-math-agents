import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

/-!
# H3: `1 + 2 ^ a` is odd for `1 <= a`

`2 ^ a` is even for `a >= 1`, so `1 + 2 ^ a` is odd and has no factor `2`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H3 := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hodd : Odd (2 ^ (k + 1) + 1) := by
    rw [hpow]
    exact ⟨2 ^ k, by ring⟩
  constructor
  · rw [show (1 : ℕ) + 2 ^ (k + 1) = 2 ^ (k + 1) + 1 by omega]
    rw [Nat.factorization_eq_zero_iff]
    exact Or.inr (Or.inl (fun hd => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)))
  · exact hodd
