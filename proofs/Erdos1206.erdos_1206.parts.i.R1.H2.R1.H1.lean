import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, h⟩
  refine ⟨2 * K, by omega, fun N hN => ?_⟩
  obtain ⟨A, hA, hS, hc⟩ := h (Nat.log 2 N)
  have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h2 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
  refine ⟨A, hA.trans (Finset.Icc_subset_Icc le_rfl h1), ?_, ?_⟩
  · intro a ha b hb c hc' d hd heq
    have cube : ∀ x y : ℕ, x ^ 3 = y ^ 3 → x = y := fun x y e => Nat.pow_left_injective (by omega) e
    have mono : ∀ x y : ℕ, x < y → x ^ 3 < y ^ 3 := fun x y e => Nat.pow_lt_pow_left e (by omega)
    have key : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d →
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → a = c ∧ b = d := by
      intro a ha b hb c hc' d hd hab hcd e
      rcases lt_trichotomy a c with h | h | h
      · exfalso
        have hdb : d < b := by
          by_contra hh
          have : b ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have := mono a c h
          omega
        exact hS a ha b hb c hc' d hd h hcd hdb e
      · subst h
        exact ⟨rfl, cube _ _ (by omega)⟩
      · exfalso
        have hbd : b < d := by
          by_contra hh
          have : d ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have := mono c a h
          omega
        exact hS c hc' d hd a ha b hb h hab hbd e.symm
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · exact Or.inl (key a ha b hb c hc' d hd hab hcd heq)
    · exact Or.inr (key a ha b hb d hd c hc' hab hcd (by omega))
    · have := key b hb a ha c hc' d hd hab hcd (by omega)
      exact Or.inr ⟨this.2, this.1⟩
    · have := key b hb a ha d hd c hc' hab hcd (by omega)
      exact Or.inl ⟨this.2, this.1⟩
  · rw [pow_succ] at h2
    have : N ≤ 2 * (K * A.card) := by omega
    rw [mul_assoc]
    exact this
