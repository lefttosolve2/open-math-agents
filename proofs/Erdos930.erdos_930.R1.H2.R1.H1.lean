import OMAReductions.R_Erdos930_erdos_930_R1_H2_R1

-- Step Erdos930.erdos_930.R1.H2.R1.H1: hypothesis H1 of reduction Erdos930.erdos_930.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ r : ℕ, ∀ I₁ I₂ : Fin r → ℕ,     (∃ p : ℕ, p.Prime ∧ (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p = 1) →       ¬ IsPower (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m)

theorem OMA.solution : OMA.R_Erdos930_erdos_930_R1_H2_R1.H1 := by
  intro r I₁ I₂ ⟨p, _, hp⟩ ⟨m, l, hl, hml⟩
  rw [← hml, Nat.factorization_pow] at hp
  simp only [Finsupp.smul_apply, smul_eq_mul] at hp
  have := Nat.eq_one_of_mul_eq_one_right hp
  omega
