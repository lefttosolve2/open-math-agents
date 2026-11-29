import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H2.R2
-- Credit: @SeeingBlue
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3_H2_R2.H1 := by
  intro p e hp hp2 h
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpe : p ^ e % 4 = 1 := by
    rcases h with ⟨m, hm⟩ | h4
    · subst hm
      rw [pow_add, Nat.mul_mod]
      have ho : Odd (p ^ m) := hodd.pow
      have h2m : p ^ m % 2 = 1 := Nat.odd_iff.mp ho
      have h13 : p ^ m % 4 = 1 ∨ p ^ m % 4 = 3 := by omega
      rcases h13 with h1 | h1 <;> rw [h1]
    · have hp1 : p ≡ 1 [MOD 4] := h4
      have h2 : p ^ e ≡ 1 [MOD 4] := by
        calc p ^ e ≡ 1 ^ e [MOD 4] := Nat.ModEq.pow e hp1
          _ = 1 := by simp
      exact h2
  have hmod : (1 + p ^ e) % 4 = 2 := by
    rw [Nat.add_mod, hpe]
  obtain ⟨m, hm, hmo⟩ : ∃ m, 1 + p ^ e = 2 * m ∧ Odd m := by
    refine ⟨2 * ((1 + p ^ e) / 4) + 1, ?_, ⟨(1 + p ^ e) / 4, rfl⟩⟩
    have h := Nat.div_add_mod (1 + p ^ e) 4
    omega
  have hm0 : m ≠ 0 := by omega
  have hnm : ¬ 2 ∣ m := by
    obtain ⟨k, hk⟩ := hmo
    intro hdvd
    obtain ⟨j, hj⟩ := hdvd
    omega
  rw [hm, Nat.factorization_mul (by norm_num) hm0]
  simp [Nat.Prime.factorization Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnm]
