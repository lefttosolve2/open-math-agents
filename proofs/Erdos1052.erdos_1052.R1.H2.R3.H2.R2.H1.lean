import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2
-- Credit: @pawvazelk-arch

private lemma pow_mod_three_of_mod_two {p : ℕ} (hp : p % 3 = 2) :
    ∀ e : ℕ, p ^ e % 3 = if e % 2 = 0 then 1 else 2
  | 0 => by simp
  | e + 1 => by
    have ih := pow_mod_three_of_mod_two hp e
    rw [pow_succ, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ho⟩
    have he : e % 2 = 1 := Nat.odd_iff.mp ho
    have hpow := pow_mod_three_of_mod_two hp e
    rw [if_neg (by omega)] at hpow
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
    omega
  · rintro (hp | ⟨hp, he⟩)
    · have hpow : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, one_pow]
        rfl
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
      omega
    · have he0 : e % 2 = 0 := Nat.even_iff.mp he
      have hpow := pow_mod_three_of_mod_two hp e
      rw [if_pos he0] at hpow
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpow]
      omega
