import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R3

/-!
`1 + p ^ e` is divisible by `3` precisely when `p` is `2` mod `3` and `e` is odd.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R3.H1 := by
  intro p e
  have hpow4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hodd : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    have h22 : 2 ^ 2 = 4 := by decide
    rw [pow_succ, pow_mul, h22, Nat.mul_mod, hpow4 k]
  have heven : ∀ k : ℕ, 2 ^ (k + k) % 3 = 1 := by
    intro k
    have h22 : 2 ^ 2 = 4 := by decide
    rw [← two_mul, pow_mul, h22]
    exact hpow4 k
  constructor
  · rintro ⟨hp, he⟩
    obtain ⟨k, hk⟩ := he
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp, hk, hodd k]
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases h with hp | ⟨hp, he⟩
    · rw [Nat.add_mod, Nat.pow_mod, hp, one_pow]
      decide
    · obtain ⟨k, hk⟩ := he
      rw [Nat.add_mod, Nat.pow_mod, hp, hk, heven k]
      decide
