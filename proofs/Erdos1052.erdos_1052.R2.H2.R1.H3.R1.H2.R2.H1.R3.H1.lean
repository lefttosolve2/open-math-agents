import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1.R3.H1`

Characterizes divisibility `3 ∣ 1 + p ^ e` for `p % 3 ∈ {1, 2}` via the parity of `e`.
-/

private lemma pow_mod_three_of_one {p : ℕ} (hp : p % 3 = 1) (e : ℕ) : (p ^ e) % 3 = 1 := by
  rw [Nat.pow_mod, hp, one_pow]; rfl

private lemma pow_two_mul_mod_three_of_two {p : ℕ} (hp : p % 3 = 2) (k : ℕ) :
    (p ^ (2 * k)) % 3 = 1 := by
  have h4 : (2 ^ 2) % 3 = 1 := rfl
  rw [Nat.pow_mod, hp, pow_mul, Nat.pow_mod, h4, one_pow]; rfl

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp2, k, rfl⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, pow_succ, Nat.mul_mod, pow_two_mul_mod_three_of_two hp2 k, hp2]
  · rintro (hp1 | ⟨hp2, k, hk⟩) hdvd
    · have h0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.add_mod, pow_mod_three_of_one hp1 e] at h0
      norm_num at h0
    · have h0 := Nat.mod_eq_zero_of_dvd hdvd
      have he2 : e = 2 * k := by omega
      rw [he2, Nat.add_mod, pow_two_mul_mod_three_of_two hp2 k] at h0
      norm_num at h0
