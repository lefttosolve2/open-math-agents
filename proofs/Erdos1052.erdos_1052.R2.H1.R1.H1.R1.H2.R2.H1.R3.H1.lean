import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R3.H1 := by
intro p e
  have key : ∀ k : ℕ, 2 ^ (2 * k) % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      have h4 : 2 ^ (2 * (n + 1)) = 2 ^ (2 * n) * 4 := by ring
      omega
  have key2 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    have h5 : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by ring
    have := key k
    omega
  constructor
  · rintro ⟨h3, k, hk⟩
    have : p ^ e % 3 = 2 := by rw [hk, Nat.pow_mod, h3, key2]
    omega
  · rintro (h1 | ⟨h3, k, hk⟩)
    · have : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, h1]
        norm_num
      omega
    · have : p ^ e % 3 = 1 := by rw [hk, Nat.pow_mod, h3, ← two_mul, key]
      omega
