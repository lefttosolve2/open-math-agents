import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3
import Mathlib

lemma oma_two_pow_mod_three (k : ℕ) :
    2 ^ (2 * k) % 3 = 1 ∧ 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨_, hb⟩ := ih
    have h1 : 2 ^ (2 * (n + 1)) = 2 ^ (2 * n + 1) * 2 := by ring
    have h2 : 2 ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 4 := by ring
    rw [h1, h2]
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3.H1 := by
  intro p e
  have hpe : p ^ e % 3 = (p % 3) ^ e % 3 := Nat.pow_mod p e 3
  constructor
  · rintro ⟨h, k, rfl⟩
    have h2 := (oma_two_pow_mod_three k).2
    rw [h, h2] at hpe
    omega
  · rintro (h | ⟨h, k, rfl⟩)
    · rw [h, one_pow] at hpe
      omega
    · rw [h] at hpe
      have h2 := (oma_two_pow_mod_three k).1
      rw [two_mul] at h2
      omega
