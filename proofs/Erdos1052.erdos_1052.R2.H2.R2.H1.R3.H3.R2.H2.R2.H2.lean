import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R2.H2.R2
-- Credit: @tomo3141592653
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2
-- Elementary residue arithmetic modulo 4 and modulo 3.

namespace OMA.E1052X

lemma sq_mod4 {p : ℕ} (h : p % 4 = 1 ∨ p % 4 = 3) (k : ℕ) : (p ^ 2) ^ k % 4 = 1 := by
  have h2 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h <;> rw [h]
  rw [Nat.pow_mod, h2, Nat.one_pow]

theorem t2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp h2 h3 he
  obtain ⟨k, rfl⟩ := he
  have hs := sq_mod4 (Or.inr h3) k
  have key : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, hs, h3]
  have hN : 1 + p ^ (2 * k + 1) ≠ 0 := by omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hN).mp
  omega

end OMA.E1052X

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R2_H2_R2.H2 :=
  OMA.E1052X.t2
