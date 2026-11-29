import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro p e
  refine ⟨?_, ?_⟩
  · rintro ⟨hp2, ⟨k, rfl⟩⟩
    have h1 : p ≡ 2 [MOD 3] := hp2
    have hsq : p ^ 2 ≡ 1 [MOD 3] := (h1.pow 2).trans (by decide)
    have hpow : p ^ (2 * k + 1) ≡ 2 [MOD 3] := by
      rw [pow_succ, pow_mul]
      simpa [one_pow] using (hsq.pow k).mul h1
    change p ^ (2 * k + 1) % 3 = 2 % 3 at hpow
    omega
  · rintro (hp1 | ⟨hp2, ⟨k, rfl⟩⟩)
    · have hpow : p ^ e ≡ 1 ^ e [MOD 3] := Nat.ModEq.pow e hp1
      simp [Nat.ModEq] at hpow
      omega
    · rw [← two_mul, pow_mul]
      have h1 : p ≡ 2 [MOD 3] := hp2
      have hsq : p ^ 2 % 3 = 1 := by
        have h2 := (h1.pow 2).trans (by decide : 2 ^ 2 ≡ 1 [MOD 3])
        simpa [Nat.ModEq] using h2
      have hpow : (p ^ 2) ^ k ≡ 1 ^ k [MOD 3] := Nat.ModEq.pow k hsq
      simp [Nat.ModEq] at hpow
      omega
