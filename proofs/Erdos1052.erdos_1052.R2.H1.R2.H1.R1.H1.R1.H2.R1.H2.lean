import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro p e hp hp2 hpar
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hmod4 : p ^ e % 4 = 1 := by
    rcases hpar with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul]
      have hsq : p ^ 2 % 4 = 1 := by obtain ⟨m, rfl⟩ := hp_odd; ring_nf; omega
      have h1 : (p ^ 2) ^ k ≡ 1 ^ k [MOD 4] := Nat.ModEq.pow k hsq
      simpa [Nat.ModEq] using h1
    · have h1 : p ^ e ≡ 1 ^ e [MOD 4] := Nat.ModEq.pow e hp4
      simpa [Nat.ModEq] using h1
  have h2dvd : 2 ^ 1 ∣ 1 + p ^ e := by omega
  have h4not : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2dvd
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h =>
    h4not ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h)
  omega
