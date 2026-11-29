import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @diesimones
-- H1 := ∀ p : ℕ, p.Prime → 3 ≤ p →     1 ≤ (1 + p).factorization 2 ∧       (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧       (p % 4 = 1 → (1 + p).factorization 2 = 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h0 : 1 + p ≠ 0 := by omega
  have key : ∀ k, 2 ^ k ∣ 1 + p ↔ k ≤ (1 + p).factorization 2 := fun k =>
    Nat.prime_two.pow_dvd_iff_le_factorization h0
  have a : 1 ≤ (1 + p).factorization 2 := (key 1).mp (by norm_num; omega)
  refine ⟨a, fun h => (key 2).mp (by norm_num; omega), fun h => ?_⟩
  have b : ¬ 2 ≤ (1 + p).factorization 2 := fun hb => by
    have := (key 2).mpr hb
    norm_num at this
    omega
  omega

