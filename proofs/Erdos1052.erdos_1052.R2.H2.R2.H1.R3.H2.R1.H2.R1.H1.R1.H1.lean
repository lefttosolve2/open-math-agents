import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro k p hk hp hp13
  dsimp only
  intro h5 hpL
  have hk5 : 5 ≤ k := by
    by_contra! h
    interval_cases k <;> first | exact absurd h5 (by decide) | (have := Nat.le_of_dvd (by decide) hpL; omega)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h8a : 8 ∣ 2 ^ (k + 1) := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
  have h8b : 8 ∣ 2 ^ (2 * k + 1) := (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_dvd_pow 2 (by omega)
  have hcop : Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
    rw [show 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1) = 2 ^ (k + 2) + (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) by
      rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [pow_succ, mul_comm]]; omega, Nat.coprime_add_self_right]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨(2 ^ (2 * k + 1) - 2 ^ (k + 1)) / 2, by omega⟩)
  have hmod15 : ∀ n, 2 ^ n % 15 = 2 ^ (n % 4) % 15 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h1 := hmod15 (k + 1)
  have h2 := hmod15 (2 * k + 1)
  refine ⟨hk5, hcop, by omega, by omega, ?_⟩
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
  · rw [show (k + 1) % 4 = 1 by omega] at h1; rw [show (2 * k + 1) % 4 = 1 by omega] at h2; omega
  · rw [show (k + 1) % 4 = 2 by omega] at h1; rw [show (2 * k + 1) % 4 = 3 by omega] at h2; left; omega
  · rw [show (k + 1) % 4 = 3 by omega] at h1; rw [show (2 * k + 1) % 4 = 1 by omega] at h2; right; omega
  · rw [show (k + 1) % 4 = 0 by omega] at h1; rw [show (2 * k + 1) % 4 = 3 by omega] at h2; omega
