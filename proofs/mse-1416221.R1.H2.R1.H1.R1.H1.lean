import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1.H1 := by
  intro h q hq hq2 hdvd
  have hm : mersenne q = 2 ^ q - 1 := rfl
  rw [hm] at hdvd ⊢
  apply h q hq hq2
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have h2qm : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by decide)
  have hexp : 2 ^ q - 1 - 1 = 2 * (2 ^ (q - 1) - 1) := by omega
  rw [hexp, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num] at hdvd
  have hpow_pos : 1 ≤ 9 ^ (2 ^ (q - 1) - 1) := Nat.one_le_pow _ _ (by decide)
  have hmod_gt : 1 < 2 ^ q - 1 := by
    have : 2 ^ 3 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hEq : 9 ^ (2 ^ (q - 1) - 1) = (2 ^ q - 1) * k + 1 := by omega
  rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_gt]
