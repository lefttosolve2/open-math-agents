import OMAStatements.S_mo_420327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  have hmod1 : (2 : ℕ) ^ 1092 % 1194649 = 1 := by
    have hpow : (2 : ℕ) ^ 1092 = ((2 : ℕ) ^ 84) ^ 13 := by
      rw [← pow_mul]
    have hr : (2 : ℕ) ^ 84 % 1194649 = 230431 := by norm_num
    rw [hpow, Nat.pow_mod, hr]
  have h1 : (1194649 : ℕ) ∣ (2 : ℕ) ^ 1092 - 1 := by
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (2 : ℕ) ^ 1092 by
      have hp : 0 < (2 : ℕ) ^ 1092 := by positivity
      omega)).mp
    change (1 : ℕ) % 1194649 = (2 : ℕ) ^ 1092 % 1194649
    norm_num [hmod1]
  have hmod2 : (2 : ℕ) ^ 3510 % 12327121 = 1 := by
    have hpow : (2 : ℕ) ^ 3510 = ((2 : ℕ) ^ 78) ^ 45 := by
      rw [← pow_mul]
    have hr : (2 : ℕ) ^ 78 % 12327121 = 5715253 := by norm_num
    rw [hpow, Nat.pow_mod, hr]
  have h2 : (12327121 : ℕ) ∣ (2 : ℕ) ^ 3510 - 1 := by
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (2 : ℕ) ^ 3510 by
      have hp : 0 < (2 : ℕ) ^ 3510 := by positivity
      omega)).mp
    change (1 : ℕ) % 12327121 = (2 : ℕ) ^ 3510 % 12327121
    norm_num [hmod2]
  norm_num [OMA.S_mo_420327.geometricQuotient, h1, h2]
