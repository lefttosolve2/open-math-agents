import OMAReductions.R_mse_1416221_R1_H2_R1_H1_R1

-- Step mse-1416221.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction mse-1416221.R1.H2.R1.H1.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_mse_1416221_R1_H2_R1_H1_R1.H1 := by
  intro h q hq hq2 hdvd
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hone : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have hM : 1 < mersenne q := by unfold mersenne; omega
  have hexp : 9 ^ (2 ^ (q - 1) - 1) = 3 ^ (mersenne q - 1) := by
    rw [show (9:ℕ) = 3 ^ 2 by norm_num, ← pow_mul]
    congr 1
    unfold mersenne
    omega
  have h1 : 1 ≤ 3 ^ (mersenne q - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hmod : 1 ≡ 3 ^ (mersenne q - 1) [MOD mersenne q] := (Nat.modEq_iff_dvd' h1).mpr hdvd
  have hres : 3 ^ (mersenne q - 1) % mersenne q = 1 :=
    by
    have e : 3 ^ (mersenne q - 1) % mersenne q = 1 % mersenne q := hmod.symm
    rw [e]; exact Nat.mod_eq_of_lt hM
  have hfin : 9 ^ (2 ^ (q - 1) - 1) % (2 ^ q - 1) = 1 := by
    rw [hexp]; exact hres
  exact h q hq hq2 hfin
