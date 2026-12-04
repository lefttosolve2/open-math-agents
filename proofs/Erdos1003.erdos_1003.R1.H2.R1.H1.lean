import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1

-- Step Erdos1003.erdos_1003.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1003.erdos_1003.R1.H2.R1
-- Credit: @ehsanmok

theorem OMA.erdos1003_pf2204 : Nat.primeFactors 2204 = {2, 19, 29} := by
  have h : (2204 : ℕ) = 2 ^ 2 * 19 * 29 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
  decide

theorem OMA.erdos1003_pf2205 : Nat.primeFactors 2205 = {3, 5, 7} := by
  have h : (2205 : ℕ) = 3 ^ 2 * 5 * 7 ^ 2 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), Nat.primeFactors_pow _ (by norm_num),
    Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  decide

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R1.H1 := by
  intro N hN
  refine ⟨2204, by omega, by norm_num, ?_⟩
  rw [show (2204 + 1 : ℕ) = 2205 by norm_num, OMA.erdos1003_pf2204, OMA.erdos1003_pf2205]
  decide
