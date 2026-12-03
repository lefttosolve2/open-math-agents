import OMAStatements.S_arxiv_2005_07736

open OMA.S_arxiv_2005_07736

private def N0 : Matrix (Fin 4) (Fin 4) ℤ := M0 - 1
private def N1 : Matrix (Fin 4) (Fin 4) ℤ := M1 - 1

private lemma N0_pow_four : N0 ^ 4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma N1_sq : N1 ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma M0_pow_formula (k : ℕ) :
    M0 ^ k = 1 + (k : ℤ) • N0 + ((k.choose 2 : ℕ) : ℤ) • N0 ^ 2 +
      ((k.choose 3 : ℕ) : ℤ) • N0 ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM0 : M0 = 1 + N0 := by unfold N0; abel
    rw [pow_succ, ih, hM0]
    have h4 : N0 ^ 3 * N0 = 0 := by
      have : N0 ^ 3 * N0 = N0 ^ 4 := (pow_succ N0 3).symm
      rw [this, N0_pow_four]
    have h3 : N0 ^ 2 * N0 = N0 ^ 3 := (pow_succ N0 2).symm
    have h2 : N0 * N0 = N0 ^ 2 := (sq N0).symm
    have hc2 : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + (k : ℤ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    have hc3 : ((k + 1).choose 3 : ℤ) = (k.choose 3 : ℤ) + (k.choose 2 : ℤ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, h2, h3, h4, smul_zero, add_zero]
    rw [hc2, hc3]
    push_cast
    simp only [add_smul, one_smul]
    abel

private lemma M1_pow_formula (k : ℕ) :
    M1 ^ k = 1 + (k : ℤ) • N1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM1 : M1 = 1 + N1 := by unfold N1; abel
    rw [pow_succ, ih, hM1]
    have h2 : N1 * N1 = 0 := by rw [← sq, N1_sq]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, h2, smul_zero, add_zero]
    push_cast
    simp only [add_smul, one_smul]
    abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp2 hp3
    have hp5 : 3 < p := by
      have h2 := hp.two_le
      omega
    rw [M0_pow_formula p]
    have hd2 : p ∣ p.choose 2 := hp.dvd_choose_self (by norm_num) (by omega)
    have hd3 : p ∣ p.choose 3 := hp.dvd_choose_self (by norm_num) hp5
    have h0 : ((p : ℤ) : ZMod p) = 0 := by simp
    have h2 : (((p.choose 2 : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hd2
    have h3 : (((p.choose 3 : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hd3
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, h0, h2, h3, zero_mul, add_zero]
    simp [Matrix.one_apply]
  · rw [M0_pow_formula 4]
    have h0 : (((4 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    have h0' : (4 : ZMod 2) = 0 := by decide
    have h2 : (((Nat.choose 4 2 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    have h3 : (((Nat.choose 4 3 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat,
      h0, h0', h2, h3, zero_mul, add_zero]
    simp [Matrix.one_apply, h0']
  · rw [M0_pow_formula 9]
    have h0 : (((9 : ℕ) : ℤ) : ZMod 3) = 0 := by decide
    have h0' : (9 : ZMod 3) = 0 := by decide
    have h2 : (((Nat.choose 9 2 : ℕ) : ℤ) : ZMod 3) = 0 := by decide
    have h3 : (((Nat.choose 9 3 : ℕ) : ℤ) : ZMod 3) = 0 := by decide
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_ofNat,
      h0, h0', h2, h3, zero_mul, add_zero]
    simp [Matrix.one_apply, h0']
  · intro p hp
    rw [M1_pow_formula p]
    have h0 : ((p : ℤ) : ZMod p) = 0 := by simp
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, h0, zero_mul, add_zero]
    simp [Matrix.one_apply]
