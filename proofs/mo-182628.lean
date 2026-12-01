import OMAStatements.S_mo_182628

open Polynomial OMA.S_mo_182628

theorem OMA.solution : type_of% @OMA.S_mo_182628.main := by
  intro p a b hp hb hpos hort hrec
  have hdiag (n : ℕ) : diagonal (p n) = a n := by
    unfold diagonal
    rw [hrec n]
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, hort,
      Nat.succ_ne_self, if_false, if_true, mul_zero, mul_one, zero_add]
    cases n with
    | zero => simp [hb]
    | succ n => simp
  have hstep (n : ℕ) :
      recurrenceRemainder (b n • p (n - 1), p n) = b (n + 1) • p (n + 1) := by
    simp only [recurrenceRemainder, hdiag, hrec]
    abel
  have hoff (n : ℕ) : offDiagonal (b n • p (n - 1), p n) = b (n + 1) := by
    rw [offDiagonal, hstep]
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, hort, if_true, mul_one]
    rw [← sq, Real.sqrt_sq (hpos n).le]
  have hstate (n : ℕ) : polynomials n = (b n • p (n - 1), p n) := by
    induction n with
    | zero => simp [polynomials, hb, hp]
    | succ n =>
      rename_i ih
      simp only [polynomials, ih, hoff, hstep, Nat.add_sub_cancel]
      rw [smul_smul, inv_mul_cancel₀ (hpos n).ne', one_smul]
  intro n
  rw [hstate]
  exact ⟨(hdiag n).symm, (hoff n).symm⟩
