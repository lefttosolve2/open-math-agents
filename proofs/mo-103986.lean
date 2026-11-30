import OMAStatements.S_mo_103986

open OMA.S_mo_103986 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_103986.main := by
  intro h
  have hc : ((∑ i ∈ Finset.range 3, (X : Polynomial ℕ) ^ i) ^ 23).coeff 23 = 9513228123 := by
    rw [show (∑ i ∈ Finset.range 3, (X : Polynomial ℕ) ^ i) = (X + 1) + X ^ 2 by
      simp [Finset.sum_range_succ, add_comm], add_pow, finsetSum_coeff]
    simp only [coeff_mul_natCast, ← pow_mul, coeff_mul_X_pow', coeff_X_add_one_pow]
    decide +kernel
  have hM : 9513228123 ≤ M 2 23 := by
    rw [← hc]
    exact Finset.le_sup (f := fun k => ((∑ i ∈ Finset.range 3, (X : Polynomial ℕ) ^ i) ^ 23).coeff k)
      (by decide : 23 ∈ Finset.range 47)
  have hC : OMA.S_mo_103986.C 2 23 ≤ 3155170590 := by decide +kernel
  have h23 := h 2 23
  rw [show Nat.choose (2 + 1) ((2 + 1) / 2) = 3 by decide] at h23
  omega
