import OMAStatements.S_mo_403462

-- Disproof for d = 1. The pair (0, 1) has a positive semidefinite first part, but it is not in the
-- cone: if the matrix part of a nonnegative combination vanishes then every c i * (h i 0)^2 is
-- zero, so every c i * h i 0 is zero and the vector part vanishes too.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403462.main) := by
  intro hmain
  have h1 := hmain 1 le_rfl
  have hmem : ((0 : Matrix (Fin 1) (Fin 1) ℝ), (fun _ : Fin 1 => (1 : ℝ))) ∈
      OMA.S_mo_403462.cone 1 := by
    rw [h1]
    exact Matrix.PosSemidef.zero
  obtain ⟨n, c, h, hc, hx⟩ := hmem
  have hM : (0 : Matrix (Fin 1) (Fin 1) ℝ) = ∑ i, c i • Matrix.vecMulVec (h i) (h i) :=
    congrArg Prod.fst hx
  have hv : (fun _ : Fin 1 => (1 : ℝ)) = ∑ i, c i • h i := congrArg Prod.snd hx
  have hM0 : ∑ i, c i * (h i 0 * h i 0) = 0 := by
    have h00 := congrFun (congrFun hM 0) 0
    simp only [Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul] at h00
    exact h00.symm
  have hz : ∀ i ∈ Finset.univ, c i * (h i 0 * h i 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hc i) (mul_self_nonneg _))).mp hM0
  have hv0 : (1 : ℝ) = ∑ i, c i * h i 0 := by
    have h0 := congrFun hv 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact h0
  have hsum : ∑ i, c i * h i 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases mul_eq_zero.mp (hz i hi) with h0 | h0
    · rw [h0, zero_mul]
    · rw [mul_self_eq_zero.mp h0, mul_zero]
  linarith
