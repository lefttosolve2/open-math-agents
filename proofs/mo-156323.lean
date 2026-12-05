import OMAStatements.S_mo_156323

open Matrix OMA.S_mo_156323

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  let z := (1 - x)⁻¹
  let c := x - 1
  let N : Matrix (Fin r) (Fin r) ℂ := z • A
  let G : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ Finset.range r, N ^ j
  let T : Matrix (Fin r) (Fin r) ℂ := c • 1 + A
  let Z : Matrix (Fin r) (Fin r) ℂ := c⁻¹ • G
  have hc : c ≠ 0 := sub_ne_zero.mpr hx
  have hcz : c * z = (-1 : ℂ) := by
    dsimp [c, z]
    rw [show x - 1 = -(1 - x) by ring, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)]
  have hT : T = c • (1 - N) := by
    dsimp only [T, N]
    rw [smul_sub, smul_smul, hcz, neg_one_smul, sub_neg_eq_add]
  have hN : N ^ r = 0 := by simp [N, smul_pow, hA]
  have hG₁ : G * (1 - N) = 1 := by
    simpa [G, hN] using geom_sum_mul_neg N r
  have hG₂ : (1 - N) * G = 1 := by
    simpa [G, hN] using mul_neg_geom_sum N r
  have hZT : Z * T = 1 := by
    unfold Z
    rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, hG₁]
  have hTZ : T * Z = 1 := by
    unfold Z
    rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hG₂]
  letI : Invertible T := ⟨Z, hZT, hTZ⟩
  have hInv : ⅟ T = -(z • G) := by
    change c⁻¹ • G = _
    have hh : c⁻¹ = -z := by dsimp [c, z]; rw [show x - 1 = -(1 - x) by ring, neg_inv]
    rw [hh, neg_smul]
  have hNdet : (1 - N).det = 1 := by
    have hpoly : N.charpoly - Polynomial.X ^ Fintype.card (Fin r) = 0 :=
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨r, hN⟩).eq_zero
    have he := congrArg (Polynomial.eval (1 : ℂ)) (sub_eq_zero.mp hpoly)
    simpa [Matrix.eval_charpoly] using he
  have hTdet : T.det = (x - 1) ^ r := by simp [hT, hNdet, c]
  have hb : Matrix.scalar (Fin n ⊕ Fin r) x - splitMatrix D B C A =
      fromBlocks (Matrix.scalar (Fin n) x - D) (-B) C T := by
    ext i j
    cases i <;> cases j
    <;> simp [splitMatrix, T, c, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    all_goals split_ifs <;> ring
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hb, Matrix.det_fromBlocks₂₂, hTdet, hInv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  congr 2
  rw [sub_sub]
  rfl
