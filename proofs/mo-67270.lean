import OMAStatements.S_mo_67270

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  let σ : Equiv.Perm (Fin 4 × Fin 2) :=
    { toFun := fun p => if p.2 = 0 then (p.1 + 1, 0) else (p.1 + 2, 1)
      invFun := fun p => if p.2 = 0 then (p.1 - 1, 0) else (p.1 - 2, 1)
      left_inv := fun ⟨i, r⟩ => by fin_cases i <;> fin_cases r <;> decide
      right_inv := fun ⟨i, r⟩ => by fin_cases i <;> fin_cases r <;> decide }
  let A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
    Matrix.of fun p q => if q = σ p then 1 else 0
  let B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
    Matrix.of fun p q => A q p
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i r s
    change (if (i, s) = σ (i, r) then (1 : ℚ) else 0) = 0
    fin_cases i <;> fin_cases r <;> fin_cases s <;> decide
  · intro i j
    change Matrix.det (Matrix.of fun r s : Fin 2 => A (i, r) (j, s)) = 0
    rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> simp [A, σ]
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [A, B, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hiff : σ p = σ q ↔ p = q := σ.injective.eq_iff
    by_cases hpq : p = q
    · simp [hpq]
    · have hne : σ p ≠ σ q := fun h => hpq (hiff.mp h)
      simp [hpq, hne]
