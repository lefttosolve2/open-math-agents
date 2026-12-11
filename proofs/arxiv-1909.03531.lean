import OMAStatements.S_arxiv_1909_03531

open OMA.S_arxiv_1909_03531
open Polynomial

private lemma eval_derivative_det {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) :
    (derivative A.det).eval 0 =
      ∑ j, ((A.map (evalRingHom 0)).updateCol j (fun i => (derivative (A i j)).eval 0)).det := by
  simp only [Matrix.det_apply', derivative_sum, ← map_intCast (C : R →+* Polynomial R),
    derivative_C_mul, derivative_prod_finset, eval_finsetSum, eval_mul, eval_C, eval_prod,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk), Matrix.map_apply, coe_evalRingHom]

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ
  let M := hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a.val
  let B := hookMatrix x θ a.val
  change (derivative M.det).eval 0 = _
  have hB : M.map (evalRingHom 0) = B := by
    ext i j
    by_cases h : j.val = 0 <;> simp [M, B, hookMatrix, h]
  rw [eval_derivative_det, hB]
  have hderiv (i j : Fin n) : (derivative (M i j)).eval 0 =
      if j.val = 0 then 0 else (exponent a.val j.val : MvPolynomial (Fin n ⊕ Fin n) ℚ) *
        x i ^ (exponent a.val j.val - 1) := by
    by_cases h : j.val = 0 <;> simp [M, hookMatrix, h, derivative_pow, derivative_add]
  have hvanish (j : Fin n) (hj : j.val ≠ a.val + 1) :
      (B.updateCol j (fun i => (derivative (M i j)).eval 0)).det = 0 := by
    by_cases hj0 : j.val = 0
    · simp_rw [hderiv, if_pos hj0]
      exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => Matrix.updateCol_self)
    by_cases he : exponent a.val j.val = 0
    · simp_rw [hderiv, if_neg hj0, he, Nat.cast_zero, zero_mul]
      exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => Matrix.updateCol_self)
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk0 : k.val ≠ 0 := by
      dsimp [k]
      unfold exponent at he
      split at he <;> omega
    have hkj : k ≠ j := by
      intro h
      have := congrArg Fin.val h
      dsimp [k] at this
      omega
    have hexp : exponent a.val k.val = exponent a.val j.val - 1 := by
      unfold exponent
      dsimp [k]
      split <;> split <;> omega
    have hcol : (fun i => (derivative (M i j)).eval 0) =
        (exponent a.val j.val : MvPolynomial (Fin n ⊕ Fin n) ℚ) • (fun i => B i k) := by
      funext i
      rw [hderiv, if_neg hj0]
      simp [B, hookMatrix, hk0, hexp, Pi.smul_apply, smul_eq_mul]
    rw [hcol, Matrix.det_updateCol_smul]
    simp [Matrix.det_updateCol_eq_zero (M := B) hkj]
  split_ifs with h
  · let t : Fin n := ⟨a.val + 1, h⟩
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · have ht0 : t.val ≠ 0 := by simp [t]
      have ht : exponent a.val t.val = a.val + 1 := by simp [exponent, t]
      have hcol : (fun i => (derivative (M i t)).eval 0) =
          ((a.val + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) • (fun i => x i ^ a.val) := by
        funext i
        simp [hderiv, ht0, ht, Pi.smul_apply, smul_eq_mul]
      rw [hcol, Matrix.det_updateCol_smul]
      have hmatrix : B.updateCol t (fun i => x i ^ a.val) =
          hookMatrix x θ (a.val + 1) := by
        ext i j
        by_cases hje : j = t
        · subst j
          simp [hookMatrix, exponent, t]
        · have heq : j.val ≠ a.val + 1 := fun eq => hje (Fin.ext eq)
          have hexp : exponent a.val j.val = exponent (a.val + 1) j.val := by
            unfold exponent
            split <;> split <;> omega
          rw [Matrix.updateCol_ne hje]
          simp [B, hookMatrix, hexp]
      rw [hmatrix]
    · intro j _ hj
      exact hvanish j fun eq => hj (Fin.ext eq)
  · apply Finset.sum_eq_zero
    intro j _
    exact hvanish j (by omega)
