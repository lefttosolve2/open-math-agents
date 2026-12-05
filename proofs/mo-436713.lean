import OMAStatements.S_mo_436713

open Matrix
open scoped Kronecker

private theorem triangular_diagonal_mul {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : BlockTriangular M id) (hN : BlockTriangular N id) (j : Fin n) :
    (M * N) j j = M j j * N j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM h, zero_mul]
    · rw [hN h, mul_zero]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_436713.main := by
  constructor
  · intro m n A P h w
    have aux (w : List (Fin m)) :
        let W := (P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)
        BlockTriangular W id ∧ ∀ j, 0 ≤ W j j := by
      induction w with
      | nil => simpa using (show BlockTriangular (1 : Matrix (Fin n) (Fin n) ℝ) id ∧
          ∀ j, 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) j j from
          ⟨blockTriangular_one, fun j => by simp⟩)
      | cons i w ih =>
        have hmul : (P : Matrix _ _ ℝ) * (A i * (w.map A).prod) * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ) =
            ((P : Matrix _ _ ℝ) * A i * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) *
              ((P : Matrix _ _ ℝ) * (w.map A).prod * (↑(P⁻¹) : Matrix (Fin n) (Fin n) ℝ)) := by
          symm
          have hpinv : (P⁻¹).val * P.val = 1 := P.inv_val
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (P⁻¹).val P.val, hpinv, Matrix.one_mul]
        simp only [List.map_cons, List.prod_cons, hmul]
        exact ⟨(h i).1.mul ih.1, fun j => by
          rw [triangular_diagonal_mul (h i).1 ih.1]
          exact mul_nonneg ((h i).2 j) (ih.2 j)⟩
    rw [← Matrix.trace_units_conj P]
    exact Finset.sum_nonneg fun j _ => (aux w).2 j
  · intro m n A w
    let conj : ℂ →+* ℂ := starRingEnd ℂ
    have product (w : List (Fin m)) :
        (w.map fun i => A i ⊗ₖ (A i).map star).prod =
          (w.map A).prod ⊗ₖ ((w.map A).prod).map conj := by
      induction w with
      | nil => simp [Matrix.map_one]
      | cons i w ih =>
        simp only [List.map_cons, List.prod_cons, ih, ← Matrix.mul_kronecker_mul]
        rw [Matrix.map_mul (f := conj)]
        rfl
    rw [product, Matrix.trace_kronecker]
    have h (M : Matrix (Fin n) (Fin n) ℂ) : (M.map conj).trace = star M.trace := by
      simp [Matrix.trace, Matrix.diag, conj]
    rw [h]
    exact ⟨by simp [Complex.mul_im, Complex.conj_im, Complex.conj_re]; ring,
      by simp [Complex.mul_re, Complex.conj_im, Complex.conj_re]; nlinarith only
        [sq_nonneg ((w.map A).prod.trace.re), sq_nonneg ((w.map A).prod.trace.im)]⟩
