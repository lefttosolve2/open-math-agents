import OMAStatements.S_mo_452110
open OMA.S_mo_452110
namespace OMAAux_S_mo_452110

theorem main_aux :
    ∀ {K : Type*} [Field K] [Infinite K] (m n : ℕ),
      ∃ A : Matrix (Fin m) (Fin n) K,
        ∀ (k : ℕ) (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
          (A.submatrix rows cols).det ≠ 0  := by
  intro K _ _ m n
  classical
  let I := Σ k : Fin (m + 1), (Fin k.val ↪ Fin m) × (Fin k.val ↪ Fin n)
  let P : MvPolynomial (Fin m × Fin n) K :=
    ∏ x : I, ((Matrix.mvPolynomialX (Fin m) (Fin n) K).submatrix x.2.1 x.2.2).det
  have ev : ∀ (v : Fin m × Fin n → K) (k : ℕ) (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      MvPolynomial.eval v (((Matrix.mvPolynomialX (Fin m) (Fin n) K).submatrix rows cols).det) =
        ((Matrix.of fun i j => v (i, j)).submatrix rows cols).det := by
    intro v k rows cols
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX]
  have P0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun x _ h => ?_
    obtain ⟨k, rows, cols⟩ := x
    have := congrArg (MvPolynomial.eval fun p : Fin m × Fin n => if ∃ i, p = (rows i, cols i) then (1 : K) else 0) h
    rw [ev, map_zero] at this
    have e : ((Matrix.of fun (i : Fin m) (j : Fin n) => (if ∃ l, (i, j) = (rows l, cols l) then (1 : K) else 0)).submatrix rows cols) = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨l, hl⟩
        rw [Prod.mk.injEq] at hl
        exact (rows.injective hl.1).trans (cols.injective hl.2).symm
      · rintro rfl
        exact ⟨i, rfl⟩
    rw [e, Matrix.det_one] at this
    exact one_ne_zero this
  have : ∃ v : Fin m × Fin n → K, MvPolynomial.eval v P ≠ 0 := by
    by_contra h
    apply P0
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero]
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := this
  refine ⟨Matrix.of fun i j => v (i, j), fun k rows cols => ?_⟩
  have hk : k < m + 1 := by
    have := Fintype.card_le_of_embedding rows
    rw [Fintype.card_fin, Fintype.card_fin] at this
    omega
  have := Finset.prod_ne_zero_iff.mp (show ∏ x : I, MvPolynomial.eval v
      (((Matrix.mvPolynomialX (Fin m) (Fin n) K).submatrix x.2.1 x.2.2).det) ≠ 0 by rwa [← map_prod]) ⟨⟨k, hk⟩, rows, cols⟩ (Finset.mem_univ _)
  rwa [ev] at this
end OMAAux_S_mo_452110

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by exact @OMAAux_S_mo_452110.main_aux
