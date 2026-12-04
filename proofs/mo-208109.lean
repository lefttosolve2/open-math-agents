import OMAStatements.S_mo_208109

open Matrix OMA.S_mo_208109

private theorem eigenvalueSquares {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) : ∑ i, (h.eigenvalues i)^2 = ∑ i, ∑ j, (A i j)^2 := by
  have htrace : (A^2).trace = ∑ i, (h.eigenvalues i)^2 := by
    let e := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
    have hA : A = e (diagonal h.eigenvalues) := by simpa [e] using h.spectral_theorem
    conv_lhs => rw [hA, ← map_pow]
    change (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
      ((diagonal h.eigenvalues)^2)).trace = _
    rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp [pow_two, diagonal_mul_diagonal, trace]
  rw [← htrace, pow_two, trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have heq : A j i = A i j := by
    have hh := congr_fun (congr_fun h.eq i) j
    simpa using hh
  rw [heq, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hd : (D x).IsHermitian := by
    ext i j
    simp [D, dist_comm]
  have hh : (H x).IsHermitian := by
    ext i j
    simp [H, dist_comm]
  refine ⟨hd, hh, ?_⟩
  dsimp
  rw [eigenvalueSquares hd, eigenvalueSquares hh]
  change (∑ i, ∑ j, H x i j) = _ ∧ _ ∧ _
  refine ⟨rfl, ?_, ?_⟩
  · simpa [D, H, Fintype.sum_prod_type] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun p : Fin n × Fin n => H x p.1 p.2)
        (fun p _ => by simp [H]))
  · simpa [D, H, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, pow_two] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun p : Fin n × Fin n => H x p.1 p.2))
