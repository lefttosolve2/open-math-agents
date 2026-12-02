import OMAStatements.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose U hU using fun j => hdiv P.det hdet (T j)
  refine ⟨OMA.S_mo_344894.matVecMul P.adjugate U, ?_⟩
  ext i
  unfold OMA.S_mo_344894.matVecMul
  have h1 : (∑ j : Fin n, P i j • ∑ k : Fin n, P.adjugate j k • U k) =
      ∑ k : Fin n, (∑ j : Fin n, P i j * P.adjugate j k) • U k := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    congr 1
    ext k
    rw [Finset.sum_smul]
  rw [h1]
  have h2 : ∀ k : Fin n, (∑ j : Fin n, P i j * P.adjugate j k) =
      (P.det • (1 : Matrix (Fin n) (Fin n) R)) i k := by
    intro k
    have := congr_fun (congr_fun (Matrix.mul_adjugate P) i) k
    simpa [Matrix.mul_apply] using this
  simp_rw [h2, Matrix.smul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp [hU i]
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
