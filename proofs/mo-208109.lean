import OMAStatements.S_mo_208109

open Matrix

namespace OMA_mo_208109

private lemma sum_sq_eigenvalues_eq_sum_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∑ i : Fin n, (hM.eigenvalues i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
  -- Use spectral theorem: M = U * diagonal (eigenvalues) * Uᴴ where U is unitary
  have hspec := hM.spectral_theorem
  have htr_eig : (M * M).trace = ∑ i : Fin n, (hM.eigenvalues i) ^ 2 := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let Λ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hM.eigenvalues
    have hU : U * star U = 1 := by
      have := (hM.eigenvectorUnitary.2).2
      simpa [U] using this
    have hU' : star U * U = 1 := by
      have := (hM.eigenvectorUnitary.2).1
      simpa [U] using this
    have hM_eq : M = U * Λ * star U := by
      simpa [U, Λ, Unitary.conjStarAlgAut_apply] using hspec
    have hM2 : M * M = U * (Λ * Λ) * star U := by
      calc M * M = (U * Λ * star U) * (U * Λ * star U) := by rw [hM_eq]
        _ = U * Λ * (star U * U) * Λ * star U := by simp only [Matrix.mul_assoc]
        _ = U * Λ * 1 * Λ * star U := by rw [hU']
        _ = U * (Λ * Λ) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hM2, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
    simp [Λ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sq]
  rw [← htr_eig, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsym : M j i = M i j := by
    have := congrFun (congrFun hM.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hsym, sq]

end OMA_mo_208109

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (OMA.S_mo_208109.D x).IsHermitian := by
    ext i j
    simp [OMA.S_mo_208109.D, dist_comm]
  have hH : (OMA.S_mo_208109.H x).IsHermitian := by
    ext i j
    simp [OMA.S_mo_208109.H, dist_comm]
  refine ⟨hD, hH, ?_, ?_, ?_⟩
  · rw [OMA_mo_208109.sum_sq_eigenvalues_eq_sum_sq hD]
    rfl
  · rw [OMA_mo_208109.sum_sq_eigenvalues_eq_sum_sq hH,
      OMA_mo_208109.sum_sq_eigenvalues_eq_sum_sq hD]
    -- Show ∑ i, ∑ j, (H x i j)^2 ≤ (∑ i, ∑ j, H x i j)^2 using nonnegativity of H x i j
    have hnn : ∀ p : Fin n × Fin n, 0 ≤ OMA.S_mo_208109.H x p.1 p.2 := fun p => by
      dsimp [OMA.S_mo_208109.H]; positivity
    have hprod_eq1 : (∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.H x i j) ^ 2) =
        ∑ p : Fin n × Fin n, (OMA.S_mo_208109.H x p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => (OMA.S_mo_208109.H x p.1 p.2) ^ 2)).symm
    have hprod_eq2 : (∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.D x i j) ^ 2) =
        ∑ p : Fin n × Fin n, OMA.S_mo_208109.H x p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => OMA.S_mo_208109.H x p.1 p.2)).symm
    rw [hprod_eq1, hprod_eq2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => hnn p
  · rw [OMA_mo_208109.sum_sq_eigenvalues_eq_sum_sq hH,
      OMA_mo_208109.sum_sq_eigenvalues_eq_sum_sq hD]
    have hprod_eq1 : (∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.H x i j) ^ 2) =
        ∑ p : Fin n × Fin n, (OMA.S_mo_208109.H x p.1 p.2) ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => (OMA.S_mo_208109.H x p.1 p.2) ^ 2)).symm
    have hprod_eq2 : (∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.D x i j) ^ 2) =
        ∑ p : Fin n × Fin n, OMA.S_mo_208109.H x p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => OMA.S_mo_208109.H x p.1 p.2)).symm
    rw [hprod_eq1, hprod_eq2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun _ => (1 : ℝ)) (fun p : Fin n × Fin n => OMA.S_mo_208109.H x p.1 p.2)
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hcs
