import OMAStatements.S_mo_208109

-- Problem: Relation between Euclidean distance matrices and squared-distance matrices
-- Upstream: formal-conjectures statements/mo-208109.lean:0 (declaration OMA.S_mo_208109.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

private lemma sum_eigenvalues_sq_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i) ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  have hspec := hA.conjStarAlgAut_star_eigenvectorUnitary
  have hsq :
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star hA.eigenvectorUnitary) (A * A) =
      Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) := by
    rw [map_mul, hspec, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [sq]
  have htr1 :
      Matrix.trace
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star hA.eigenvectorUnitary) (A * A)) =
      ∑ i, (hA.eigenvalues i) ^ 2 := by
    rw [hsq, Matrix.trace_diagonal]
  have htr2 :
      Matrix.trace
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) (star hA.eigenvectorUnitary) (A * A)) =
      Matrix.trace (A * A) := by
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_cycle]
    have hu : star (↑(star hA.eigenvectorUnitary) : Matrix (Fin n) (Fin n) ℝ) *
        (↑(star hA.eigenvectorUnitary) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (star hA.eigenvectorUnitary).prop
    rw [hu, one_mul]
  have htr3 : Matrix.trace (A * A) = ∑ i, ∑ j, (A i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : A j i = A i j := by
      have := congr_fun (congr_fun hA j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, sq]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hD : (OMA.S_mo_208109.D x).IsHermitian := by
    ext i j
    simp [OMA.S_mo_208109.D, Matrix.conjTranspose_apply, dist_comm]
  have hH : (OMA.S_mo_208109.H x).IsHermitian := by
    ext i j
    simp [OMA.S_mo_208109.H, Matrix.conjTranspose_apply, dist_comm]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.H x i j) ^ 2 =
      ∑ p : Fin n × Fin n, (OMA.S_mo_208109.H x p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n => (OMA.S_mo_208109.H x p.1 p.2) ^ 2)).symm
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (OMA.S_mo_208109.D x i j) ^ 2 =
      ∑ p : Fin n × Fin n, OMA.S_mo_208109.H x p.1 p.2 := by
    rw [Fintype.sum_prod_type (fun p : Fin n × Fin n => OMA.S_mo_208109.H x p.1 p.2)]
    simp [OMA.S_mo_208109.D, OMA.S_mo_208109.H]
  refine ⟨hD, hH, ?_, ?_, ?_⟩
  · rw [sum_eigenvalues_sq_eq hD]
    simp [OMA.S_mo_208109.D, OMA.S_mo_208109.H]
  · rw [sum_eigenvalues_sq_eq hD, sum_eigenvalues_sq_eq hH, h1, h2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => by
      simp [OMA.S_mo_208109.H]
  · rw [sum_eigenvalues_sq_eq hD, sum_eigenvalues_sq_eq hH, h1, h2]
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => OMA.S_mo_208109.H x p.1 p.2)
    have hcard : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
      simp [sq]
    rw [hcard] at hcs
    exact hcs
