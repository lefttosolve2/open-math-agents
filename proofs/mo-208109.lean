import OMAStatements.S_mo_208109

-- Proof against a statement another account has sent (pull request 129780); not merged yet.

open Matrix

lemma OMA.mo208109_sq_ev {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    ∑ i, (hA.eigenvalues i)^2 = (A * A).trace := by
  have h := hA.spectral_theorem
  set U := hA.eigenvectorUnitary
  set B : Matrix n n ℝ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hAA : A * A = (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U) (B * B) := by
    rw [map_mul, ← h]
  rw [hAA, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  simp [B, Matrix.trace, sq]

lemma OMA.mo208109_trace_sym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = A j i) :
    (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hA j i]

theorem OMA.solution : type_of% @OMA.S_mo_208109.main := by
  intro n d x
  have hDs : ∀ i j, OMA.S_mo_208109.D x i j = OMA.S_mo_208109.D x j i := by
    intro i j; simp [OMA.S_mo_208109.D, dist_comm]
  have hHs : ∀ i j, OMA.S_mo_208109.H x i j = OMA.S_mo_208109.H x j i := by
    intro i j; simp [OMA.S_mo_208109.H, dist_comm]
  have hD : (OMA.S_mo_208109.D x).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hDs j i]
  have hH : (OMA.S_mo_208109.H x).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hHs j i]
  refine ⟨hD, hH, ?_⟩
  simp only
  rw [OMA.mo208109_sq_ev _ hD, OMA.mo208109_sq_ev _ hH,
    OMA.mo208109_trace_sym _ hDs, OMA.mo208109_trace_sym _ hHs]
  have e1 : ∀ i j, OMA.S_mo_208109.D x i j ^ 2 = OMA.S_mo_208109.H x i j := by
    intro i j; simp [OMA.S_mo_208109.D, OMA.S_mo_208109.H]
  simp only [e1]
  set a : Fin n → Fin n → ℝ := fun i j => OMA.S_mo_208109.H x i j with ha
  have ha0 : ∀ i j, 0 ≤ a i j := by intro i j; simp [ha, OMA.S_mo_208109.H]
  have hsum : ∀ g : Fin n → Fin n → ℝ, ∑ i, ∑ j, g i j = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), g p.1 p.2 := by
    intro g; rw [← Finset.univ_product_univ, Finset.sum_product]
  refine ⟨trivial, ?_, ?_⟩
  · show ∑ i, ∑ j, a i j ^ 2 ≤ (∑ i, ∑ j, a i j) ^ 2
    rw [hsum, hsum (fun i j => a i j)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ => ha0 p.1 p.2)
  · show (∑ i, ∑ j, a i j) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ i, ∑ j, a i j ^ 2
    rw [hsum, hsum (fun i j => a i j ^ 2)]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n))) (f := fun p => a p.1 p.2)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using this
