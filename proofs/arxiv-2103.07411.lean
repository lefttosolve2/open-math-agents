import OMAStatements.S_arxiv_2103_07411

namespace OMAAux2103

theorem avoid (r k : ℕ) (z : Fin r → Fin (k + 1) → ℂ) (hz : ∀ i, z i ≠ 0) :
    ∃ τ : ℂ, ∀ i, ∑ j, z i j * τ ^ (j : ℕ) ≠ 0 := by
  classical
  let P : Fin r → Polynomial ℂ := fun i =>
    ∑ j : Fin (k + 1), Polynomial.C (z i j) * Polynomial.X ^ (j : ℕ)
  have hP : ∀ i, P i ≠ 0 := by
    intro i hPi
    apply hz i
    funext j
    have := congrArg (fun q => q.coeff j) hPi
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (fun h => hb (Fin.ext h).symm))
      (fun h => absurd (Finset.mem_univ j) h), if_pos rfl] at this
    simpa using this
  have hQ : (∏ i, P i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hP i)
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset (∏ i, P i).roots.toFinset
  refine ⟨τ, fun i => ?_⟩
  have h1 : (∏ i, P i).eval τ ≠ 0 := by
    intro h
    exact hτ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hQ).2 h))
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at h1
  have h2 := h1 i (Finset.mem_univ _)
  simpa [P, Polynomial.eval_finsetSum] using h2

end OMAAux2103

open OMA.S_arxiv_2103_07411 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨τ, hτ⟩ := OMAAux2103.avoid r m x hx
  obtain ⟨σ, hσ⟩ := OMAAux2103.avoid r n y hy
  let ℓx : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (m + 1), C (τ ^ (j : ℕ)) * X (Sum.inl j)
  let ℓy : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (n + 1), C (σ ^ (j : ℕ)) * X (Sum.inr j)
  have hℓx : IsWeightedHomogeneous blockWeight ℓx (1, 0) :=
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (isWeightedHomogeneous_X ℂ _ _).C_mul _)
  have hℓy : IsWeightedHomogeneous blockWeight ℓy (0, 1) :=
    IsWeightedHomogeneous.sum _ _ _ (fun j _ => (isWeightedHomogeneous_X ℂ _ _).C_mul _)
  refine ⟨ℓx ^ d * ℓy ^ e, ?_, fun i => ?_⟩
  · have := (hℓx.pow d).mul (hℓy.pow e)
    convert this using 1
    ext <;> simp
  · simp only [map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [ℓx, map_sum, map_mul, eval_C, eval_X, Sum.elim_inl]
      simpa [mul_comm] using hτ i
    · simp only [ℓy, map_sum, map_mul, eval_C, eval_X, Sum.elim_inr]
      simpa [mul_comm] using hσ i
