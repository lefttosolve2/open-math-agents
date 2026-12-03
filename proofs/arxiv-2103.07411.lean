import OMAStatements.S_arxiv_2103_07411
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  classical
  have exists_c : ∀ (k : ℕ) (v : Fin r → Fin k → ℂ), (∀ i, v i ≠ 0) →
      ∃ c : Fin k → ℂ, ∀ i, ∑ j, c j * v i j ≠ 0 := by
    intro k v hv
    let q : Fin r → Polynomial ℂ := fun i =>
      ∑ j : Fin k, Polynomial.C (v i j) * Polynomial.X ^ (j : ℕ)
    have hq : ∀ i, q i ≠ 0 := by
      intro i hqi
      apply hv i
      funext j
      have := congrArg (fun P => Polynomial.coeff P (j : ℕ)) hqi
      simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro b _ hb
        rw [if_neg]
        intro hjb
        exact hb (Fin.ext hjb.symm)
      · simp
    have hQ : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hq i)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (∏ i, q i).roots.toFinset
    refine ⟨fun j => t ^ (j : ℕ), fun i => ?_⟩
    have h1 : Polynomial.eval t (∏ i, q i) ≠ 0 := by
      intro h0
      apply ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
      exact h0
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at h1
    have h2 := h1 i (Finset.mem_univ _)
    simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h2
    convert h2 using 2 with j
    ring
  obtain ⟨c, hc⟩ := exists_c (m + 1) x hx
  obtain ⟨c', hc'⟩ := exists_c (n + 1) y hy
  let L : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j, MvPolynomial.C (c j) * MvPolynomial.X (Sum.inl j)
  let L' : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j, MvPolynomial.C (c' j) * MvPolynomial.X (Sum.inr j)
  have hL : L.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (1, 0) := by
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
    apply Submodule.sum_mem
    intro j _
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inl j)).C_mul _
  have hL' : L'.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (0, 1) := by
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule]
    apply Submodule.sum_mem
    intro j _
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ _ (Sum.inr j)).C_mul _
  refine ⟨L ^ d * L' ^ e, ?_, ?_⟩
  · have h := (hL.pow d).mul (hL'.pow e)
    convert h using 1
    ext <;> simp
  · intro i
    simp only [L, L', map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero _ (hc i)) (pow_ne_zero _ (hc' i))
