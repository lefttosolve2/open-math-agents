import OMAStatements.S_arxiv_2103_07411

open scoped BigOperators

namespace OMA.S_arxiv_2103_07411

private lemma exists_linear_form_ne_zero {k r : ℕ} (v : Fin r → Fin k → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ a : Fin k → ℂ, ∀ i, ∑ j : Fin k, a j * v i j ≠ 0 := by
  let P : Fin r → Polynomial ℂ := fun i =>
    ∑ j : Fin k, Polynomial.C (v i j) * Polynomial.X ^ (j : ℕ)
  have hP_ne : ∀ i, P i ≠ 0 := by
    intro i hPi
    apply hv i
    ext j
    have hcoeff := congrArg (fun p => p.coeff (j : ℕ)) hPi
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro b _ hbj
      have : (j : ℕ) ≠ (b : ℕ) := fun h => hbj (Fin.ext h.symm)
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hprod_ne : (∏ i : Fin r, P i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hP_ne i)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (∏ i : Fin r, P i).roots.toFinset
  have heval : (∏ i : Fin r, P i).eval t ≠ 0 := by
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne]
    exact h0
  refine ⟨fun j => t ^ (j : ℕ), fun i => ?_⟩
  have hPi_ne : (P i).eval t ≠ 0 := by
    rw [Polynomial.eval_prod] at heval
    exact Finset.prod_ne_zero_iff.mp heval i (Finset.mem_univ i)
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hPi_ne
  convert hPi_ne using 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end OMA.S_arxiv_2103_07411

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨a, ha⟩ := OMA.S_arxiv_2103_07411.exists_linear_form_ne_zero x hx
  obtain ⟨b, hb⟩ := OMA.S_arxiv_2103_07411.exists_linear_form_ne_zero y hy
  let L₁ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (m + 1), MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)
  let L₂ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (n + 1), MvPolynomial.C (b j) * MvPolynomial.X (Sum.inr j)
  refine ⟨L₁ ^ d * L₂ ^ e, ?_, ?_⟩
  · have hL₁ : L₁.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (1, 0) := by
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
      have hX : (MvPolynomial.X (Sum.inl j) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
            OMA.S_arxiv_2103_07411.blockWeight (1, 0) :=
        MvPolynomial.isWeightedHomogeneous_X _ _ (Sum.inl j)
      simpa using (MvPolynomial.isWeightedHomogeneous_C _ (a j)).mul hX
    have hL₂ : L₂.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (0, 1) := by
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
      have hX : (MvPolynomial.X (Sum.inr j) :
          MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
            OMA.S_arxiv_2103_07411.blockWeight (0, 1) :=
        MvPolynomial.isWeightedHomogeneous_X _ _ (Sum.inr j)
      simpa using (MvPolynomial.isWeightedHomogeneous_C _ (b j)).mul hX
    have h1 := hL₁.pow d
    have h2 := hL₂.pow e
    have hmul := h1.mul h2
    simpa using hmul
  · intro i
    simp only [L₁, L₂, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero d (ha i)) (pow_ne_zero e (hb i))
