import OMAStatements.S_arxiv_2103_07411

open OMA.S_arxiv_2103_07411

private lemma exists_linear_avoid {k r : ℕ} (v : Fin r → Fin (k + 1) → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ a : Fin (k + 1) → ℂ, ∀ i, ∑ j : Fin (k + 1), a j * v i j ≠ 0 := by
  let P : Fin r → Polynomial ℂ := fun i =>
    ∑ j : Fin (k + 1), Polynomial.C (v i j) * Polynomial.X ^ (j : ℕ)
  have hP_ne : ∀ i, P i ≠ 0 := by
    intro i hPi
    apply hv i
    funext j
    have hcoeff : (P i).coeff (j : ℕ) = 0 := by rw [hPi, Polynomial.coeff_zero]
    have hcalc : (P i).coeff (j : ℕ) = v i j := by
      simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hcalc, hcoeff]; rfl
  let Q : Polynomial ℂ := ∏ i : Fin r, P i
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hP_ne i
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
  have hQt : Q.eval t ≠ 0 := by
    intro h0
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact h0
  refine ⟨fun j => t ^ (j : ℕ), fun i hi => hQt ?_⟩
  have hPi_t : (P i).eval t = 0 := by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    convert hi using 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [Q, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hPi_t

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨a, ha⟩ := exists_linear_avoid x hx
  obtain ⟨b, hb⟩ := exists_linear_avoid y hy
  let L₁ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (m + 1), MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)
  let L₂ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (n + 1), MvPolynomial.C (b j) * MvPolynomial.X (Sum.inr j)
  refine ⟨L₁ ^ d * L₂ ^ e, ?_, ?_⟩
  · have hL₁ : L₁.IsWeightedHomogeneous blockWeight (1, 0) :=
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ =>
        (MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inl j)).C_mul (a j)
    have hL₂ : L₂.IsWeightedHomogeneous blockWeight (0, 1) :=
      MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ =>
        (MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inr j)).C_mul (b j)
    have hpow := (hL₁.pow d).mul (hL₂.pow e)
    convert hpow using 1
    ext <;> simp
  · intro i
    simp only [L₁, L₂, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero d (ha i)) (pow_ne_zero e (hb i))
