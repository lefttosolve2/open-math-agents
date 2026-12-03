import OMAStatements.S_arxiv_2103_07411

namespace OMA.P_arxiv_2103_07411
open OMA.S_arxiv_2103_07411

private lemma exists_avoiding_linear (k r : ℕ) (v : Fin r → Fin (k + 1) → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ a : Fin (k + 1) → ℂ, ∀ i : Fin r, ∑ j : Fin (k + 1), a j * v i j ≠ 0 := by
  let P : Fin r → Polynomial ℂ := fun i =>
    ∑ j : Fin (k + 1), Polynomial.C (v i j) * Polynomial.X ^ j.val
  have hP_ne : ∀ i : Fin r, P i ≠ 0 := by
    intro i h0
    apply hv i
    funext j
    have hcoeff : (P i).coeff j.val = 0 := by rw [h0]; simp
    have hsum : (P i).coeff j.val = v i j := by
      simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        have hne : j.val ≠ l.val := fun h => hlj (Fin.ext h.symm)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hsum, hcoeff]; rfl
  let bad : Finset ℂ := Finset.univ.biUnion fun i : Fin r => (P i).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun j => t ^ j.val, fun i => ?_⟩
  have hnot : t ∉ (P i).roots.toFinset := fun h =>
    ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
  have heval : (P i).eval t ≠ 0 := fun h =>
    hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne i)).mpr h))
  have heq : (P i).eval t = ∑ j : Fin (k + 1), t ^ j.val * v i j := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rwa [← heq]

theorem solution : ∀ (m n r d e : ℕ)
    (x : Fin r → Fin (m + 1) → ℂ) (y : Fin r → Fin (n + 1) → ℂ),
    (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
    ∃ p : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ,
      p.IsWeightedHomogeneous blockWeight (d, e) ∧
      ∀ i, MvPolynomial.eval (Sum.elim (x i) (y i)) p ≠ 0 := by
  intro m n r d e x y hx hy
  obtain ⟨a, ha⟩ := exists_avoiding_linear m r x hx
  obtain ⟨b, hb⟩ := exists_avoiding_linear n r y hy
  let L₁ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (m + 1), MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)
  let L₂ : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ k : Fin (n + 1), MvPolynomial.C (b k) * MvPolynomial.X (Sum.inr k)
  refine ⟨L₁ ^ d * L₂ ^ e, ?_, ?_⟩
  · have hL₁ : L₁.IsWeightedHomogeneous blockWeight (1, 0) := by
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
      have hX : (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
          blockWeight (1, 0) :=
        MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inl j)
      have hC : (MvPolynomial.C (a j) : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
          blockWeight (0, 0) :=
        MvPolynomial.isWeightedHomogeneous_C blockWeight (a j)
      simpa using hC.mul hX
    have hL₂ : L₂.IsWeightedHomogeneous blockWeight (0, 1) := by
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
      have hX : (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
          blockWeight (0, 1) :=
        MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inr k)
      have hC : (MvPolynomial.C (b k) : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ).IsWeightedHomogeneous
          blockWeight (0, 0) :=
        MvPolynomial.isWeightedHomogeneous_C blockWeight (b k)
      simpa using hC.mul hX
    have hprod := (hL₁.pow d).mul (hL₂.pow e)
    have hdeg : d • ((1, 0) : ℕ × ℕ) + e • ((0, 1) : ℕ × ℕ) = (d, e) := by
      ext <;> simp
    rwa [hdeg] at hprod
  · intro i
    simp only [L₁, L₂, map_mul, map_pow, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero d (ha i)) (pow_ne_zero e (hb i))

end OMA.P_arxiv_2103_07411

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := OMA.P_arxiv_2103_07411.solution
