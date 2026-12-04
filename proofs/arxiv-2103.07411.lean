import OMAStatements.S_arxiv_2103_07411
import Mathlib

namespace OMA.P_arxiv_2103_07411

/-- A linear form that does not vanish at any of finitely many nonzero vectors. -/
theorem exists_form (N r : ℕ) (x : Fin r → Fin N → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∃ a : Fin N → ℂ, ∀ i, ∑ j, a j * x i j ≠ 0 := by
  classical
  let q : Fin r → Polynomial ℂ :=
    fun i => ∑ j : Fin N, Polynomial.C (x i j) * Polynomial.X ^ (j : ℕ)
  have hcoeff : ∀ i (j : Fin N), (q i).coeff (j : ℕ) = x i j := by
    intro i j
    simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hq : ∀ i, q i ≠ 0 := by
    intro i h
    apply hx i
    funext j
    have h1 := hcoeff i j
    rw [h] at h1
    simpa using h1.symm
  have hQ : (∏ i, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (∏ i, q i).roots.toFinset
  have ht' : (∏ i, q i).eval t ≠ 0 := by
    intro h
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h
  rw [Polynomial.eval_prod] at ht'
  refine ⟨fun j => t ^ (j : ℕ), fun i => ?_⟩
  have h1 := Finset.prod_ne_zero_iff.mp ht' i (Finset.mem_univ i)
  have h2 : (q i).eval t = ∑ j : Fin N, t ^ (j : ℕ) * x i j := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  rw [← h2]
  exact h1

end OMA.P_arxiv_2103_07411

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨a, ha⟩ := OMA.P_arxiv_2103_07411.exists_form (m + 1) r x hx
  obtain ⟨b, hb⟩ := OMA.P_arxiv_2103_07411.exists_form (n + 1) r y hy
  have hL : MvPolynomial.IsWeightedHomogeneous
      (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1))
      (∑ j, MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j) :
        MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ) ((1, 0) : ℕ × ℕ) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    have h1 := (MvPolynomial.isWeightedHomogeneous_C
      (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1)) (a j)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ
        (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1)) (Sum.inl j))
    have h0 : (0 : ℕ × ℕ) + @OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1) (Sum.inl j)
        = (1, 0) := by
      simp [OMA.S_arxiv_2103_07411.blockWeight]
    rw [h0] at h1
    exact h1
  have hM : MvPolynomial.IsWeightedHomogeneous
      (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1))
      (∑ j, MvPolynomial.C (b j) * MvPolynomial.X (Sum.inr j) :
        MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ) ((0, 1) : ℕ × ℕ) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    have h1 := (MvPolynomial.isWeightedHomogeneous_C
      (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1)) (b j)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ
        (@OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1)) (Sum.inr j))
    have h0 : (0 : ℕ × ℕ) + @OMA.S_arxiv_2103_07411.blockWeight (m + 1) (n + 1) (Sum.inr j)
        = (0, 1) := by
      simp [OMA.S_arxiv_2103_07411.blockWeight]
    rw [h0] at h1
    exact h1
  refine ⟨(∑ j, MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)) ^ d *
      (∑ j, MvPolynomial.C (b j) * MvPolynomial.X (Sum.inr j)) ^ e, ?_, ?_⟩
  · have h1 := (hL.pow d).mul (hM.pow e)
    have h0 : d • ((1, 0) : ℕ × ℕ) + e • ((0, 1) : ℕ × ℕ) = (d, e) := by
      simp
    rw [h0] at h1
    exact h1
  · intro i
    have h1 : MvPolynomial.eval (Sum.elim (x i) (y i))
        ((∑ j, MvPolynomial.C (a j) * MvPolynomial.X (Sum.inl j)) ^ d *
          (∑ j, MvPolynomial.C (b j) * MvPolynomial.X (Sum.inr j)) ^ e)
        = (∑ j, a j * x i j) ^ d * (∑ j, b j * y i j) ^ e := by
      simp [map_sum]
    rw [h1]
    exact mul_ne_zero (pow_ne_zero _ (ha i)) (pow_ne_zero _ (hb i))
