import OMAStatements.S_arxiv_2103_07411

open OMA.S_arxiv_2103_07411

namespace OMA.X_arxiv_2103_07411

open Polynomial in
noncomputable def P {k : ℕ} (v : Fin k → ℂ) : ℂ[X] := ∑ j : Fin k, C (v j) * X ^ (j : ℕ)

open Polynomial in
theorem P_ne {k : ℕ} (v : Fin k → ℂ) (hv : v ≠ 0) : P v ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  intro h0
  have := congrArg (fun q => q.coeff (j : ℕ)) h0
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j] at this
  · simp at this; exact hj this
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · simp

theorem P_eval {k : ℕ} (v : Fin k → ℂ) (t : ℂ) :
    (P v).eval t = ∑ j : Fin k, v j * t ^ (j : ℕ) := by
  simp [P, Polynomial.eval_finsetSum]

theorem exists_t (m n r : ℕ) (x : Fin r → Fin (m + 1) → ℂ) (y : Fin r → Fin (n + 1) → ℂ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    ∃ t : ℂ, ∀ i, (P (x i)).eval t ≠ 0 ∧ (P (y i)).eval t ≠ 0 := by
  set Q := ∏ i, (P (x i) * P (y i)) with hQ
  have hQ0 : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact mul_ne_zero (P_ne _ (hx i)) (P_ne _ (hy i))
  by_contra h
  push Not at h
  apply hQ0
  apply Polynomial.funext
  intro t
  obtain ⟨i, hi⟩ := h t
  simp only [Polynomial.eval_zero, hQ, Polynomial.eval_prod, Polynomial.eval_mul]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  by_cases h1 : (P (x i)).eval t = 0
  · rw [h1, zero_mul]
  · rw [hi h1, mul_zero]

end OMA.X_arxiv_2103_07411

open OMA.X_arxiv_2103_07411 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨t, ht⟩ := exists_t m n r x y hx hy
  let Lx : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j : Fin (m + 1), MvPolynomial.C (t ^ (j : ℕ)) * MvPolynomial.X (Sum.inl j)
  let Ly : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ k : Fin (n + 1), MvPolynomial.C (t ^ (k : ℕ)) * MvPolynomial.X (Sum.inr k)
  refine ⟨Lx ^ d * Ly ^ e, ?_, ?_⟩
  · have hLx : Lx.IsWeightedHomogeneous blockWeight (1, 0) := by
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro j _
      exact (MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inl j)).C_mul _
    have hLy : Ly.IsWeightedHomogeneous blockWeight (0, 1) := by
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro j _
      exact (MvPolynomial.isWeightedHomogeneous_X ℂ blockWeight (Sum.inr j)).C_mul _
    have := (hLx.pow d).mul (hLy.pow e)
    convert this using 1
    ext <;> simp
  · intro i
    have h1 := (ht i).1
    have h2 := (ht i).2
    rw [P_eval] at h1 h2
    simp only [map_mul, map_pow, Lx, Ly, MvPolynomial.eval_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    apply mul_ne_zero <;> apply pow_ne_zero
    · rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _)]; exact h1
    · rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _)]; exact h2
