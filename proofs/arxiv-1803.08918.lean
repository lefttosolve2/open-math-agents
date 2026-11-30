import OMAStatements.S_arxiv_1803_08918

open MvPolynomial OMA.S_arxiv_1803_08918

private lemma eliminate {n : ℕ} (l : Bool → MvPolynomial (Fin n) ℂ) :
    Nonempty ((MvPolynomial (Fin n) ℂ ⧸ smallIdeal l) ≃ₐ[ℂ]
      (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l)) := by
  let f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ := rename Sum.inl
  let g : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Sum.elim X l)
  have hg (p : MvPolynomial (Fin n) ℂ) : g (f p) = p := by
    change aeval (Sum.elim X l) (rename Sum.inl p) = p
    rw [aeval_rename]
    exact aeval_X_left_apply p
  have hlinear (b : Bool) :
      f (l b) - X (Sum.inr b) ∈ largeIdeal l :=
    Ideal.subset_span (Or.inr ⟨b, rfl⟩)
  have hsq (i : Fin n ⊕ Bool) : X i ^ 2 ∈ largeIdeal l :=
    Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  let q := Ideal.Quotient.mkₐ ℂ (largeIdeal l)
  have hq (b : Bool) : q (f (l b)) = q (X (Sum.inr b)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hlinear b)
  have hfI : smallIdeal l ≤ (largeIdeal l).comap f := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · change f (X i ^ 2) ∈ largeIdeal l
      simpa [f] using hsq (Sum.inl i)
    · change f (l b ^ 2) ∈ largeIdeal l
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (f (l b ^ 2)) = 0
      rw [map_pow, map_pow, hq, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hsq (Sum.inr b))
  have hgI : largeIdeal l ≤ (smallIdeal l).comap g := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · change g (X i ^ 2) ∈ smallIdeal l
      rw [map_pow]
      change (aeval (Sum.elim X l) (X i)) ^ 2 ∈ smallIdeal l
      rw [aeval_X]
      cases i with
      | inl i => exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      | inr b => exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)
    · change g (f (l b) - X (Sum.inr b)) ∈ smallIdeal l
      rw [map_sub, hg]
      simp [g]
  refine ⟨AlgEquiv.ofAlgHom (Ideal.quotientMapₐ _ f hfI)
    (Ideal.quotientMapₐ _ g hgI) ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change q (f (g (X i))) = q (X i)
    cases i with
    | inl i => simp [g, f]
    | inr b => simpa [g] using hq b
  · apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext fun p ↦ congrArg (Ideal.Quotient.mkₐ ℂ (smallIdeal l)) (hg p)

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  exact eliminate _
