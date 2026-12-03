import OMAStatements.S_arxiv_1803_08918

namespace OMA.X_arxiv_1803_08918

open MvPolynomial OMA.S_arxiv_1803_08918

variable {n : ℕ} (l : Bool → MvPolynomial (Fin n) ℂ)

abbrev Small := MvPolynomial (Fin n) ℂ ⧸ smallIdeal l
abbrev Large := MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal l

noncomputable abbrev sm := Ideal.Quotient.mkₐ ℂ (smallIdeal l)
noncomputable abbrev lg := Ideal.Quotient.mkₐ ℂ (largeIdeal l)

lemma small_square (i : Fin n) : sm l (X i ^ 2) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

lemma small_form_square (b : Bool) : sm l (l b ^ 2) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨b, rfl⟩))

lemma large_square (i : Fin n ⊕ Bool) : lg l (X i ^ 2) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

lemma relation (b : Bool) : lg l (rename Sum.inl (l b)) = lg l (X (Sum.inr b)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨b, rfl⟩))

noncomputable def largeToSmall : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] Small l :=
  aeval (Sum.elim (fun i => sm l (X i)) (fun b => sm l (l b)))

lemma eval_old (i : Fin n) : largeToSmall l (X (Sum.inl i)) = sm l (X i) := by
  simp [largeToSmall]

lemma eval_new (b : Bool) : largeToSmall l (X (Sum.inr b)) = sm l (l b) := by
  simp [largeToSmall]

lemma eval_rename (p : MvPolynomial (Fin n) ℂ) :
    largeToSmall l (rename Sum.inl p) = sm l p := by
  have h : (largeToSmall l).comp (rename Sum.inl) = sm l := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, rename_X, eval_old]
  exact DFunLike.congr_fun h p

lemma largeToSmall_zero : ∀ p ∈ largeIdeal l, largeToSmall l p = 0 := by
  have h : largeIdeal l ≤ RingHom.ker (largeToSmall l).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · change largeToSmall l (X i ^ 2) = 0
      rcases i with i | b
      · rw [map_pow, eval_old, ← map_pow, small_square]
      · rw [map_pow, eval_new, ← map_pow, small_form_square]
    · change largeToSmall l (rename Sum.inl (l b) - X (Sum.inr b)) = 0
      rw [map_sub, eval_rename, eval_new, sub_self]
  exact fun p hp => h hp

noncomputable def smallToLarge : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Large l :=
  (lg l).comp (rename Sum.inl)

lemma smallToLarge_zero : ∀ p ∈ smallIdeal l, smallToLarge l p = 0 := by
  have h : smallIdeal l ≤ RingHom.ker (smallToLarge l).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨b, rfl⟩)
    · change lg l (rename Sum.inl (X i ^ 2)) = 0
      rw [map_pow, rename_X, large_square]
    · change lg l (rename Sum.inl (l b ^ 2)) = 0
      rw [map_pow, map_pow, relation, ← map_pow, large_square]
  exact fun p hp => h hp

noncomputable def forward : Small l →ₐ[ℂ] Large l :=
  Ideal.Quotient.liftₐ _ (smallToLarge l) (smallToLarge_zero l)

noncomputable def backward : Large l →ₐ[ℂ] Small l :=
  Ideal.Quotient.liftₐ _ (largeToSmall l) (largeToSmall_zero l)

lemma forward_apply (p : MvPolynomial (Fin n) ℂ) :
    forward l (sm l p) = lg l (rename Sum.inl p) := by
  exact DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ _ (smallToLarge_zero l)) p

lemma backward_apply (p : MvPolynomial (Fin n ⊕ Bool) ℂ) :
    backward l (lg l p) = largeToSmall l p :=
  DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ _ (largeToSmall_zero l)) p

lemma hom_ext {ι A : Type} [CommRing A] [Algebra ℂ A] (I : Ideal (MvPolynomial ι ℂ))
    (f g : MvPolynomial ι ℂ ⧸ I →ₐ[ℂ] A)
    (h : ∀ i, f (Ideal.Quotient.mkₐ ℂ I (X i)) = g (Ideal.Quotient.mkₐ ℂ I (X i))) : f = g := by
  have hh : f.comp (Ideal.Quotient.mkₐ ℂ I) = g.comp (Ideal.Quotient.mkₐ ℂ I) :=
    MvPolynomial.algHom_ext h
  apply AlgHom.ext
  intro p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I p
  exact DFunLike.congr_fun hh q

noncomputable def elimination : Small l ≃ₐ[ℂ] Large l := by
  apply AlgEquiv.ofAlgHom (forward l) (backward l)
  · apply hom_ext
    intro i
    change forward l (backward l (lg l (X i))) = lg l (X i)
    rw [backward_apply]
    rcases i with i | b
    · rw [eval_old, forward_apply, rename_X]
    · rw [eval_new, forward_apply, relation]
  · apply hom_ext
    intro i
    change backward l (forward l (sm l (X i))) = sm l (X i)
    rw [forward_apply, backward_apply, eval_rename]

end OMA.X_arxiv_1803_08918

open OMA.X_arxiv_1803_08918

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  exact ⟨elimination _⟩
