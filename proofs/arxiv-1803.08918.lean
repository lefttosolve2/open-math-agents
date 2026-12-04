import OMAStatements.S_arxiv_1803_08918
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1803.08918`: Eliminating the two additional square-zero variables

For any `n : ℕ` and linear forms `forms b = ∑ i, C (l b i) * X i`, we construct inverse `ℂ`-algebra
homomorphisms between `MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms` and
`MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms`:

* Forward: lift `(Ideal.Quotient.mkₐ ℂ (largeIdeal forms)).comp (MvPolynomial.rename Sum.inl)`.
  Every `X i ^ 2` maps to `X (Sum.inl i) ^ 2 ∈ largeIdeal forms`, and every `forms b ^ 2` maps to
  `rename Sum.inl (forms b) ^ 2 ≡ X (Sum.inr b) ^ 2 ≡ 0` modulo `largeIdeal forms`.
* Backward: lift `(Ideal.Quotient.mkₐ ℂ (smallIdeal forms)).comp (MvPolynomial.aeval (Sum.elim X forms))`.
  Every `X (Sum.inl i) ^ 2` maps to `X i ^ 2 ∈ smallIdeal forms`, every `X (Sum.inr b) ^ 2` maps
  to `forms b ^ 2 ∈ smallIdeal forms`, and every `rename Sum.inl (forms b) - X (Sum.inr b)` maps
  to `forms b - forms b = 0`.

Checking the compositions on the polynomial generators shows they are mutually inverse, giving
the desired `ℂ`-algebra equivalence via `AlgEquiv.ofAlgHom`.
-/

open MvPolynomial OMA.S_arxiv_1803_08918

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  dsimp only
  let forms : Bool → MvPolynomial (Fin n) ℂ := fun b => ∑ i, C (l b i) * X i
  let I : Ideal (MvPolynomial (Fin n) ℂ) := smallIdeal forms
  let J : Ideal (MvPolynomial (Fin n ⊕ Bool) ℂ) := largeIdeal forms
  let f0 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ J :=
    (Ideal.Quotient.mkₐ ℂ J).comp (rename Sum.inl)
  have hf0 : ∀ a ∈ I, f0 a = 0 := by
    have hle : I ≤ RingHom.ker f0.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro a (⟨i, rfl⟩ | ⟨b, rfl⟩)
      · change f0 (X i ^ 2) = 0
        have hmem : (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ J :=
          Ideal.subset_span (Or.inl ⟨Sum.inl i, rfl⟩)
        dsimp only [f0]
        rw [AlgHom.comp_apply, map_pow, rename_X, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hmem
      · change f0 (forms b ^ 2) = 0
        have hdiff : rename Sum.inl (forms b) - X (Sum.inr b) ∈ J :=
          Ideal.subset_span (Or.inr ⟨b, rfl⟩)
        have hsq : (X (Sum.inr b) : MvPolynomial (Fin n ⊕ Bool) ℂ) ^ 2 ∈ J :=
          Ideal.subset_span (Or.inl ⟨Sum.inr b, rfl⟩)
        have heq : Ideal.Quotient.mk J (rename Sum.inl (forms b)) =
            Ideal.Quotient.mk J (X (Sum.inr b)) := Ideal.Quotient.eq.mpr hdiff
        dsimp only [f0]
        rw [AlgHom.comp_apply, map_pow, map_pow, Ideal.Quotient.mkₐ_eq_mk, heq, ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hsq
    exact fun a ha => hle ha
  let f : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ J) :=
    Ideal.Quotient.liftₐ I f0 hf0
  let g0 : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).comp (aeval (Sum.elim X forms))
  have hg0 : ∀ a ∈ J, g0 a = 0 := by
    have hle : J ≤ RingHom.ker g0.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro a (⟨v, rfl⟩ | ⟨b, rfl⟩)
      · change g0 (X v ^ 2) = 0
        dsimp only [g0]
        rw [AlgHom.comp_apply, map_pow, aeval_X, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        cases v with
        | inl i => exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
        | inr b => exact Ideal.subset_span (Or.inr ⟨b, rfl⟩)
      · change g0 (rename Sum.inl (forms b) - X (Sum.inr b)) = 0
        dsimp only [g0]
        rw [AlgHom.comp_apply, map_sub, aeval_rename, aeval_X]
        have hcomp : (Sum.elim (X : Fin n → MvPolynomial (Fin n) ℂ) forms) ∘ Sum.inl = X := rfl
        rw [hcomp, aeval_X_left_apply, Sum.elim_inr, sub_self, map_zero]
    exact fun a ha => hle ha
  let g : (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ J) →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I) :=
    Ideal.Quotient.liftₐ J g0 hg0
  have hf_mk : ∀ p, f (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (rename Sum.inl p) :=
    fun _ => rfl
  have hg_mk : ∀ q, g (Ideal.Quotient.mk J q) = Ideal.Quotient.mk I (aeval (Sum.elim X forms) q) :=
    fun _ => rfl
  have hgf : g.comp f = AlgHom.id ℂ _ := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun i => ?_)
    change g (f (Ideal.Quotient.mk I (X i))) = Ideal.Quotient.mk I (X i)
    rw [hf_mk, hg_mk, rename_X, aeval_X, Sum.elim_inl]
  have hfg : f.comp g = AlgHom.id ℂ _ := by
    refine Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun v => ?_)
    cases v with
    | inl i =>
      change f (g (Ideal.Quotient.mk J (X (Sum.inl i)))) = Ideal.Quotient.mk J (X (Sum.inl i))
      rw [hg_mk, hf_mk, aeval_X, Sum.elim_inl, rename_X]
    | inr b =>
      change f (g (Ideal.Quotient.mk J (X (Sum.inr b)))) = Ideal.Quotient.mk J (X (Sum.inr b))
      rw [hg_mk, hf_mk, aeval_X, Sum.elim_inr]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Or.inr ⟨b, rfl⟩))
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf⟩
