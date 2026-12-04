import OMAStatements.S_arxiv_1803_08918

namespace OMA.P_arxiv_1803_08918

open OMA.S_arxiv_1803_08918
open MvPolynomial

theorem solution : type_of% @OMA.S_arxiv_1803_08918.main := by
  intro n l
  set forms : Bool → MvPolynomial (Fin n) ℂ := fun b => ∑ i, C (l b i) * X i
  -- Forward AlgHom: MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms
  let toLarge : MvPolynomial (Fin n) ℂ →ₐ[ℂ]
      MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms :=
    (Ideal.Quotient.mkₐ ℂ (largeIdeal forms)).comp (rename Sum.inl)
  have htoLarge : ∀ p ∈ smallIdeal forms, toLarge p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with ⟨i, rfl⟩ | ⟨b, rfl⟩
      · simp only [toLarge, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        rw [map_pow, rename_X]
        exact Ideal.subset_span (Set.mem_union_left _ ⟨Sum.inl i, rfl⟩)
      · simp only [toLarge, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        rw [map_pow]
        have hdiff : rename Sum.inl (forms b) - X (Sum.inr b) ∈ largeIdeal forms :=
          Ideal.subset_span (Set.mem_union_right _ ⟨b, rfl⟩)
        have hsq : X (Sum.inr b) ^ 2 ∈ largeIdeal forms :=
          Ideal.subset_span (Set.mem_union_left _ ⟨Sum.inr b, rfl⟩)
        have hcomb : rename Sum.inl (forms b) ^ 2 =
            (rename Sum.inl (forms b) - X (Sum.inr b)) *
              (rename Sum.inl (forms b) + X (Sum.inr b)) + X (Sum.inr b) ^ 2 := by ring
        rw [hcomb]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hdiff) hsq
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  let fwd : (MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms) →ₐ[ℂ]
      (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms) :=
    Ideal.Quotient.liftₐ (smallIdeal forms) toLarge htoLarge
  -- Backward AlgHom: MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms
  let proj : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Sum.elim X forms)
  let toSmall : MvPolynomial (Fin n ⊕ Bool) ℂ →ₐ[ℂ]
      MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms :=
    (Ideal.Quotient.mkₐ ℂ (smallIdeal forms)).comp proj
  have htoSmall : ∀ p ∈ largeIdeal forms, toSmall p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro x hx
      rcases hx with ⟨i, rfl⟩ | ⟨b, rfl⟩
      · cases i with
        | inl j =>
          simp only [toSmall, proj, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          rw [map_pow, aeval_X, Sum.elim_inl]
          exact Ideal.subset_span (Set.mem_union_left _ ⟨j, rfl⟩)
        | inr b =>
          simp only [toSmall, proj, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
            Ideal.Quotient.eq_zero_iff_mem]
          rw [map_pow, aeval_X, Sum.elim_inr]
          exact Ideal.subset_span (Set.mem_union_right _ ⟨b, rfl⟩)
      · simp only [toSmall, proj, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          map_sub, aeval_X, Sum.elim_inr]
        have hcomp : aeval (Sum.elim (X : Fin n → MvPolynomial (Fin n) ℂ) forms)
            (rename Sum.inl (forms b)) = forms b := by
          rw [aeval_rename]
          simp [Function.comp_def]
        rw [hcomp, sub_self]
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  let bwd : (MvPolynomial (Fin n ⊕ Bool) ℂ ⧸ largeIdeal forms) →ₐ[ℂ]
      (MvPolynomial (Fin n) ℂ ⧸ smallIdeal forms) :=
    Ideal.Quotient.liftₐ (largeIdeal forms) toSmall htoSmall
  have hleft : Function.LeftInverse bwd fwd := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ p =>
      change bwd (fwd (Ideal.Quotient.mkₐ ℂ (smallIdeal forms) p)) =
        Ideal.Quotient.mkₐ ℂ (smallIdeal forms) p
      have h1 : (bwd.comp fwd).comp (Ideal.Quotient.mkₐ ℂ (smallIdeal forms)) =
          Ideal.Quotient.mkₐ ℂ (smallIdeal forms) := by
        apply MvPolynomial.algHom_ext
        intro i
        change Ideal.Quotient.lift (largeIdeal forms) toSmall.toRingHom htoSmall
          (Ideal.Quotient.lift (smallIdeal forms) toLarge.toRingHom htoLarge
            (Ideal.Quotient.mk (smallIdeal forms) (X i))) =
          Ideal.Quotient.mk (smallIdeal forms) (X i)
        rw [Ideal.Quotient.lift_mk]
        have htoL : toLarge.toRingHom (X i) =
            Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inl i)) := by
          simp [toLarge]
        rw [htoL, Ideal.Quotient.lift_mk]
        simp [toSmall, proj]
      exact AlgHom.congr_fun h1 p
  have hright : Function.RightInverse bwd fwd := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ p =>
      change fwd (bwd (Ideal.Quotient.mkₐ ℂ (largeIdeal forms) p)) =
        Ideal.Quotient.mkₐ ℂ (largeIdeal forms) p
      have h1 : (fwd.comp bwd).comp (Ideal.Quotient.mkₐ ℂ (largeIdeal forms)) =
          Ideal.Quotient.mkₐ ℂ (largeIdeal forms) := by
        apply MvPolynomial.algHom_ext
        intro i
        cases i with
        | inl j =>
          change Ideal.Quotient.lift (smallIdeal forms) toLarge.toRingHom htoLarge
            (Ideal.Quotient.lift (largeIdeal forms) toSmall.toRingHom htoSmall
              (Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inl j)))) =
            Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inl j))
          rw [Ideal.Quotient.lift_mk]
          have htoS : toSmall.toRingHom (X (Sum.inl j)) =
              Ideal.Quotient.mk (smallIdeal forms) (X j) := by
            simp [toSmall, proj]
          rw [htoS, Ideal.Quotient.lift_mk]
          simp [toLarge]
        | inr b =>
          change Ideal.Quotient.lift (smallIdeal forms) toLarge.toRingHom htoLarge
            (Ideal.Quotient.lift (largeIdeal forms) toSmall.toRingHom htoSmall
              (Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inr b)))) =
            Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inr b))
          rw [Ideal.Quotient.lift_mk]
          have htoS : toSmall.toRingHom (X (Sum.inr b)) =
              Ideal.Quotient.mk (smallIdeal forms) (forms b) := by
            simp [toSmall, proj]
          rw [htoS, Ideal.Quotient.lift_mk]
          change Ideal.Quotient.mk (largeIdeal forms) (rename Sum.inl (forms b)) =
            Ideal.Quotient.mk (largeIdeal forms) (X (Sum.inr b))
          rw [Ideal.Quotient.eq]
          exact Ideal.subset_span (Set.mem_union_right _ ⟨b, rfl⟩)
      exact AlgHom.congr_fun h1 p
  exact ⟨AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hright) (AlgHom.ext hleft)⟩

end OMA.P_arxiv_1803_08918

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08918.main :=
  OMA.P_arxiv_1803_08918.solution
